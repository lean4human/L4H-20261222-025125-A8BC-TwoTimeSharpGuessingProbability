import Target

open scoped Matrix

-- Two-time guessing bound in the qubit model. The pairwise no-signalling conditions force
-- n_z = 0 and r_z = 0, the LGI value becomes u_z + b (w_z - w.u) = 1 + alpha, and scalar
-- Cauchy-Schwarz estimates bound every pair probability by (1 + alpha + sqrt(1 - 2 alpha))/4.
-- The bound is attained by the maximally mixed state, equal y-rotations with cosine
-- (1 - sqrt(1 - 2 alpha))/2, zero bias and unit strength.

theorem g4_bound (α S δ : ℝ) (hα : 0 ≤ α) (hS : 0 ≤ S) (hS2 : S^2 = 1 - 2*α) (hδ : 0 ≤ δ)
    (h : α ≤ δ - δ^2/2) : (1 - S)^2 ≤ δ^2 := by
  have hS1 : S ≤ 1 := by nlinarith
  have hsq : (1 - δ)^2 ≤ S^2 := by nlinarith
  have h1 : 1 - δ ≤ S := by
    rcases le_or_gt (1 - δ) 0 with h0 | h0
    · linarith
    · nlinarith [sq_nonneg (1 - δ - S), sq_nonneg (1 - δ + S)]
  have h2 : 0 ≤ 1 - S := by linarith
  nlinarith

theorem h4_simple (B K δ : ℝ) (hB : B ≤ 1) (hδ : 0 ≤ δ)
    (hK2 : K^2 = (1 - B)^2 + δ^2) : K ≤ 1 - B + δ := by
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - B) hδ, sq_nonneg (K - (1 - B + δ))]

theorem h4_main (B γ K δ : ℝ) (hB : B ≤ 1) (hγ : 0 ≤ γ) (hK : 0 ≤ K)
    (hK2 : K^2 = 1 + 2*γ + B^2) (hδ : 0 ≤ δ) (hδ2 : δ^2 = 2*(B - γ)) :
    K ≤ 1 + 2*γ - B + δ := by
  have hδ2' : δ ≤ 2 := by nlinarith
  have hP : γ * δ ≤ 1 + 2*γ - B := by nlinarith [mul_nonneg hγ (by linarith : (0:ℝ) ≤ 2 - δ)]
  have hsq : K^2 ≤ (1 + 2*γ - B + δ)^2 := by
    nlinarith [mul_nonneg hδ (by linarith : (0:ℝ) ≤ 1 + 2*γ - B - γ * δ)]
  nlinarith [sq_nonneg (K - (1 + 2*γ - B + δ))]

theorem cs4' (u0 u1 u2 v0 v1 v2 δ : ℝ) (hu : u0^2 + u1^2 + u2^2 = 1) (hδ0 : 0 ≤ δ)
    (hδ2 : δ^2 = v0^2 + v1^2 + v2^2) : u0*v0 + u1*v1 + u2*v2 ≤ δ := by
  have h : (u0*v0 + u1*v1 + u2*v2)^2 ≤ δ^2 := by
    rw [hδ2]
    nlinarith [sq_nonneg (u0*v1 - u1*v0), sq_nonneg (u0*v2 - u2*v0), sq_nonneg (u1*v2 - u2*v1)]
  nlinarith [sq_nonneg (u0*v0 + u1*v1 + u2*v2 - δ)]

theorem sqrtEx (x : ℝ) (hx : 0 ≤ x) : ∃ δ : ℝ, 0 ≤ δ ∧ δ^2 = x :=
  ⟨Real.sqrt x, Real.sqrt_nonneg _, Real.sq_sqrt hx⟩

theorem fin4 (α S q : ℝ) (hS2 : S^2 = 1 - 2*α) (h : (1 - S)^2 ≤ 2*q) : 1 - q ≤ α + S := by
  have e : (1 - S)^2 = 1 - 2*S + S^2 := by ring
  linarith

theorem partA (u2 B α S δ d : ℝ) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hα : 0 ≤ α) (hS0 : 0 ≤ S)
    (hS2 : S^2 = 1 - 2*α) (hδ0 : 0 ≤ δ) (hδ2 : δ^2 = 2 - 2*u2) (hd : d ≤ δ)
    (hL : u2 + B*d = 1 + α) (hu2b : -1 ≤ u2) : |u2| ≤ α + S := by
  have hBd : B*d ≤ δ := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - B) hδ0,
      mul_nonneg hB0 (by linarith : (0:ℝ) ≤ δ - d)]
  have hαδ : α ≤ δ - δ^2/2 := by linarith
  rcases le_or_gt 0 u2 with hpos | hneg
  · have := g4_bound α S δ hα hS0 hS2 hδ0 hαδ
    rw [abs_of_nonneg hpos]
    have := fin4 α S (1 - u2) hS2 (by linarith)
    linarith
  · obtain ⟨δ', hδ'0, hδ'2⟩ := sqrtEx (2 + 2*u2) (by linarith)
    have hge : δ' ≤ δ := by nlinarith
    have hsum : 2 ≤ δ + δ' := by nlinarith [mul_nonneg hδ0 hδ'0]
    have hαδ' : α ≤ δ' - δ'^2/2 := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ δ - δ') (by linarith : (0:ℝ) ≤ δ + δ' - 2)]
    have := g4_bound α S δ' hα hS0 hS2 hδ'0 hαδ'
    rw [abs_of_neg hneg]
    have := fin4 α S (1 + u2) hS2 (by linarith)
    linarith

-- generic: from alpha ≤ K - 1 - c and K bounds, get B|z| + 1 - B ≤ α + S where c = -B*z (part b) or B*z (part c)
theorem partBC (B z α S K : ℝ) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hα : 0 ≤ α) (hS0 : 0 ≤ S)
    (hS2 : S^2 = 1 - 2*α) (hz1 : z ≤ 1) (hz1' : -1 ≤ z) (hK0 : 0 ≤ K)
    (hK2 : K^2 = 1 + 2*B*z + B^2) (hαK : α ≤ K - 1 - B*z) : B*|z| + (1 - B) ≤ α + S := by
  rcases le_or_gt z 0 with hneg | hpos
  · obtain ⟨δ, hδ0, hδ2⟩ := sqrtEx (2*B*(1 + z)) (by nlinarith)
    have hKle := h4_simple B K δ hB1 hδ0 (by rw [hK2, hδ2]; ring)
    have hαδ : α ≤ δ - δ^2/2 := by rw [hδ2]; linarith
    have := g4_bound α S δ hα hS0 hS2 hδ0 hαδ
    rw [abs_of_nonpos hneg]
    have := fin4 α S (B*(1 + z)) hS2 (by nlinarith)
    nlinarith
  · have hγ0 : 0 ≤ B*z := by nlinarith
    have hγB : B*z ≤ B := by nlinarith
    obtain ⟨δ, hδ0, hδ2⟩ := sqrtEx (2*(B - B*z)) (by linarith)
    have hKle := h4_main B (B*z) K δ hB1 hγ0 hK0 (by rw [hK2]; ring) hδ0 hδ2
    have hαδ : α ≤ δ - δ^2/2 := by rw [hδ2]; linarith
    have := g4_bound α S δ hα hS0 hS2 hδ0 hαδ
    rw [abs_of_pos hpos]
    have := fin4 α S (B - B*z) hS2 (by linarith)
    nlinarith

theorem bounds4 (u0 u1 u2 w0 w1 w2 B α S m : ℝ) (hu : u0^2+u1^2+u2^2 = 1)
    (hw : w0^2+w1^2+w2^2 = 1) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hα : 0 ≤ α)
    (hS0 : 0 ≤ S) (hS2 : S^2 = 1 - 2*α) (hm : m = w0*u0+w1*u1+w2*u2)
    (hL : u2 + B*(w2 - m) = 1 + α) :
    |u2| ≤ α + S ∧ B*|w2| + (1 - B) ≤ α + S ∧ B*|m| + (1 - B) ≤ α + S := by
  have hm2 : m^2 ≤ 1 := by
    rw [hm]
    nlinarith [sq_nonneg (u0*w1 - u1*w0), sq_nonneg (u0*w2 - u2*w0), sq_nonneg (u1*w2 - u2*w1)]
  have hm1 : m ≤ 1 := by nlinarith
  have hm1' : -1 ≤ m := by nlinarith
  have hu2 : u2^2 ≤ 1 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
  have hw2 : w2^2 ≤ 1 := by nlinarith [sq_nonneg w0, sq_nonneg w1]
  have hu2a : u2 ≤ 1 := by nlinarith
  have hu2b : -1 ≤ u2 := by nlinarith
  have hw2a : w2 ≤ 1 := by nlinarith
  have hw2b : -1 ≤ w2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨δ, hδ0, hδ2⟩ := sqrtEx (2 - 2*u2) (by linarith)
    have hwd : w0*(-u0) + w1*(-u1) + w2*(1-u2) ≤ δ :=
      cs4' w0 w1 w2 (-u0) (-u1) (1 - u2) δ hw hδ0 (by rw [hδ2]; nlinarith)
    have hwd' : w0*(-u0) + w1*(-u1) + w2*(1-u2) = w2 - m := by rw [hm]; ring
    rw [hwd'] at hwd
    exact partA u2 B α S δ (w2 - m) hB0 hB1 hα hS0 hS2 hδ0 hδ2 hwd hL hu2b
  · obtain ⟨K, hK0, hK2⟩ := sqrtEx (1 - 2*B*w2 + B^2) (by nlinarith)
    have hcs : u0*(-(B*w0)) + u1*(-(B*w1)) + u2*(1 - B*w2) ≤ K :=
      cs4' u0 u1 u2 (-(B*w0)) (-(B*w1)) (1 - B*w2) K hu hK0 (by rw [hK2]; nlinarith)
    have hcs' : u0*(-(B*w0)) + u1*(-(B*w1)) + u2*(1 - B*w2) = u2 - B*m := by rw [hm]; ring
    rw [hcs'] at hcs
    have := partBC B (-w2) α S K hB0 hB1 hα hS0 hS2 (by linarith) (by linarith) hK0
      (by rw [hK2]; ring)
      (by have e1 : B*(w2 - m) = B*w2 - B*m := by ring
          have e2 : B*(-w2) = -(B*w2) := by ring
          linarith)
    rwa [abs_neg] at this
  · obtain ⟨K, hK0, hK2⟩ := sqrtEx (1 + 2*B*m + B^2) (by nlinarith)
    have hcs : 0*(u0 + B*w0) + 0*(u1 + B*w1) + 1*(u2 + B*w2) ≤ K :=
      cs4' 0 0 1 (u0 + B*w0) (u1 + B*w1) (u2 + B*w2) K (by norm_num) hK0
        (by rw [hK2, hm]; nlinarith)
    have e1 : B*(w2 - m) = B*w2 - B*m := by ring
    have e3 : 0*(u0 + B*w0) + 0*(u1 + B*w1) + 1*(u2 + B*w2) = u2 + B*w2 := by ring
    rw [e3] at hcs
    exact partBC B m α S K hB0 hB1 hα hS0 hS2 hm1 hm1' hK0 hK2 (by linarith)

theorem sT : tt_sign true = 1 := by simp [tt_sign]
theorem sF : tt_sign false = -1 := by simp [tt_sign]

theorem tt_LGI_formula (E : tt_Experiment) :
    tt_LGI E = tt_u E 2 + E.a * (tt_r E 2 - E.n 2)
      + E.b * (E.w 2 - tt_dot3 E.w (tt_u E)) := by
  simp only [tt_LGI, tt_corr, tt_p12, tt_p23, tt_p13, tt_p1, tt_p2, tt_transition12,
    tt_transition23, Fintype.sum_bool, sT, sF]
  ring

theorem zb (x y z : ℝ) (h : x^2 + y^2 + z^2 ≤ 1) : z ≤ 1 ∧ -1 ≤ z := by
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (z - 1), sq_nonneg (z + 1)]

theorem an_lower (a n : ℝ) (h1 : n ≤ 1) (h2 : -1 ≤ n) : -|a| ≤ a * n := by
  rcases le_or_gt 0 a with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_neg h]; nlinarith

theorem no_n2 (u2 a n2 b w2 L : ℝ) (hu : u2 ≤ 1) (hn1 : n2 ≤ 1) (hn2 : -1 ≤ n2)
    (hab : |a| + b ≤ 1) (hb : 0 ≤ b) (hw : w2 ≤ 1)
    (h : u2 + a*(n2*u2 - n2) + b*(w2 - u2*w2) = L) (hL : 1 < L) : False := by
  have h1 := an_lower a n2 hn1 hn2
  have hbw : b*w2 ≤ b := by nlinarith
  have hp := mul_nonneg (sub_nonneg.mpr hu) (by linarith : (0:ℝ) ≤ 1 + a*n2 - b*w2)
  nlinarith

theorem n2_zero (u2 a n2 b w2 r2 wr m α : ℝ) (hu : u2 ≤ 1) (hn1 : n2 ≤ 1) (hn2 : -1 ≤ n2)
    (hab : |a| + b ≤ 1) (hb : 0 ≤ b) (hw : w2 ≤ 1) (hr2 : r2 = n2*u2)
    (hD : b*(wr - n2*m) = 0) (hA : b*(wr - r2*w2) = 0)
    (hL : u2 + a*(r2 - n2) + b*(w2 - m) = 1 + α) (hα : 0 < α) : n2 = 0 := by
  have hbne : b ≠ 0 := by
    intro h0
    subst h0
    exact no_n2 u2 a n2 0 w2 (1 + α) hu hn1 hn2 hab le_rfl hw
      (by rw [← hL, hr2]; ring) (by linarith)
  by_contra hne
  have h1 : wr = n2*m := by
    have := (mul_eq_zero.mp hD).resolve_left hbne; linarith
  have h2 : wr = r2*w2 := by
    have := (mul_eq_zero.mp hA).resolve_left hbne; linarith
  have hm : m = u2*w2 := by
    have h3 : n2*(m - u2*w2) = 0 := by rw [hr2] at h2; linear_combination h2 - h1
    have := (mul_eq_zero.mp h3).resolve_left hne
    linarith
  exact no_n2 u2 a n2 b w2 (1 + α) hu hn1 hn2 hab hb hw
    (by rw [← hL, hm, hr2]) (by linarith)

theorem final_bounds (n2 u2 r2 a b w2 m α S : ℝ) (hn2 : n2 = 0) (hr2 : r2 = 0)
    (hab : |a| + b ≤ 1) (hb : 0 ≤ b) (bA : |u2| ≤ α + S)
    (bB : b*|w2| + (1 - b) ≤ α + S) (bC : b*|m| + (1 - b) ≤ α + S) (s1 s2 : Bool) :
    (1 + tt_sign s1 * n2)/2 * ((1 + tt_sign s1 * tt_sign s2 * u2)/2) ≤ (1 + α + S)/4 ∧
    (1 + tt_sign s1 * r2)/2 * ((1 + tt_sign s2 * a + tt_sign s1 * tt_sign s2 * b * w2)/2)
      ≤ (1 + α + S)/4 ∧
    (1 + tt_sign s1 * n2)/2 * (1 + tt_sign s2 * a + tt_sign s1 * tt_sign s2 * b * m)/2
      ≤ (1 + α + S)/4 := by
  subst hn2 hr2
  have k1 := mul_le_mul_of_nonneg_left (le_abs_self w2) hb
  have k2 := mul_le_mul_of_nonneg_left (neg_le_abs w2) hb
  have k3 := mul_le_mul_of_nonneg_left (le_abs_self m) hb
  have k4 := mul_le_mul_of_nonneg_left (neg_le_abs m) hb
  have k5 := le_abs_self a
  have k6 := neg_le_abs a
  have k7 := le_abs_self u2
  have k8 := neg_le_abs u2
  cases s1 <;> cases s2 <;> simp only [sT, sF] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem check4a (E : tt_Experiment) (α : ℝ) (hE : tt_Valid E) (hN : tt_pairNSIT E)
    (hα0 : 0 < α) (hα1 : α ≤ 1/2) (hLGI : tt_LGI E = 1 + α) (a b : Bool) :
    tt_p12 E a b ≤ tt_twoTimeGuess α ∧
      tt_p23 E a b ≤ tt_twoTimeGuess α ∧ tt_p13 E a b ≤ tt_twoTimeGuess α := by
  obtain ⟨hn, hR, _hdet, hw, hb, hab⟩ := hE
  have h22 := congrFun (congrFun hR 2) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] at h22
  have hu : tt_u E 0 ^ 2 + tt_u E 1 ^ 2 + tt_u E 2 ^ 2 = 1 := by
    simp only [tt_u]; linear_combination h22
  clear hR h22 _hdet
  simp only [tt_normSq] at hn hw
  rw [tt_LGI_formula] at hLGI
  obtain ⟨N1, N2, N3⟩ := hN
  have n1 := N1 true
  have n2 := N2 true
  have n3 := N3 true
  clear N1 N2 N3
  simp only [tt_p12, tt_p1, tt_transition12, tt_p2, tt_p13, tt_p3, tt_p23, tt_transition23,
    Fintype.sum_bool, sT, sF] at n1 n2 n3
  have hr2 : tt_r E 2 = E.n 2 * tt_u E 2 := by linear_combination (-2:ℝ) * n1
  have hD : E.b * (tt_dot3 E.w (tt_r E) - E.n 2 * tt_dot3 E.w (tt_u E)) = 0 := by
    linear_combination (-2:ℝ) * n2
  have hA : E.b * (tt_dot3 E.w (tt_r E) - tt_r E 2 * E.w 2) = 0 := by
    linear_combination (-2:ℝ) * n3
  clear n1 n2 n3
  obtain ⟨hu2a, hu2b⟩ := zb (tt_u E 0) (tt_u E 1) (tt_u E 2) hu.le
  obtain ⟨hn2a, hn2b⟩ := zb (E.n 0) (E.n 1) (E.n 2) hn
  obtain ⟨hw2a, hw2b⟩ := zb (E.w 0) (E.w 1) (E.w 2) hw.le
  have hn2 : E.n 2 = 0 :=
    n2_zero (tt_u E 2) E.a (E.n 2) E.b (E.w 2) (tt_r E 2) (tt_dot3 E.w (tt_r E))
      (tt_dot3 E.w (tt_u E)) α hu2a hn2a hn2b hab hb hw2a hr2 hD hA hLGI hα0
  have hr20 : tt_r E 2 = 0 := by rw [hr2, hn2]; ring
  have hB1 : E.b ≤ 1 := by linarith [abs_nonneg E.a]
  obtain ⟨S, hS0, hS2, hSdef⟩ : ∃ S, 0 ≤ S ∧ S^2 = 1 - 2*α ∧ Real.sqrt (1 - 2*α) = S :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by linarith), rfl⟩
  have hL : tt_u E 2 + E.b * (E.w 2 - tt_dot3 E.w (tt_u E)) = 1 + α := by
    rw [hr20, hn2] at hLGI; linarith
  have hmdef : tt_dot3 E.w (tt_u E)
      = E.w 0 * tt_u E 0 + E.w 1 * tt_u E 1 + E.w 2 * tt_u E 2 := rfl
  obtain ⟨bA, bB, bC⟩ := bounds4 (tt_u E 0) (tt_u E 1) (tt_u E 2) (E.w 0) (E.w 1) (E.w 2)
    E.b α S (tt_dot3 E.w (tt_u E)) hu hw hb hB1 hα0.le hS0 hS2 hmdef hL
  unfold tt_twoTimeGuess
  rw [hSdef]
  simp only [tt_p12, tt_p1, tt_transition12, tt_p23, tt_p2, tt_transition23, tt_p13]
  exact final_bounds (E.n 2) (tt_u E 2) (tt_r E 2) E.a E.b (E.w 2) (tt_dot3 E.w (tt_u E))
    α S hn2 hr20 hab hb bA bB bC a b

theorem check4b (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1/2) : ∃ E : tt_Experiment,
    tt_Valid E ∧ tt_pairNSIT E ∧ tt_LGI E = 1+α ∧
    tt_p13 E true false = tt_twoTimeGuess α := by
  obtain ⟨S, hS0, hS2, hSdef⟩ : ∃ S, 0 ≤ S ∧ S^2 = 1 - 2*α ∧ Real.sqrt (1 - 2*α) = S :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by linarith), rfl⟩
  have hS1 : S ≤ 1 := by nlinarith
  obtain ⟨s, hs0, hs2⟩ := sqrtEx (1 - ((1 - S)/2)^2) (by nlinarith)
  refine ⟨⟨![0, 0, 0], !![(1 - S)/2, 0, s; 0, 1, 0; -s, 0, (1 - S)/2],
    ![-s, 0, (1 - S)/2], 0, 1⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [tt_normSq]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] <;>
      first | linear_combination hs2 | linear_combination (0:ℝ)*hs2
  · simp [Matrix.det_fin_three]; linear_combination hs2
  · simp [tt_normSq]; linear_combination hs2
  · norm_num
  · norm_num
  · intro x; cases x <;> simp [tt_p12, tt_p1, tt_transition12, tt_p2, tt_r, tt_t, tt_u, sT, sF] <;> ring
  · intro x; cases x <;> simp [tt_p13, tt_p1, tt_p3, tt_r, tt_t, tt_u, tt_dot3, sT, sF] <;> ring
  · intro x; cases x <;> simp [tt_p23, tt_p2, tt_transition23, tt_p3, tt_r, tt_t, tt_u, tt_dot3, sT, sF] <;> ring
  · rw [tt_LGI_formula]
    simp [tt_r, tt_t, tt_u, tt_dot3]
    linear_combination hs2 - (1/2 : ℝ) * hS2
  · unfold tt_twoTimeGuess
    rw [hSdef]
    simp [tt_p13, tt_p1, tt_u, tt_dot3, sT, sF]
    linear_combination (1/4 : ℝ) * hs2 - (1/8 : ℝ) * hS2

theorem wishpool_solution : wishpool_target_prop :=
  ⟨fun E α hE hN hα0 hα1 hLGI => check4a E α hE hN hα0 hα1 hLGI,
   fun α hα0 hα1 => check4b α hα0 hα1⟩
