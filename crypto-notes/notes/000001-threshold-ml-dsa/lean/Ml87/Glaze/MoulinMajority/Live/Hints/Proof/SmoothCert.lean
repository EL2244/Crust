import Ml87.Glaze.Common.Smoothing.Proof.Image
-- A copy of `MoulinMajority.Live.Hints.Proof.SmoothCert`, cut to what is used here, with no constant changed.
/-! # The certificate of smoothing, with room for a narrow second part -/
namespace MoulinMajority.Live.Hints.Cert
open Real Finset Matrix Common Common.Smoothing

def blockOK' (U P0 : ℚ) (L : List Row) : Bool :=
  decide (10 ≤ U) && decide (U ≤ 20000000000) && decide (0 ≤ P0) &&
    decide (2 * (3141593 / 1000000) * U ≤ P0 ^ 2) &&
    (List.range 257).all (rowOK U (P0 * (1 + 1 / 1000000000)) L)

theorem th_pow_le' {u : ℝ} (hu : 0 < u) (hu2 : u ≤ 20000000000) {j : ℕ} (hj : j ≤ 256) :
    th u 0 ^ j ≤ (Wq : ℝ) := by
  have h1 := one_le_th_zero hu
  have hπ : π < 3.15 := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have h60 : 60 ≤ dualVar u := by
    unfold dualVar
    rw [le_div_iff₀ (by positivity)]
    have : π ^ 2 ≤ 10 := by nlinarith
    have h3 : π ^ 2 * u ≤ 10 * 20000000000 := by gcongr
    have : ((q : ℕ) : ℝ) ^ 2 = 70231389093889 := by norm_num [q]
    rw [this]; linarith
  have h2 : th u 0 ≤ 1 + 1 / 2 ^ 1000 := by
    rw [th_zero hu]; have := eps_le_1000 h60; exact add_le_add_right this 1
  have h3 : (((1 + 1 / 2 ^ 1000 : ℚ) ^ 256 : ℚ) : ℝ) ≤ (Wq : ℝ) := Rat.cast_le.2 pow_W
  rw [Rat.cast_pow, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] at h3
  calc th u 0 ^ j ≤ th u 0 ^ 256 := pow_le_pow_right₀ h1 hj
    _ ≤ (1 + 1 / 2 ^ 1000) ^ 256 := pow_le_pow_left₀ (by linarith) h2 _
    _ ≤ _ := h3

theorem row_sound' {U P : ℚ} {L : List Row} (hU : (0 : ℝ) < U) (h2 : (U : ℝ) ≤ 20000000000)
    (hth : theta U 0 ≤ (P : ℝ)) {d : ℕ} (hd : d ≤ 256) (hr : rowOK U P L d = true)
    (J : Finset (Fin 256)) (hJ : #J = 256 - d)
    (ih : 0 < d → ∀ J' : Finset (Fin 256), #J' = 256 - (d - 1) → SJ (th U) J' ≤ (bnd L (d - 1) : ℝ)) :
    SJ (th U) J ≤ (bnd L d : ℝ) := by
  unfold rowOK at hr
  unfold bnd
  generalize L.getD d default = r at hr ⊢
  simp only at hr
  split_ifs at hr with t0 t1
  · have hr' : ((P ^ d * Wq : ℚ) : ℝ) ≤ (r.val : ℝ) := Rat.cast_le.2 (of_decide_eq_true hr)
    rw [Rat.cast_mul, Rat.cast_pow] at hr'
    refine (SJ_le_i hU J).trans (le_trans ?_ hr')
    have h0 := (theta_pos hU 0).le
    rw [show 256 - #J = d by omega]
    exact mul_le_mul (pow_le_pow_left₀ h0 hth d) (th_pow_le' hU h2 (by omega))
      (pow_nonneg (th_nonneg _ _) _) (pow_nonneg (h0.trans hth) _)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨ha, hT⟩, hf⟩, hK⟩, hB⟩ := hr
    have hT' : (1 : ℝ) ≤ r.T := by exact_mod_cast hT
    have ha' : (r.r2 : ℝ) ^ 256 ≤ (q : ℝ) ^ (2 * #J) := by rw [hJ]; exact_mod_cast ha
    have hii := SJ_le_ii hU hT' (Nat.cast_nonneg r.r2) J ha'
    have hK' : (r.K U : ℝ) < 1 := by exact_mod_cast hK
    have hB' : (1 : ℝ) ≤ (r.val : ℝ) * (1 - (r.K U : ℝ)) := by exact_mod_cast hB
    have hS := one_le_SJ hU J
    have hy : (r.r2 : ℝ) * (1 - 1 / (r.T : ℝ)) / (2 * U) = r.n + (r.f U : ℝ) := by
      unfold Row.f; push_cast; ring
    have hL : (0 : ℝ) < (expLB r.n (r.f U) : ℝ) := by exact_mod_cast expLB_pos r.n hf
    have hKle : (r.T : ℝ) ^ 128 * exp (-((r.r2 : ℝ) * (1 - 1 / (r.T : ℝ)) / (2 * U))) ≤ (r.K U : ℝ) := by
      rw [hy, Real.exp_neg, ← div_eq_mul_inv]
      unfold Row.K
      rw [Rat.cast_div, Rat.cast_pow]
      exact div_le_div_of_nonneg_left (pow_nonneg (by linarith) _) hL (expLB_le r.n hf)
    have h3 : SJ (th U) J - 1 ≤ (r.K U : ℝ) * SJ (th U) J :=
      hii.trans (mul_le_mul_of_nonneg_right hKle (by linarith))
    have h4 : SJ (th U) J * (1 - (r.K U : ℝ)) ≤ (r.val : ℝ) * (1 - (r.K U : ℝ)) := by linarith
    exact le_of_mul_le_mul_right h4 (by linarith)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨hd0, hB⟩ := hr
    have hB' : ((q : ℕ) : ℝ) * (bnd L (d - 1) : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast hB
    have hne : J ≠ univ := by
      intro h; rw [h, card_univ, Fintype.card_fin] at hJ; omega
    obtain ⟨a, ha⟩ : ∃ a, a ∉ J := by
      by_contra hc; push Not at hc; exact hne (eq_univ_iff_forall.2 hc)
    refine (SJ_le_iii hU J a).trans (le_trans ?_ hB')
    exact mul_le_mul_of_nonneg_left (ih hd0 _ (by rw [card_insert_of_notMem ha]; omega))
      (Nat.cast_nonneg _)

theorem block_sound' {U P0 : ℚ} {L : List Row} (h : blockOK' U P0 L = true) :
    ∀ d ≤ 256, ∀ J : Finset (Fin 256), #J = 256 - d → SJ (th U) J ≤ (bnd L d : ℝ) := by
  simp only [blockOK', Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨h10, h2⟩, hP⟩, hP2⟩, hrows⟩ := h
  have h10' : (10 : ℝ) ≤ U := by exact_mod_cast h10
  have h2' : (U : ℝ) ≤ 20000000000 := by exact_mod_cast h2
  have hU : (0 : ℝ) < U := by linarith
  have hth := theta_le_P h10 hP hP2
  generalize P0 * (1 + 1 / 1000000000) = P at hrows hth
  intro d
  induction d with
  | zero =>
    intro hd J hJ
    have hr := hrows 0 (by norm_num)
    exact row_sound' hU h2' hth (by omega) hr J hJ (fun h => absurd h (lt_irrefl 0))
  | succ d ih =>
    intro hd J hJ
    have hr := hrows (d + 1) (by omega)
    exact row_sound' hU h2' hth hd hr J hJ (fun _ J' hJ' => ih (by omega) J' (by simpa using hJ'))

end MoulinMajority.Live.Hints.Cert
