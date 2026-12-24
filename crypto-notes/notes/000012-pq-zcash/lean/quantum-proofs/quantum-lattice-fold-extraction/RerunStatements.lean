import LatticeFold.Rerun
import LatticeFold.FoldPins
/-! The statements on rerunning. The kept state under the key κ is √(w/e)·Πφ, where e is the weight of Π and
w = keptAt s e. So every weight and advantage is that of one run with the key κ weighted by w/e. -/
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets Run
variable {𝕊 : Sets} {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ} {A K : Type} [Fintype A] [Fintype K]

/-- P, the probability that a run is kept. -/
def keptAll (wK : K → ℝ) (𝔯 : K → Run 𝕊 μ0 ε A) (s : ℝ) : ℝ := mean wK fun κ => keptAt s (𝔯 κ).w0
/-- The weights of the keys for the kept run. -/
def keptW (wK : K → ℝ) (𝔯 : K → Run 𝕊 μ0 ε A) (s : ℝ) (κ : K) : ℝ := wK κ * (keptAt s (𝔯 κ).w0 / (𝔯 κ).w0)

/-- Some s is admissible. -/
theorem admissible_exists {wK : K → ℝ} (k0 : ∀ κ, 0 ≤ wK κ) (k1 : ∑ κ, wK κ = 1) (𝔯 : K → Run 𝕊 μ0 ε A) {b : ℝ} (b0 : 0 < b)
    (hb : b ≤ mean wK fun κ => (𝔯 κ).w0) :
    ∃ s, b / 2 ≤ s ∧ s ≤ 1 ∧ b / (2.01 * Real.log (2 / b)) ≤ s * keptAll wK 𝔯 s :=
  admissible_core ⟨k0, k1⟩ (fun _ => ⟨sq_nonneg _, good_le⟩) b0 hb

/-- The count of acceptances: no run has a first acceptance, a zeroth acceptance is certain, and one more run is
accepted with probability e. Under the new weights the accepting state has weight P. -/
theorem kept_pinned (e : ℝ) : (∀ M, kept M 0 e = 1) ∧ (∀ j, kept 0 (j + 1) e = 0) ∧
    (∀ M j, kept (M + 1) (j + 1) e = e * kept M j e + (1 - e) * kept M (j + 1) e) ∧
    ∀ (wK : K → ℝ) (𝔯 : K → Run 𝕊 μ0 ε A) s, mean (keptW wK 𝔯 s) (fun κ => (𝔯 κ).w0) = keptAll wK 𝔯 s := by
  refine ⟨fun M => by have := kept_rest M 0 e; simp at this; linarith, fun j => by simp [kept], fun M j => ?_,
    fun wK 𝔯 s => sum_congr rfl fun κ _ => ?_⟩
  · have h : (1 - e) * kept M (j + 1) e = ∑ i ∈ range (M + 1),
        if j ≤ i then e ^ (i + 1) * (1 - e) ^ (M - i) * M.choose (i + 1) else 0 := by
      rw [kept, sum_range_succ', if_neg (by omega), add_zero, sum_range_succ, Nat.choose_succ_self, mul_sum]
      simp only [Nat.cast_zero, mul_zero, ite_self, add_zero, add_le_add_iff_right]
      refine sum_congr rfl fun i hi => ?_
      rw [show M - i = M - (i + 1) + 1 by have := mem_range.1 hi; omega]
      split_ifs <;> ring
    rw [h, kept, kept, sum_range_succ', if_neg (by omega), add_zero, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [add_le_add_iff_right, Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add]
    split_ifs <;> ring
  · rw [keptW, mul_assoc]
    rcases eq_or_ne (𝔯 κ).w0 0 with z | z
    · have := high_tail (M := tries s) (j := 2 ^ 16) le_rfl zero_le_one le_rfl (by norm_num)
      rw [one_pow, one_mul, zero_mul, zero_mul, zero_mul] at this
      beta_reduce
      rw [z, mul_zero, mul_zero, keptAt, le_antisymm this (kept_nn le_rfl zero_le_one), mul_zero]
    · beta_reduce; rw [div_mul_cancel₀ _ z]

/-- Rerunning. For an admissible s, with b replaced by 1 and a by a' = 1.12a/s in the thresholds, and b replaced by P in
the computational hypotheses, the views are a witness and Fin passes with probability at least 0.12P. -/
theorem rerunning {wK : K → ℝ} (k0 : ∀ κ, 0 ≤ wK κ) (k1 : ∑ κ, wK κ = 1) {𝔯 : K → Run 𝕊 μ0 ε A} {q : ℕ} {a' b s P : ℝ}
    (hr : 𝕊.r = 3) (hk : 1 ≤ 𝕊.k ∧ 𝕊.k ≤ 11) (b0 : 1 / 2 ^ 64 ≤ b) (b1 : b ≤ 1) (s0 : 0 < s) (s1 : s ≤ 1)
    (hP : P = keptAll wK 𝔯 s) (adm : b / (2.01 * Real.log (2 / b)) ≤ s * P) (ha : a' = 1.12 * (4 * (q + 1) * (q + 4)) / s)
    (t : ∀ κ, (𝔯 κ).𝒜.q = q ∧ (𝔯 κ).τ0 = 1 / (256 * a') ∧ (𝔯 κ).β0 = 1 / 768 ∧
      (𝔯 κ).τ1 = (8 * Fintype.card 𝕊.O * (1 / (2560 * 𝕊.k * a'))) ^ 2 ∧ (𝔯 κ).β1 = 1 / (2560 * 𝕊.k))
    (hμ : μ0 / Fintype.card 𝕊.O ≤ 1 / (2560 * 𝕊.k * a'))
    (hε : 16 * (Real.log (2 / √(1 / 768)) / √(1 / (256 * a')) + 2) ^ 2 * ∑ j, ε j ≤ 1)
    (h : Hard (keptW wK 𝔯 s) 𝔯 (P / 2 ^ 12) (P / 2 ^ 10) (P / 2 ^ 15) (P / 2 ^ 9) (√P / 8)) :
    0.12 * P ≤ mean (keptW wK 𝔯 s) fun κ =>
      ∑ a, ∑ W, if (𝔯 κ).P.Wit a.1.1 (a.2.1 0) W then ‖(𝔯 κ).extract a W ((𝔯 κ).start 1)‖ ^ 2 else 0 := by
  have f1 : ∀ κ, 0 ≤ (𝔯 κ).w0 ∧ (𝔯 κ).w0 ≤ 1 := fun _ => ⟨sq_nonneg _, good_le⟩
  have kp : (1 : ℝ) ≤ 𝕊.k := Nat.one_le_cast.2 hk.1
  have O0 : (0 : ℝ) < Fintype.card 𝕊.O := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨𝕊.o0⟩)
  have ap : 0 < a' := by rw [ha]; positivity
  have big := admissible_big b0 b1 s1 (hP ▸ Law.ge ⟨k0, k1⟩ fun κ => kept_nn (f1 κ).1 (f1 κ).2) adm
  have Pp : 0 < P := lt_of_lt_of_le (by positivity) big
  have m : ∑ κ, keptW wK 𝔯 s κ ≤ 1.12 / s * P := hP ▸ mass_le ⟨k0, k1⟩ f1 s0 s1 (big.trans_eq hP)
  have v0 : ∀ κ, 0 ≤ keptW wK 𝔯 s κ := fun κ => mul_nonneg (k0 κ) (div_nonneg (kept_nn (f1 κ).1 (f1 κ).2) (f1 κ).1)
  have w := ((kept_pinned (K := K) (A := A) 0).2.2.2 wK 𝔯 s).trans hP.symm
  have sane : ∀ κ, (𝔯 κ).Sane := fun κ => by
    obtain ⟨-, a, b, c, d⟩ := t κ
    exact ⟨by rw [a]; positivity, by rw [b]; norm_num, by rw [b]; norm_num, by rw [c]; positivity, by rw [d]; positivity,
      by rw [d, div_lt_one (by positivity)]; linarith⟩
  have e : ∀ κ, (𝔯 κ).a = a' * (s / 1.12) := fun κ => by rw [Run.a, (t κ).1, ha, hr]; field_simp; norm_num
  have av : ∀ x y : ℝ, 0 ≤ x → mean (keptW wK 𝔯 s) (fun κ => x * (s / 1.12) + y * (𝔯 κ).w0) ≤ (x + y) * P := fun x y x0 => by
    rw [mean_add, mean_mul _ (fun κ => (𝔯 κ).w0), w, mean, ← sum_mul, add_mul]
    refine add_le_add ((mul_le_mul_of_nonneg_right m (by positivity)).trans_eq ?_) le_rfl
    field_simp
  have := weighted_core v0 (ηb := P / (2560 * 𝕊.k)) (fr := P / 128) (by omega) sane (fun κ => (t κ).2.1)
    (fun κ => (t κ).2.2.1) (by positivity) (by positivity)
    (fun κ j => (fork_weight (sane κ) (by positivity) (t κ).2.2.2.1 (by rwa [div_le_iff₀' O0] at hμ) j).trans_eq (by
      rw [e, (t κ).2.2.2.2]; show _ = 9 / (2560 * 𝕊.k) * (s / 1.12) + 1 / (2560 * 𝕊.k) * (𝔯 κ).w0; rw [w0]; field_simp))
    ((av _ _ (by positivity)).trans_eq (by field_simp; norm_num))
    (fun κ => (stale_weight (sane κ)).trans_eq (by
      rw [e, (t κ).2.1, (t κ).2.2.1, hr]; show _ = 1 / 256 * (s / 1.12) + 1 / 256 * (𝔯 κ).w0; rw [w0]; field_simp; push_cast; ring))
    ((av _ _ (by positivity)).trans_eq (by ring)) hε (by positivity) h
  rw [show bound 𝕊.r = bound 3 by rw [hr]] at this
  have z := this.trans (four_bound hk.2 Pp)
  simp only [Run.fail, mean_sub] at z
  have w' : mean (keptW wK 𝔯 s) (fun κ => ‖pj (𝔯 κ).good (𝔯 κ).𝒜.φ‖ ^ 2) = P := w
  linarith

/-- The chance of success is that of acceptance less that of failure. -/
theorem success_eq (𝔯 : Run 𝕊 μ0 ε A) :
    (∑ a, ∑ W, if 𝔯.P.Wit a.1.1 (a.2.1 0) W then ‖𝔯.extract a W (𝔯.start 1)‖ ^ 2 else 0) = 𝔯.w0 - 𝔯.fail :=
  (sub_sub_cancel _ _).symm
/-- The hypotheses on rerunning hold together: for the honest prover of the small protocol, at b = 1 and q = 1, an
admissible s with the thresholds of rerunning gives P ≥ 1/2, and the views are a witness with probability at least 0.12P. -/
theorem rerun_instance {F : Type} [Field F] [Fintype F] (hF : 2 ^ 133 ≤ Fintype.card F) (w : F) :
    ∃ s a' : ℝ, 0 < s ∧ s ≤ 1 ∧ a' = 1.12 * (4 * ((1 : ℕ) + 1) * ((1 : ℕ) + 4)) / s ∧
      let 𝔯 := fun _ : Unit => toyRun w false false (1 / (256 * a')) (1 / 768)
        ((8 * Fintype.card Unit * (1 / (2560 * (8 : ℕ) * a'))) ^ 2) (1 / (2560 * (8 : ℕ)))
      let P := keptAll (fun _ => 1) 𝔯 s
      (𝔯 ()).𝒜.q = 1 ∧ (𝔯 ()).w0 = 1 ∧ 1 / (2.01 * Real.log (2 / 1)) ≤ s * P ∧
      (1 / Fintype.card F : ℝ) ≤ 1 / (2560 * (8 : ℕ) * a') ∧
      Hard (keptW (fun _ => 1) 𝔯 s) 𝔯 (P / 2 ^ 12) (P / 2 ^ 10) (P / 2 ^ 15) (P / 2 ^ 9) (√P / 8) ∧
      1 / 2 ≤ P ∧ 0.12 * P ≤ mean (keptW (fun _ => 1) 𝔯 s) fun κ => (𝔯 κ).w0 - (𝔯 κ).fail := by
  obtain ⟨s, s0, s1, adm⟩ := admissible_exists (wK := fun _ : Unit => 1) (fun _ => zero_le_one) (by simp)
    (fun _ => toyRun w false false 0 0 0 0) one_pos (by simp [mean, toy_w0])
  have e : ∀ τ0 β0 τ1 β1, keptAll (fun _ : Unit => 1) (fun _ => toyRun w false false τ0 β0 τ1 β1) s
      = keptAll (fun _ : Unit => 1) (fun _ => toyRun w false false 0 0 0 0) s := fun _ _ _ _ => by
    simp only [keptAll, toy_w0]
  have sp : 0 < s := by linarith
  obtain ⟨P, hP⟩ : ∃ P, P = keptAll (fun _ : Unit => 1) (fun _ => toyRun w false false 0 0 0 0) s := ⟨_, rfl⟩
  have big : 1 / 2 ≤ P := by
    rw [← hP, div_one] at adm
    have : 1 / 2 ≤ 1 / (2.01 * Real.log 2) := one_div_le_one_div_of_le (by have := Real.log_two_gt_d9; positivity)
      (by linarith [Real.log_two_lt_d9])
    by_contra! k
    nlinarith
  obtain ⟨a', ha⟩ : ∃ a' : ℝ, a' = 1.12 * (4 * ((1 : ℕ) + 1) * ((1 : ℕ) + 4)) / s := ⟨_, rfl⟩
  have a1 : a' ≤ 90 := by rw [ha, div_le_iff₀ sp]; push_cast; linarith
  have a0 : 0 < a' := by rw [ha]; positivity
  rw [← hP] at adm
  have b : (2 : ℝ) ^ 133 ≤ Fintype.card F := by exact_mod_cast hF
  have k := rerunning (wK := fun _ : Unit => 1) (𝔯 := fun _ => toyRun w false false (1 / (256 * a')) (1 / 768)
      ((8 * Fintype.card Unit * (1 / (2560 * (8 : ℕ) * a'))) ^ 2) (1 / (2560 * (8 : ℕ))))
    (b := 1) (fun _ => zero_le_one) (by simp) rfl ⟨by norm_num, by norm_num⟩ (by norm_num) le_rfl sp s1
    (hP.trans (e ..).symm) adm ha (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (by
      simp only [Bool.false_eq_true, if_false, Fintype.card_unit, Nat.cast_one, div_one]
      refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ b)
      push_cast; linarith) (by simp)
    (toy_hard w false false (fun _ => rfl) _ (by positivity) (by positivity) (by positivity) (by positivity) (by positivity))
  refine ⟨s, a', sp, s1, ha, rfl, toy_w0 .., ?_, ?_, ?_, ?_, ?_⟩
  · rw [e, ← hP]; exact adm
  · refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ b)
    push_cast; linarith
  · rw [e, ← hP]
    exact toy_hard w false false (fun _ => rfl) _ (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
  · rw [e, ← hP]; exact big
  · rw [e, ← hP]
    simpa only [success_eq] using k
end LatticeFold
