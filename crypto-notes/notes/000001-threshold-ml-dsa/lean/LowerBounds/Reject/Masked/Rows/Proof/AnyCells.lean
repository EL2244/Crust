import LowerBounds.Reject.Masked.Rows.Proof.AnyDefs
import LowerBounds.Reject.Masked.Counts.Proof.CellsLate
import LowerBounds.Reject.Masked.Proof.All
/-! # The bounds at the pair (1.41, 6.3), for any number of signers -/
noncomputable section
namespace LowerBounds.Reject.Masked.Rows.Cell
open Real Finset ProbabilityTheory
open LowerBounds.Reject.Gauss (discount)
open LowerBounds.Reject.Masked.Counts LowerBounds.Reject.Masked.Counts.Cells
open scoped ENNReal

variable {T M L : ℕ} {D ι : Type} [MeasurableSpace D] [Fintype ι] [DecidableEq ι] {P : Model T 11 256 M D}

/-- What the counts read of the widths and deviations. -/
def Ref (P : Model T 11 256 M D) : Prop :=
  (0.000411182251 ≤ P.base 49 ∧ P.base 49 ≤ 0.000411182252) ∧ (∀ r, 0 ≤ P.weight 49 r ∧ P.weight 49 r ≤ 0.10105) ∧
    ∑ r, P.weight 49 r ^ 2 ≤ 0.092265

theorem ref_of (hw : P.width = Gauss.width65) (hs : ∀ r, P.spread r = if r.val < 5 then 6.3 else 1.41) : Ref P := by
  have term : ∀ r : Fin 11, ((256 : ℕ) : ℝ) * 49 * P.spread r ^ 2 / P.width r ^ 2 =
      if r.val < 5 then 256 * 49 * 6.3 ^ 2 / 124000 ^ 2 else 256 * 49 * 1.41 ^ 2 / 24500 ^ 2 := fun r => by
    rw [hs, hw, Gauss.width65]; split_ifs <;> simp
  have hb : P.base 49 = 5 * (256 * 49 * 6.3 ^ 2 / 124000 ^ 2) + 6 * (256 * 49 * 1.41 ^ 2 / 24500 ^ 2) := by
    simp only [Model.base, term]; simp [Fin.sum_univ_succ]; ring
  refine ⟨by rw [hb]; norm_num, fun r => ?_, ?_⟩
  · rw [Model.weight, term, hb]; split_ifs <;> norm_num
  · simp only [Model.weight, term, hb]; simp [Fin.sum_univ_succ]; norm_num

theorem discount_ref (hR : Ref P) {τ τ' u : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ τ') (h2 : τ' ≤ 1000)
    (hu : τ' / 128 * 0.092265 ≤ u * (1 - τ' / 128 * 0.10105)) : exp (-u) ≤ discount (256 : ℕ) τ (P.weight 49) := by
  have hm : 0 < 1 - τ' / 128 * 0.10105 := by linarith
  have one : ∀ r, exp (-(τ' / 128 / (1 - τ' / 128 * 0.10105) * P.weight 49 r ^ 2)) ≤
      (1 - 2 * τ * P.weight 49 r / (256 : ℕ)) ^ P.weight 49 r := fun r => by
    obtain ⟨w0, w1⟩ := hR.2.1 r
    generalize P.weight 49 r = w at w0 w1
    have a1 : τ * w ≤ τ' * w := mul_le_mul_of_nonneg_right h1 w0
    have a2 : τ' * w ≤ τ' * 0.10105 := mul_le_mul_of_nonneg_left w1 (h0.trans h1)
    have hy : 1 - τ' / 128 * 0.10105 ≤ 1 - 2 * τ * w / (256 : ℕ) := by push_cast; linarith
    have hp := hm.trans_le hy
    rw [rpow_def_of_pos hp, exp_le_exp]
    have l1 := one_sub_inv_le_log_of_pos hp
    have l2 : -(τ' / 128 / (1 - τ' / 128 * 0.10105) * w) ≤ 1 - (1 - 2 * τ * w / (256 : ℕ))⁻¹ := by
      have e : 1 - (1 - 2 * τ * w / (256 : ℕ))⁻¹ = -(2 * τ * w / (256 : ℕ) / (1 - 2 * τ * w / (256 : ℕ))) := by
        have := hp.ne'
        generalize 2 * τ * w / (256 : ℕ) = y at this ⊢
        field_simp; ring
      rw [e, neg_le_neg_iff, div_mul_eq_mul_div]
      exact div_le_div₀ (by have := h0.trans h1; positivity) (by push_cast; linarith) hm hy
    nlinarith [mul_le_mul_of_nonneg_right (l2.trans l1) w0]
  refine le_trans ?_ (prod_le_prod₀ (fun r _ => (exp_pos _).le) fun r _ => one r)
  rw [← exp_sum, exp_le_exp, sum_neg_distrib, ← mul_sum, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ hm]
  exact (mul_le_mul_of_nonneg_left hR.2.2 (by have := h0.trans h1; positivity)).trans hu

theorem le_exp (k : ℕ) {x E : ℝ} (h0 : k ≤ x) (h : E ≤ 2.7182818283 ^ k * ∑ i ∈ range 10, (x - k) ^ i / i.factorial) :
    E ≤ exp x := by
  have hr : 0 ≤ x - k := by linarith
  rw [show exp x = exp 1 ^ k * exp (x - k) by rw [← exp_nat_mul, ← exp_add]; congr 1; ring]
  exact h.trans (mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le k) (sum_le_exp_of_nonneg hr 10)
    (sum_nonneg fun _ _ => by positivity) (by positivity))

theorem ofReal_ten {y : ℝ} {k : ℕ} (hk : 0 < k) (h : y ≤ 10 / k) : ENNReal.ofReal y ≤ 10 / (k : ℝ≥0∞) := by
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hk), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

theorem length_ge (hR : Ref P) {V : Type} [NormedAddCommGroup V] {Ξ : Fin T → V} {v b : ℝ} (hv : v ≤ value Ξ) (v0 : 0 ≤ v)
    (hb : b ^ 2 ≤ T ^ 2 * (v * 0.000411182251)) : b ≤ T * √(value Ξ * P.base 49) := by
  have h := mul_le_mul hv hR.1.1 (by norm_num) (v0.trans hv)
  refine le_of_sq ?_ (by positivity)
  rw [mul_pow, sq_sqrt ((by positivity : 0 ≤ v * 0.000411182251).trans h)]
  exact hb.trans (mul_le_mul_of_nonneg_left h (by positivity))

/-- The count from the first level alone. -/
theorem head {X : Chain T M 0 ι} {Ξ : Fin T → Euc (Fin M ⊕ ι)} (hP : P.Ok 49) (hR : Ref P) (hX : X.Ok P.key) (hΞ : X.Shift Ξ)
    (hK : KeyFree P X.miss X.lack (1 / 2 ^ 64)) {v inv ς : ℝ} (hv : v ≤ value Ξ) (hG : X.Gap (1 / inv)) (hPk : X.Peak Ξ ς)
    {K m Bq : ℝ} (hm : ∀ κ, 0 < κ → κ ≤ 4 → m ≤ depth K κ) (hB : 1 / tail K ≤ Bq ^ 2) (k : ℕ) (κ j b u x E : ℝ)
    (hE : E ≤ exp κ) (n0 : 0 < k ∧ 0 < K ∧ 0 ≤ m ∧ 0 ≤ Bq ∧ 0 < inv ∧ 0 ≤ v ∧ 0 ≤ b ∧ 0 ≤ x ∧ x < 1 ∧ u ≤ 2)
    (n1 : 0 < κ ∧ κ ≤ 4 ∧ 1 ≤ j ∧ κ / 2 ≤ j ∧ j ≤ 2 ∧ 0 ≤ ς ∧ ς ≤ 1) (n2 : b ^ 2 ≤ T ^ 2 * (v * 0.000411182251))
    (n3 : j * 49 * ς / 128 * 0.092265 ≤ u * (1 - j * 49 * ς / 128 * 0.10105)) (n4 : κ ≤ m * b * (1 - u / 2))
    (n5 : (1 + Bq) ^ 2 * (T * (1 / 2 ^ 64) * inv) ≤ x ^ 2) (n6 : k ≤ 10 * (E * (1 - x) ^ 2)) : P.pass ≤ 10 / k := by
  obtain ⟨k0, K0, m0, B0, i0, v0, b0, x0, x1, u2⟩ := n0
  obtain ⟨κ0, κ4, j1, j2, j3, s0, s1⟩ := n1
  have hj : max 1 (κ / 2) ≤ j := max_le j1 j2
  have hj0 : 0 ≤ max 1 (κ / 2) := zero_le_one.trans (le_max_left _ _)
  have hx : (1 + √(1 / tail K)) * √(T * (1 / 2 ^ 64) / (1 / inv)) ≤ x := by
    refine le_of_sq (le_trans ?_ n5) x0
    rw [mul_pow, sq_sqrt (by positivity)]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right (sqrt_le_iff.2 ⟨B0, hB⟩) 1) 2)
      (le_of_eq (by field_simp)) (by positivity) (by positivity)
  refine (firstLevel_holds T 11 256 M D ι P X Ξ 49 (1 / 2 ^ 64) K κ (1 / inv) ς hP hX hΞ (by positivity) hK K0 κ0
    (by positivity) hG hPk s1 (fun r => ?_) ?_ (hx.trans_lt x1)).trans (ofReal_ten k0 ?_)
  · have := hR.2.1 r
    push_cast
    nlinarith [this.1, this.2]
  · have d1 := discount_ref hR (τ := max 1 (κ / 2) * 49 * ς) (τ' := j * 49 * ς) (by positivity) (by gcongr) (by nlinarith) n3
    have d2 : 1 - u / 2 ≤ √(discount (256 : ℕ) (max 1 (κ / 2) * 49 * ς) (P.weight 49)) := by
      refine le_trans ?_ (sqrt_le_sqrt d1)
      rw [← exp_half]; linarith [add_one_le_exp (-u / 2)]
    have d3 := length_ge hR hv v0 n2
    exact n4.trans (mul_le_mul (mul_le_mul (hm κ κ0 κ4) d3 b0 (m0.trans (hm κ κ0 κ4))) d2 (by linarith)
      (mul_nonneg (m0.trans (hm κ κ0 κ4)) (b0.trans d3)))
  · have a1 : 0 < 1 - x := sub_pos.2 x1
    have a2 := pow_le_pow_left₀ a1.le (sub_le_sub_left hx 1) 2
    rw [exp_neg, div_le_div_iff₀ ((pow_pos a1 2).trans_le a2) (by exact_mod_cast k0), inv_mul_le_iff₀ (exp_pos _),
      mul_left_comm]
    exact n6.trans (mul_le_mul_of_nonneg_left (mul_le_mul hE a2 (by positivity) (exp_pos _).le) (by norm_num))

end LowerBounds.Reject.Masked.Rows.Cell
