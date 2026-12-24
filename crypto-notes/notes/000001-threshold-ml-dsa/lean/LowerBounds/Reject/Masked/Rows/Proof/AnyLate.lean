import LowerBounds.Reject.Masked.Rows.Proof.AnyCells
/-! # The bound from a whole chain, for any number of signers -/
noncomputable section
namespace LowerBounds.Reject.Masked.Rows.Cell
open Real Finset ProbabilityTheory
open LowerBounds.Reject.Gauss (discount)
open LowerBounds.Reject.Masked.Counts LowerBounds.Reject.Masked.Counts.Cells
open scoped ENNReal

variable {T M L : ℕ} {D ι : Type} [MeasurableSpace D] [Fintype ι] [DecidableEq ι] {P : Model T 11 256 M D}

theorem both_cell {K Bq ϱ ϱ' t E R : ℝ} (hK : 2 ≤ K) (hB : 1 / tail K ≤ Bq) (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ ϱ') (h2 : ϱ' < 1) (ht : 0 < t)
    (htK : t ^ 2 * (1 + ϱ') ≤ K ^ 2 * (1 - ϱ')) (hE : 0 < E) (h : E ≤ exp (t ^ 2 / 2)) (R0 : 0 ≤ R)
    (hR : 1 ≤ R * (1 / K - 1 / K ^ 3 + 3 / K ^ 5 - 15 / K ^ 7)) :
    both K ϱ ≤ R * (1 / (2.50662 * E)) * ((1 + ϱ') / (K * t)) * Bq := by
  have hp := tail_pos K
  have K0 : 0 < K := by linarith
  have r0 : 0 ≤ ϱ' := h0.trans h1
  have h3 : gaussianPDFReal 0 1 K / tail K ≤ R := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left (tail_ge hK) R0, mul_le_mul_of_nonneg_left hR (gaussianPDFReal_nonneg 0 1 K)]
  refine (both_le K0 h0 h1 h2 ht htK).trans (le_trans (le_of_eq ?_)
    (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul h3 (pdf_le hE h) (gaussianPDFReal_nonneg _ _ _) R0)
      (show 0 ≤ (1 + ϱ') / (K * t) by positivity)) hB (by positivity) (by positivity)))
  field_simp

theorem loss_cell {y ω p q : ℝ} (p0 : 0 < p) (q0 : 0 < q) (hp : p ^ 2 ≤ 1 - y) (hq : q ^ 2 ≤ 1 - 2 * y) (h : 1 / p + 1 / q - 2 ≤ ω) :
    1 / √(1 - y) + 1 / √(1 - 2 * y) - 1 ≤ exp ω := by
  linarith [one_div_le_one_div_of_le p0 (le_sqrt_of_sq_le hp), one_div_le_one_div_of_le q0 (le_sqrt_of_sq_le hq),
    add_one_le_exp ω]

/-- The count from a whole chain of value `v` whose first level has a value of `lo` or more, with `α' = 40`. -/
theorem late {X : Chain T M L ι} {Ξ : Fin T → Euc (Fin M ⊕ ι)} (hP : P.Ok 49) (hR : Ref P) (hX : X.Ok P.key)
    (hp : ∀ J, 0 < X.pad J) (hΞ : X.Shift Ξ) (hK : KeyFree P X.miss X.lack (1 / 2 ^ 64)) {C v lo inv ς : ℝ} (hc : crowd X ≤ C)
    (hv : value Ξ = v) (hlo : lo ≤ one X Ξ) (hG : X.Gap (1 / inv)) (hPk : X.Peak Ξ ς) {K m Bq : ℝ}
    (hm : ∀ κ, 0 < κ → κ ≤ 4 → m ≤ depth K κ) (hB : 1 / tail K ≤ Bq) (k : ℕ) (κ j s b b2 l ω p q u₁ u₂ ϱ' t Et Es E x₁ x₂ : ℝ)
    (e1 : Et ≤ exp (t ^ 2 / 2)) (e2 : exp (κ + (s - 1) * b2 / 2) ≤ Es) (e3 : E ≤ exp (κ - ω))
    (n0 : 0 < k ∧ 7 ≤ K ∧ K ≤ 8 ∧ 0 ≤ m ∧ 0 < inv ∧ 0 < v ∧ 0 ≤ lo ∧ 0 ≤ b ∧ 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ x₁ + x₂ < 1 ∧ 0 < t ∧ 0 < Et)
    (n1 : 0 < κ ∧ κ ≤ 4 ∧ 1 ≤ j ∧ κ * (40 / 39) / 2 ≤ j ∧ j ≤ 2 ∧ 0 ≤ ς ∧ ς ≤ 1 ∧ 1 < s ∧ u₁ ≤ u₂ ∧ u₂ ≤ 1)
    (n2 : b ^ 2 ≤ T ^ 2 * (v * 0.000411182251) ∧ T ^ 2 * (v * 0.000411182252) ≤ b2 ∧ b2 * 49 * 0.10105 / 256 ≤ l)
    (n3 : 0 < p ∧ 0 < q ∧ p ^ 2 ≤ 1 - 40 * l ∧ q ^ 2 ≤ 1 - 2 * (40 * l) ∧ 1 / p + 1 / q - 2 ≤ 40 * ω)
    (n4 : j * 49 * ς / 128 * 0.092265 ≤ u₁ * (1 - j * 49 * ς / 128 * 0.10105) ∧
      j * 49 / 128 * 0.092265 ≤ u₂ * (1 - j * 49 / 128 * 0.10105))
    (n5 : (s + 1) / (s - 1) * (1 - lo / v) ≤ ϱ' ∧ ϱ' < 1 ∧ t ^ 2 * (1 + ϱ') ≤ K ^ 2 * (1 - ϱ') ∧
      1 ≤ 8.2 * (1 / K - 1 / K ^ 3 + 3 / K ^ 5 - 15 / K ^ 7))
    (n6 : Bq * (2 * T * (1 / 2 ^ 64) * inv) ≤ x₁ ^ 2 ∧
      4 * (1 / 2 ^ 64) * Es * (8.2 * (1 / (2.50662 * Et)) * ((1 + ϱ') / (K * t)) * Bq * C) ≤ x₂ ^ 2)
    (n7 : κ ≤ m * b * (1 - (u₁ * (1 - (1 - lo / v)) + u₂ * (1 - lo / v)) / 2))
    (n8 : k ≤ 10 * (E * ((1 - x₁) * (1 - x₁ - x₂)))) : P.pass ≤ 10 / k := by
  obtain ⟨k0, K7, -, m0, i0, v0, lo0, b0, x1, x2, x3, t0, Et0⟩ := n0
  obtain ⟨κ0, κ4, j1, j2, j3, s0, s1, s2, u1, u2⟩ := n1
  obtain ⟨p0, q0, hp', hq', hω⟩ := n3
  have l0 : 0 ≤ 1 - X.share Ξ 0 := by
    rw [share_zero, sub_nonneg, div_le_one (hv ▸ v0)]; exact one_le_value X Ξ
  have l1 : 1 - X.share Ξ 0 ≤ 1 - lo / v := by
    rw [share_zero, hv]; exact sub_le_sub_left (div_le_div_of_nonneg_right hlo v0.le) 1
  have l2 : 1 - lo / v ≤ 1 := sub_le_self _ (by positivity)
  have b1 : 0 ≤ P.base 49 := le_trans (by norm_num) hR.1.1
  have hbb : ((T : ℝ) * √(value Ξ * P.base 49)) ^ 2 ≤ b2 := by
    rw [hv, mul_pow, sq_sqrt (by positivity)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR.1.2 v0.le) (by positivity)).trans n2.2.1
  have hbl := length_ge hR hv.ge v0.le n2.1
  have hs : 0 ≤ (s + 1) / (s - 1) := div_nonneg (by linarith only [s2]) (by linarith only [s2])
  have hϱ : (s + 1) / (s - 1) * (1 - X.share Ξ 0) ≤ ϱ' := (mul_le_mul_of_nonneg_left l1 hs).trans n5.1
  have tp := tail_pos K
  refine (sharp_holds T 11 256 M L D ι P X Ξ 49 (1 / 2 ^ 64) K κ (1 / inv) ς (40 / 39) 40 s j l ω x₁ x₂ hP hX hp hΞ
    (by positivity) hK (by linarith only [K7]) κ0 (by positivity) hG hPk s1 (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩) s2
    j1 j2 (fun r => ?_) (fun r => ?_) (by linarith only [pow_pos q0 2, hq']) (hϱ.trans_lt n5.2.1) ?_ ?_ ?_ ?_ x3).trans (ofReal_ten k0 ?_)
  · have := mul_le_mul hbb (hR.2.1 r).2 (hR.2.1 r).1 ((sq_nonneg _).trans hbb)
    push_cast
    linarith only [n2.2.2, this]
  · have := hR.2.1 r
    push_cast
    nlinarith only [this.1, this.2, j1, j3]
  · rw [mul_assoc 2]; exact loss_cell p0 q0 hp' hq' hω
  · rw [← sqrt_mul (by positivity)]
    exact sqrt_le_iff.2 ⟨x1, le_trans (mul_le_mul hB (le_of_eq (by field_simp)) (by positivity)
      (le_trans (by positivity) hB)) n6.1⟩
  · have c0 : ∀ r : Fin (L + 1), 0 ≤ ∑ J with X.level J ≤ r, (1 + 1 / X.pad J) := fun r =>
      sum_nonneg fun J _ => by have := hp J; positivity
    have c1 : ∑ r with r ≠ 0 ∧ X.share Ξ r ≠ 0, ∑ J with X.level J ≤ r, (1 + 1 / X.pad J) ≤ C :=
      (sum_le_sum_of_subset_of_nonneg (fun r hr => by simp only [mem_filter] at hr ⊢; exact ⟨hr.1, hr.2.1⟩)
        fun r _ _ => c0 r).trans hc
    have c2 := both_cell (by linarith only [K7]) hB (mul_nonneg hs l0) hϱ n5.2.1 t0 n5.2.2.1 Et0 e1 (by norm_num) n5.2.2.2
    have c3 := mul_le_mul c2 c1 (sum_nonneg fun r _ => c0 r) ((both_nonneg _ _).trans c2)
    have c5 := mul_nonneg (both_nonneg K ((s + 1) / (s - 1) * (1 - X.share Ξ 0)))
      (sum_nonneg (s := {r | r ≠ 0 ∧ X.share Ξ r ≠ 0}) fun r _ => c0 r)
    have c4 : exp κ * exp ((s - 1) * (T * √(value Ξ * P.base 49)) ^ 2 / 4) ^ 2 ≤ Es := by
      rw [← exp_nat_mul, ← exp_add]
      refine (exp_le_exp.2 ?_).trans e2
      push_cast
      linarith only [mul_le_mul_of_nonneg_left hbb (sub_pos.2 s2).le]
    refine le_of_sq (le_trans ?_ n6.2) x2
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt c5]
    exact mul_le_mul (by linarith only [c4]) c3 c5 (mul_nonneg (by norm_num) (le_trans (by positivity) c4))
  · have d1 := discount_ref hR (τ := j * 49 * ς) (by positivity) le_rfl (by nlinarith only [j1, j3, s0, s1]) n4.1
    have d2 := discount_ref hR (τ := j * 49) (by positivity) le_rfl (by linarith only [j3]) n4.2
    have d3 := two_powers d1 d2 u1 l0 l1 (l1.trans l2)
    have d4 := hm κ κ0 κ4
    refine n7.trans (mul_le_mul (mul_le_mul d4 hbl b0 (m0.trans d4)) d3 ?_ (mul_nonneg (m0.trans d4) (b0.trans hbl)))
    linarith only [mul_nonneg (sub_nonneg.2 u1) (sub_nonneg.2 l2), u2]
  · have a2 : 0 < (1 - x₁) * (1 - x₁ - x₂) := mul_pos (by linarith only [x2, x3]) (by linarith only [x3])
    rw [show -κ + ω = -(κ - ω) by ring, exp_neg, div_le_div_iff₀ a2 (by exact_mod_cast k0), inv_mul_le_iff₀ (exp_pos _),
      mul_left_comm]
    exact n8.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e3 a2.le) (by norm_num))

end LowerBounds.Reject.Masked.Rows.Cell
