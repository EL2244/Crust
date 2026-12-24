import LowerBounds.Reject.Masked.Rows.Proof.AnyNumbers
/-! # The counts on the best sharing, from its products -/
noncomputable section
namespace LowerBounds.Reject.Masked.Rows.Cell
open Real Finset
open LowerBounds.Reject.Masked.Counts LowerBounds.Reject.Masked.Counts.Cells

theorem best_three (h : Near 3 5 0.3038 0.304) {M : ℕ} {D : Type} [MeasurableSpace D] {a : Fin M → ℝ}
    {ψ : Sets 5 (3 - 1) → Fin M → ℝ} {S : Sets 5 3} {P : Model 3 11 256 M D} (hψ : Sharing a ψ) (hB : Best ψ)
    (hS : Signs a ψ 6.3 1.41 S P) : P.pass ≤ 10 / (16 : ℕ) := by
  have hP := hS.1
  have hR := ref_of hS.2.2.1 hS.2.2.2.1
  refine best_head h (by norm_num) hψ hB hS 0.1890548 1.164816 1.43679 0.41105 (by norm_num) fun X Ξ hX hΞ hK hv hG hk => ?_
  refine head hP hR hX hΞ hK hv hG hk depth_c (Bq := 17976770) (tail_c.trans (by norm_num)) 16
    0.515973 1 0.06565489 0.014753 0.00868979 1.675266 (le_exp 0 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem best_thirteen (h : Near 13 19 0.48740 0.48742) {M : ℕ} {D : Type} [MeasurableSpace D] {a : Fin M → ℝ}
    {ψ : Sets 19 (13 - 1) → Fin M → ℝ} {S : Sets 19 13} {P : Model 13 11 256 M D} (hψ : Sharing a ψ) (hB : Best ψ)
    (hS : Signs a ψ 6.3 1.41 S P) : P.pass ≤ 10 / (160 : ℕ) := by
  have hP := hS.1
  have hR := ref_of hS.2.2.1 hS.2.2.2.1
  refine best_head h (by norm_num) hψ hB hS 0.07116618 1.812005 1.95092 0.082817 (by norm_num) fun X Ξ hX hΞ hK hv hG hk => ?_
  refine head hP hR hX hΞ hK hv hG hk depth_d (Bq := 32751340) (tail_d.trans (by norm_num)) 160
    2.85601 1.42802 0.3548462 0.00419632 0.0384027 17.39197 (le_exp 2 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem best_seventeen (h : Near 17 25 0.515853 0.515858) {M : ℕ} {D : Type} [MeasurableSpace D] {a : Fin M → ℝ}
    {ψ : Sets 25 (17 - 1) → Fin M → ℝ} {S : Sets 25 17} {P : Model 17 11 256 M D} (hψ : Sharing a ψ) (hB : Best ψ)
    (hS : Signs a ψ 6.3 1.41 S P) : P.pass ≤ 10 / (440 : ℕ) := by
  have hP := hS.1
  have hR := ref_of hS.2.2.1 hS.2.2.2.1
  refine best_head h (by norm_num) hψ hB hS 0.05574597 1.950345 2.06551 0.062297 (by norm_num) fun X Ξ hX hΞ hK hv hG hk => ?_
  refine head hP hR hX hΞ hK hv hG hk depth_e (Bq := 40093400) (tail_e.trans (by norm_num)) 440
    3.898251 1.94915 0.4814174 0.00430904 0.0553161 49.31607 (le_exp 3 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem best_seven (h : GramSeven) (h' : PlacedSeven) {M : ℕ} {D : Type} [MeasurableSpace D] {a : Fin M → ℝ}
    {ψ : Sets 10 (7 - 1) → Fin M → ℝ} {S : Sets 10 7} {P : Model 7 11 256 M D} (hψ : Sharing a ψ) (hB : Best ψ)
    (hS : Signs a ψ 6.3 1.41 S P) : P.pass ≤ 10 / (39 : ℕ) := by
  have hP := hS.1
  have hR := ref_of hS.2.2.1 hS.2.2.2.1
  obtain ⟨γ, hγ, -, h5, -⟩ := h M ψ hB
  obtain ⟨g1, g2⟩ := abs_le.1 h5
  obtain ⟨y, hy⟩ : ∃ y, γ 5 = y * (1 + 1 / 200) := ⟨γ 5 / (1 + 1 / 200), by field_simp⟩
  have y0 : 0.3976 ≤ y := by norm_num at hy g1 ⊢; linarith
  have y1 : y ≤ 0.3979 := by norm_num at hy g2 ⊢; linarith
  have q0 : 0.1174 ≤ y / (1 + ((7 : ℕ) - 1) * y) := by rw [le_div_iff₀ (by push_cast; linarith)]; push_cast; linarith
  have q1 : y / (1 + ((7 : ℕ) - 1) * y) ≤ 0.1175 := by rw [div_le_iff₀ (by push_cast; linarith)]; push_cast; linarith
  refine carried (h' M a ψ hψ hB S) hS (fun v => ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else γ 5) (fun e he i j => ?_)
    (fun ι _ _ X Ξ hX hp hf hc hΞ hv hK hQ => ?_) fun X Ξ hX hf hΞ hv _ hQ => ?_
  · split_ifs with hij
    · subst hij; exact hB.1 _
    · rw [hγ, card_overlap (he i) (he j) hij]
  · obtain ⟨e1, e2, e3⟩ := padded_even (by norm_num) hX hΞ (by norm_num) hf hy (by linarith) (by linarith) hQ
    have hG : X.Gap (1 / 1.661) := fun c =>
      le_trans (mul_le_mul_of_nonneg_right (by norm_num at y1 ⊢; linarith) (by positivity)) (e1 c)
    have hk := e3 0.1619 (by push_cast at q1 ⊢; linarith)
    have hlo : 1.457 ≤ one X Ξ := by
      rw [e2, le_div_iff₀ (by norm_num), le_div_iff₀ (by linarith)]; linarith
    refine late hP hR hX hp hΞ hK hc hv hlo hG hk depth_c tail_c 39
      1.4197 1 11 0.180105 0.032439 0.0006275 0.000973 0.98737 0.97457 0.005755 0.03675 0.115 6.949 30500000000 4.874 4.1318 0.02019 0.0000028
      (le_exp 24 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) (exp_le_of 1 (by norm_num) (by norm_num) (by norm_num))
      (le_exp 1 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · obtain ⟨-, e2, -⟩ := padded_even (by norm_num) hX hΞ (by norm_num) hf hy (by linarith) (by linarith) hQ
    rw [← one_eq_value hΞ, e2, le_div_iff₀ (by norm_num), le_div_iff₀ (by linarith)] at hv
    exact absurd hv (not_le.2 (by linarith))

end LowerBounds.Reject.Masked.Rows.Cell
