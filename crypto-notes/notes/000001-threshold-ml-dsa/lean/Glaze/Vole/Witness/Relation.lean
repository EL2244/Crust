import Glaze.Vole.Proof.Table
import Pingo.Coin.Proof.Log
/-! # The relation has a witness at its largest sizes, and the range of `n₁` is needed -/
set_option maxRecDepth 100000
namespace Glaze.Vole.Witness
open Finset Relation
open Glaze.Samples (P)

/-- Sixty signs, `2¹⁴` times the identity, `b = 56,000` and `m₀ = 62`. -/
def statement : Public := ⟨fun k => if k.val < 60 then 1 else 0, fun i t => if i = t then 2 ^ 14 else 0, fun j j' => 15000 + 10 * j + j', fun j j' => 15200 + 10 * j + j',
  56000, 62, 7804543083, -673859352071, fun j => j + 2, fun j => 1000 + 7 * (j + 2)⟩
/-- A direction of length 4,096, `κ = 7,000`, the radius 15,100 and a slack of 5. -/
def values : Place → ℤ
  | .inl (.a t i) => if t.val < 256 then ![9, -6, 1] i else 0 | .inl (.index ..) => 0 | .inl .coin => 7 | .inl (.link _) => 1000
  | .inr (.inl (.head i)) => ![8, 7, 0, 1] i | .inr (.inl (.tail ..)) => 0
  | .inr (.inr (.norm i)) => ![2, 10, 18, 5] i | .inr (.inr (.low i)) => ![5, 5, 0] i | .inr (.inr (.high i)) => ![5, 5, 0] i
  | .inr (.inr (.pad i)) => ![16, 14, 0, 2] i | .inr (.inr (.rest _)) => 0 | .inr (.inr (.room i)) => ![13, 10, 1, 4] i
  | .inr (.inr (.n₀ i)) => ![4, -8, 9, -8, -4] i | .inr (.inr (.n₁ i)) => ![9, -5, -5, 9, 5] i
  | .inr (.inr (.slack i)) => if i = 0 then 5 else 0
theorem keys (i : Fin 257) : key statement values i = if i.val < 60 then 7000 else if i.val = 256 then 14000 else 0 := by
  have κ (n : ℕ) : kappa values n = if n = 0 then 7000 else 0 := by
    simp only [kappa, values]; split_ifs <;> simp [Fin.sum_univ_four]
  refine Fin.lastCases (by simp only [key, Fin.snoc_last]; decide +kernel) (fun m => ?_) i
  simp only [key, Fin.snoc_castSucc, κ, Fin.val_castSucc]
  rw [sum_eq_single m (fun t _ ne => ?_) (by simp)]
  · have := m.2
    simp only [statement, le_refl, if_true, Nat.sub_self, Int.cast_id]; split_ifs <;> omega
  · have : t.val ≠ m.val := Fin.val_ne_of_ne ne
    have := t.2
    split_ifs with h h' h' <;> first | (have : t.val ≤ m.val := h; omega) | omega | simp
theorem product : inner statement values = 1761607680000 := by
  simp only [Relation.inner, keys]
  simp only [statement, Int.cast_id, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  decide +kernel
theorem laws (l) : law statement values l = 0 := by
  cases l with
  | range p =>
    rcases e : radix p with _ | r
    · simp [law, e]
    · exact (range_iff _ _ e).2 ((show ∀ p, ∀ r ∈ radix p, r.1 ≤ values p ∧ values p < r.1 + r.2 by decide +kernel) p r e)
  | rest => simp only [law, keys]; decide +kernel
  | cut => simp only [law, product]; decide +kernel
  | link j => revert j; decide +kernel
  | _ => decide +kernel
/-- **The premises of `NoWrap` are met**, with an inner product of 1761607680000. -/
theorem met : statement.Ranged ∧ (∀ l, MvPolynomial.eval (fun p => (values p : ZMod P)) (form statement l) = 0) ∧ inner statement values = 1761607680000 := by
  refine ⟨⟨by decide +kernel, fun a => ?_, by decide +kernel, by decide, by decide, ?_⟩, fun l => ?_, product⟩
  · simp only [statement, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, mul_pow, ← mul_sum]
    nlinarith [sum_nonneg fun t (_ : t ∈ univ) => sq_nonneg (a t)]
  · have lo := Pingo.Coin.Proof.logLo_lt; have hi := Pingo.Coin.Proof.lt_logHi
    have p : 0 < Real.log 2 := Real.log_pos one_lt_two
    have e : (statement.half : ℝ) * unit - (statement.b / scale statement) ^ 2 / 2 = (7804543083 - 56000 ^ 2 * 62 ^ 2 * (3 * 2 ^ 37) / (72 * 19 ^ 10) * Real.log 2) * unit := by
      simp only [statement, unit, scale]; push_cast; field_simp; ring
    have u : 0 < unit := by unfold unit; positivity
    rw [e, abs_mul, abs_of_pos u]
    refine mul_le_of_le_one_left u.le (abs_le.2 ?_)
    norm_num [Pingo.Coin.Proof.logLo, Pingo.Coin.Proof.logHi] at lo hi ⊢; constructor <;> linarith
  · rw [eval_form]
    exact (map_law (Int.castRingHom (ZMod P)) statement values l).symm.trans (by rw [laws, map_zero])
/-- **Control.** With a sixth digit on `n₁` the cut holds modulo `P` at the inner product zero for `n₁ = 6654245`. -/
theorem sixDigits : ∃ n₀ n₁ : ℤ, |n₀| ≤ (19 ^ 5 - 1) / 2 ∧ |n₁| ≤ (19 ^ 6 - 1) / 2 ∧ n₁ ≠ 0 ∧ ((0 - 19 ^ 5 * n₁ - n₀ : ℤ) : ZMod P) = 0 :=
  ⟨865106, 6654245, by norm_num, by norm_num, by norm_num, (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).2 (by norm_num [P])⟩

end Glaze.Vole.Witness
