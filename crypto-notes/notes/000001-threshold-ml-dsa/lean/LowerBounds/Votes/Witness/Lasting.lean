import LowerBounds.Votes.Proof.Lasting
/-! # Witness: two one-bit keys, and their sum in public

The seed is the first key and the public data is the sum of both keys, so either key opens the seed. The premises
hold with `n = 2` and `t = 1`, and the bound is met: the seed and the public data each have one bit of entropy. -/
namespace LowerBounds.Votes.Lasting
open Finset LowerBounds.Entropy

/-- The two keys. -/
def twoKeys : Fin 2 → Bool × Bool → Bool := ![Prod.fst, Prod.snd]

theorem log_quarter : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

theorem witness :
    Hc (fun _ => 1 / 4) (keysOf twoKeys univ) (fun _ => ()) = ∑ i, Hc (fun _ => 1 / 4) (twoKeys i) (fun _ => ()) ∧
    (∀ S : Finset (Fin 2), S.card = 1 → Det Prod.fst fun ω : Bool × Bool => (((), xor ω.1 ω.2), keysOf twoKeys S ω)) ∧
    Hc (fun _ : Bool × Bool => 1 / 4) Prod.fst (fun ω => ((), xor ω.1 ω.2)) = Real.log 2 ∧
    H (fun _ : Bool × Bool => 1 / 4) (fun ω => xor ω.1 ω.2) = Real.log 2 := by
  refine ⟨?_, fun S hS => ?_, ?_, ?_⟩
  · simp [Hc, H, pa, mass, Fintype.sum_prod_type, keysOf, twoKeys, funext_iff, Fin.forall_fin_two,
      -sum_const, -sum_boole, sum_filter]
    norm_num [Real.log_div, Real.log_inv, log_quarter]
    try ring
  · obtain ⟨j, rfl⟩ := card_eq_one.1 hS
    rintro ⟨a, b⟩ ⟨c, d⟩ e
    have e1 := congrFun (Prod.ext_iff.1 e).2 j
    have e2 := (Prod.ext_iff.1 (Prod.ext_iff.1 e).1).2
    fin_cases j <;> simp [keysOf, twoKeys] at e1 e2 ⊢ <;> revert e1 e2 <;> cases a <;> cases b <;> cases c <;> cases d <;> simp
  · simp [Hc, H, pa, mass, Fintype.sum_prod_type]
    simp only [card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [Real.log_div, Real.log_inv, log_quarter]
    try ring
  · simp [H, pa, mass, Fintype.sum_prod_type]
    simp only [card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [Real.log_div, Real.log_inv, log_quarter]
    try ring

end LowerBounds.Votes.Lasting
