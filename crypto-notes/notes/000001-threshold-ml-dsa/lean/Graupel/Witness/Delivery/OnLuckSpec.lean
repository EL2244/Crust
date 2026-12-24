import Graupel.Statement.Delivery.OnLuck
/-! # Graupel: witnesses for the rates on luck -/
noncomputable section
namespace Graupel.Luck
open Finset Common Graupel.Live

/-- For an evaluator that passes every block, gives different streams different blocks and is no program, and for each
hash and honest setting, some PRF gives luck of 1 / 50,000 or more. That PRF is chosen by averaging and is not secure. No
claim bounds its term in the rates. -/
def LuckMet : Prop := ∃ E : Evaluator, E.Correct (2 ^ (-990 : ℝ)) ∧ E.Alike ∧ Passing E (fun _ => True) 1 0 ∧ ReadsRows E ∧
  (∀ T, Function.Injective (E.eval T)) ∧ ∀ hash T N C t I msg, #C < T → T ≤ #t.signers → N ≤ 128 → (∀ j ∈ t.signers, j.val < N ∧ j ∉ C) → I.Nonempty →
    (∀ a ∈ I, t.Has a) → ∃ prf, 1 / 50000 ≤ luck (E := E) ⟨hash, prf⟩ T N C t I msg
/-- The first form at two signers, for some evaluator that meets its premises and is no program: the PRF's advantage is
the one term that no number bounds. -/
def PrfAloneOnLuck : Prop := ∃ E : Evaluator, E.Correct (2 ^ (-990 : ℝ)) ∧ E.Alike ∧ ReadsRows E ∧ ∀ (F : Primitives E) msg,
  0.965 * (1 / 1800 - 2 ^ (-990 : ℝ) - 2 ^ (-34 : ℝ)) - advPrf (ignoring F) 2 2 ∅ ⟨{0, 1}, 0⟩ {0} msg 0 ≤
    luck (ignoring F) 2 2 ∅ ⟨{0, 1}, 0⟩ {0} msg
end Graupel.Luck
