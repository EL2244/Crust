import Refine.MoulinBlock.Proof.Program.Meaning
/-! # A program in stages, for one view -/
noncomputable section
namespace Refine.MoulinBlock.Prog
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout
variable [moulin_unaided.Ext]

/-- The tests that follow round n. -/
def Pass (V : View) (n : ℕ) : Prop := (n = 10 → V.Goods) ∧ (n = 5 → V.Cubes)
/-- Inv n holds once the rounds before n have been put into the program. Each stage makes the tests of the round before
and opens the labels of its own. -/
structure Staged {T : Type} (V : View) (R : Run)
    (stage : T → program.Program → Result (core.result.Result Bool error.Abort × T × program.Program))
    (why : ℕ → error.Abort) (Keeps : T → program.Program → Prop) (Inv : ℕ → T → program.Program → Prop) : Prop where
  mono : ∀ n s p p', Inv n s p → Later R p p' → Inv n s p'
  step : ∀ n s p, 4 ≤ n → n ≤ V.k.last → St V R p (before V n) (before V n).length (2 ^ 26 * n) →
    (4 < n → p.waiting.val = []) → Inv n s p → stage s p ⦃ y => if Pass V (n - 1) then y.1 = .Ok true ∧
      St V R y.2.2 (before V (n + 1)) (before V n).length (2 ^ 26 * (n + 1)) ∧ Inv (n + 1) y.2.1 y.2.2 ∧
      y.2.2.layout = p.layout
    else y.1 = .Err (why (n - 1)) ⦄
  last : ∀ s p, St V R p (plan V) (plan V).length (2 ^ 26 * (V.k.last + 1)) → Inv (V.k.last + 1) s p →
    stage s p ⦃ y => y.1 = .Ok false ∧ y.2.2 = p ∧ Keeps y.2.1 p ⦄
end Refine.MoulinBlock.Prog
