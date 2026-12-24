import Gyre.Async.Proof.Forms.Shape
import Gyre.Async.Statement.Game.Values
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L]
variable {k : ℕ} {x y : Wire → V L}

theorem opens_hash {S α : Type} [AddCommGroup S] [Module Fq S] {early : α → Prop} {c : Arith.Circ S α} {Ls : List Forms.Sig}
    (h : Follows early c Ls) (hL : Sig.hash ∉ Ls) (H H' : Bytes → Common.Out) (sup : ℕ → S) :
    ∀ u ans, opens H sup c u ans = opens H' sup c u ans := by
  induction h with
  | done a => exact fun _ _ => rfl
  | stop L _ => exact fun _ _ => rfl
  | @ask x k L _ ih =>
    have hL' : Sig.hash ∉ L := fun h => hL (List.mem_cons_of_mem _ h)
    intro u ans
    cases x with
    | fresh n => exact ih _ hL' _ _
    | hash x => exact absurd List.mem_cons_self hL
    | reveal n v => cases ans <;> simp only [opens, ih _ hL']
    | multiply n a b l => cases ans <;> simp only [opens, ih _ hL']
end Gyre.Async.Base
