import Small.TopMain
import Small.TopReal
/-! A binary that passes the checks carries out its program. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
attribute [local irreducible] fuel

variable {D : Data} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))} {S : Source} {ε : Type} {code : ε → Proc}
/-- Parts L and W, the checks, and the entries. -/
structure Built (D : Data) (vec) (S : Source) (code : ε → Proc) : Prop where
  lowers : Lowers (D.cfg vec)
  walks : Walks
  source : S.Ok
  data : D.Ok vec S
  entry : ∀ e, (key (code e).head.name, code e) ∈ S.E

theorem upTo_always (rest t : Events) (k : Nat) : upTo (fun _ => true) rest k t = t := by
  induction t generalizing k with
  | nil => rfl
  | cons x t ih => cases x <;> simp [upTo, ih]
end Small
