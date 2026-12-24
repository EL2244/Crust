import Small.SrcKit
import Small.VecDef
/-! Data.Ok from facts that the kernel evaluates. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

/-- The keys of half, mag, addif, bzero, bcopy, vzero, vcopy and mask. -/
def laned : List Nat := [1751215206, 7168359, 418296129894, 422960263791, 422575042681, 508859609711, 508474388601, 1835103083]
variable (D : Data) (S : Source)
def Data.vec : Proc → Option (Fn × (Dyn → Processor.K Unit)) := ((D.cfg fun _ => none).lanes laned).vec
def Data.restOk (keys : List Nat) : Bool :=
  (S.E ++ S.L).all (fun x => keys.contains x.1 && !isOut x.1 && (D.hook x.1).isNone &&
    x.2.body.hashes.all fun h => D.hooks.any (·.2.2 == h)) && [1, 2, 3].all D.stubOk && D.hooksOk S
end Small
