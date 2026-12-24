import Small.SrcKit
import Small.VecDef
/-! A check on hash functions, stubs and hooks that the kernel evaluates. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang Ir

variable (D : Data) (S : Source)
def Data.restOk (keys : List Nat) : Bool :=
  (S.E ++ S.L).all (fun x => keys.contains x.1 && !isOut x.1 && (D.hook x.1).isNone &&
    x.2.body.hashes.all fun h => D.hooks.any (·.2.2 == h)) && [1, 2].all D.stubOk && D.hooksOk S
end Small
