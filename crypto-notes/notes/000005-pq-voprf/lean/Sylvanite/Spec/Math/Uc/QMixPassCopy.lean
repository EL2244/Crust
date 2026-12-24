import Sylvanite.Spec.Math.Quantum.PrfTrans
/-! The hashes that name a key, and the typed queries that the simulator passes on. -/
namespace Sylvanite.Final
open Quantum Sylvanite.Comp Bridge
variable {Bq A Qt Q' : Type} {Rt : Qt → Type} {α : Type} {N : Reg (Q' ⊕ Triple)}
variable [DecidableEq Qt] [DecidableEq Bq] {β : Bridge Bq A Qt Rt} {a}
namespace QPrf
variable {P : Params} (C : Consts P) (N : Proofs P C.hashes) {QR : Type} (RR : QR → Type)

/-- The hashes that name a key. -/
def keyed {S : Suite} : S.HQ → Bool
  | .expA .. | .kid .. => false
  | _ => true

/-- The typed queries that the simulator passes on: all but the client proof's and keyed hashes. -/
def passed : (C.seeding N).Q → Prop
  | .inl (.inl q) => keyed q = false
  | .inl (.inr (.inl _)) => False
  | _ => True

end QPrf
end Sylvanite.Final
