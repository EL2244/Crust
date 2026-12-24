import Sylvanite.Spec.Final.QClaimsRedPrf
import Sylvanite.Spec.Math.Quantum.ThinServers
/-! The kit of a setting with another stand-in proof and extractor. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Model Scheme Bridge Suite Suite.QPrf QPrf Seeding Sylvanite.Cost
open Quantum
open Sylvanite.Comp hiding pure
set_option maxRecDepth 8000
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N}
namespace Setting.PrfKit
variable (κ : T.PrfKit)
/-- The kit with another stand-in proof and extractor. -/
@[reducible] def swap (π : (C.suite N).pk.Proof) (X : ∀ u, QExtractor C N u) (phys : ∀ u, (X u).Physical) :
    T.PrfKit := { κ with π := π, X := X, phys := phys }

end Setting.PrfKit
end Sylvanite.Final
