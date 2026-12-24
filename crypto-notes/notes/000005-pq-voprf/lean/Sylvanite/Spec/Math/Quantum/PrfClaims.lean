import Sylvanite.Spec.Math.Quantum.PrfNum
import Sylvanite.Spec.Math.Quantum.PrfTop
import Sylvanite.Spec.Math.Quantum.PrfOuter
import Sylvanite.Spec.Final.QClaimsPrf
import Sylvanite.Spec.Math.Quantum.QServers
/-!
The kit from which the simulator and reductions for pseudorandomness in the QROM are built, with its points and inner
simulator for each number of keys.
-/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Bridge Suite Suite.QPrf QPrf
open Quantum
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N}

/-- What the simulator and the reductions are built from: an extractor for each number of keys, a
rule for choosing among preimages under H1, a string for the stand-in key's proof, and the
simulator and samplers of the key proof. -/
structure Setting.PrfKit (T : Setting C N) where
  X : ∀ u, QExtractor C N u
  phys : ∀ u, (X u).Physical
  pick : ∀ u, Nizk.Pick (Tri (C.suite N) u)
  π : (C.suite N).pk.Proof
  Xk : (C.suite N).pk.Sim
  Y : PMF Xk.Z
  rs : P.MatA → PMF (C.suite N).H.RA

namespace Setting.PrfKit
variable (κ : T.PrfKit) {M : Reg Bytes} {α : Type}

noncomputable def points (u : ℕ) : Points (R1 (C.suite N) u) (Grp (C.suite N) u) P.F :=
  Suite.QPrf.points _ u (κ.pick u).pick (κ.pick u).mem fun s _ h =>
    Set.eq_empty_of_forall_notMem fun x hx => (κ.pick u).some s x hx h

variable (M) in
noncomputable abbrev inner (u : ℕ) :=
  prfSim T (κ.X u) (Par.real T (standIn κ.π) (κ.points u)) (T.regI M) (κ.phys u)

end Setting.PrfKit
end Sylvanite.Final
