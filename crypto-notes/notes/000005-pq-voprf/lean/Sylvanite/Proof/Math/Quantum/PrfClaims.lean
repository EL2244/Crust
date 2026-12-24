import Sylvanite.Spec.Math.Quantum.PrfClaims
import Sylvanite.Proof.Math.Quantum.PrfNum
import Sylvanite.Proof.Math.Final.Slim
import Sylvanite.Proof.Math.Quantum.PrfIdeal
import Sylvanite.Proof.Math.Quantum.PrfOuterClosed
import Sylvanite.Proof.Math.Quantum.PrfSpends
import Sylvanite.Proof.Math.Final.SecureLeak
import Sylvanite.Proof.Math.Quantum.QServers
import Sylvanite.Spec.Final.QClaimsPrf
/-!
Lemmas for pseudorandomness and password guessing in the QROM: the simulator of `QSim.mapLeak`, and `PrfKit.inner` is
steady.
-/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Bridge Suite Suite.QPrf QPrf
open Quantum hiding hon

theorem QSim.mapLeak_simulator {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} [DecidableEq Q]
    [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq Q'] [∀ q, Fintype (R' q)]
    [∀ q, Nonempty (R' q)] {M : Reg Q} {Leak Leak' : Type} (f : Leak → Leak') (X : QSim R R' M Leak) :
    (X.mapLeak f).simulator = X.simulator.mapLeak f := by
  unfold QSim.simulator Simulator.mapLeak
  congr 1
  funext q s
  rcases q with (((I | q) | q) | q) <;> try rfl
  refine (congrArg (_ <$> ·) (X.exec_map ..)).trans ?_
  refine (Functor.map_map ..).trans (Eq.symm ?_)
  exact Functor.map_map ..

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N}

namespace Setting.PrfKit
variable (κ : T.PrfKit) {M : Reg Bytes} {α : Type}

theorem steady (u) : (κ.inner M u).Steady := prfSim_steady (κ.phys u)

end Setting.PrfKit
end Sylvanite.Final
