import Sylvanite.Spec.Math.Quantum.PrfTrans
import Sylvanite.Proof.Math.Quantum.PrfReal
import Sylvanite.Proof.Math.Quantum.OmuDefs
import Sylvanite.Proof.Math.Quantum.Raise
import Sylvanite.Proof.Math.Quantum.ClientDefs
import Sylvanite.Proof.Math.Final.Setting
import Sylvanite.Spec.Final.RedEarly
import Sylvanite.Spec.Final.RedSlim
/-! The keys phase as a computation with hash calls, and its law together with the table that it leaves. -/
open ENNReal
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Model Function Bridge
open Sylvanite.Comp hiding pure
variable {P : Params} (C : Consts P) (N : Proofs P C.hashes)

variable {C N}

variable (T : Setting C N)

/-- The keys phase. -/
noncomputable def keysQ (u : ℕ) : Comp (Q₂ C N) (R₂ C N) (List (Made C N)) :=
  ((typed T.W (attempts T.W) T.Good).keys u).subst (ask₂ C N)

/-- Its law, with the table that it leaves. -/
noncomputable def phase (u : ℕ) : PMF (List (Made C N) × Log (Q₂ C N) (R₂ C N)) :=
  (keysQ T u).run (ro (unif (R₂ C N))) []

end Sylvanite.Final.QPrf
