import Sylvanite.Spec.Math.Quantum.PrfMake
import Sylvanite.Spec.Math.Quantum.PrfExp
/-! A made key of which only the public side is known, for the experiments on the keys of the keys phase. -/
open ENNReal
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Function
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) (d : (C.suite N).ServerKey)
/-- A key of which only the public side is known. -/
noncomputable def blank (k : (C.suite N).Pub) : Made C N :=
  (0, some ((⟨k.pk, k.π, k.kid, k.A, d.coins⟩, []), T.W.pk (k.pk, k.π)))

end Sylvanite.Final.QPrf
