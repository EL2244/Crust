import Sylvanite.Spec.Lemmas.Math.Leak.Results
import Sylvanite.Spec.Math.Final.LawsLast
import Sylvanite.Spec.Lemmas.Math.Final.ClientVerif
/-! The scheme `SL` with the leakage of the code, and its simulators `XL`, `LL` and `EL`. -/
namespace Sylvanite.Final
open Function (partialInv)
open Suite Seeding Bridge Consts Hash Params _root_.Sylvanite.Comp
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

namespace Setting
variable (T : Setting C N) (L : N.Shows)

/-- The scheme with the leakage of the code, and its simulators. -/
noncomputable abbrev SL := typed T.W (Leak.parties L T.W) T.Good
noncomputable abbrev XL := Leak.clientSim L T.W T.Good
noncomputable abbrev LL := Leak.lastT L T.W T.Good
noncomputable abbrev EL := Leak.echo L T.W T.Good

end Setting
end Sylvanite.Final
