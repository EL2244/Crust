import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Final.LawsSim
import Sylvanite.Spec.Lemmas.Math.Final.LengthsMore
/-! The abbreviation `L₀` for the last step of a setting, and the proof that the setting of every suite meets `Lens`. -/
namespace Sylvanite.Final
open Function (partialInv)
open Suite Seeding Bridge Consts Hash Params _root_.Sylvanite.Comp
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

namespace Setting
variable {T : Setting C N}
noncomputable abbrev L₀ (T : Setting C N) := lastT T.W T.Good

end Setting

end Sylvanite.Final

namespace Sylvanite.Suites
open Consts

protected theorem _root_.Sylvanite.SuiteId.lens (s : SuiteId) : s.setting.Lens where
  pk _ _ _ _ e := cut_of_lt (cut_pk s.fits s.proofFits s.small e).1
  dummy _ _ _ _ _ _ e := cut_of_lt (cut_dummy s.fits s.proofFits s.small e).1

end Sylvanite.Suites
