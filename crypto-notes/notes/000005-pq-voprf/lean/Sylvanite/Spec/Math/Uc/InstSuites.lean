import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Uc.Inst
import Sylvanite.Spec.Math.Final.LawsLast
import Sylvanite.Spec.Math.Final.LawsCost
import Sylvanite.Spec.Lemmas.Math.Final.LazyCosts
import Sylvanite.Spec.Math.Final.LazyNear
/-! The setting of the simulation theorem, for the suites on the lazy scheme. -/
namespace Sylvanite.Final.Uc
open Bridge Consts Nizk Seeding
variable {P : Params} {C : Consts P}

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}

/-- A suite whose codec and bridge are the standard ones, with the sizes that lazy reads need. -/
structure Std (T : Final.Setting C (proofs C.hashes c k)) : Prop where
  fits : ProofFits c k
  E : T.E = proofBytes T.fits fits
  wcl : T.wcl = (C.clCodec c).words
  small : C.Small c k
  lazyFits : LazyFits c k
  sizes : LazySizes C c k
  lens : T.Lens

variable {T : Final.Setting C (proofs C.hashes c k)}

variable (T) in
/-- The proof's functions for the lazy scheme. -/
noncomputable abbrev lazyAux :=
  aux (X := T.X₀) T.W id T.L₀ (finder T.W T.β) (echo T.W T.Good) (lazyRead T.β)

end Sylvanite.Final.Uc

namespace Sylvanite.Suites
open Final Uc

protected theorem _root_.Sylvanite.SuiteId.std (s : SuiteId) : Std s.setting :=
  ⟨s.proofFits, rfl, rfl, s.small, s.lazyFits, s.lazySizes, s.lens⟩
end Sylvanite.Suites
