import Sylvanite.Spec.Math.Uc.QREngFinal
/-! The simulators `simOf'` and `foreignOf'`, built with the transformer that remembers its last answer. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
open Model Bridge Nizk Quantum Wrap Suite QF Mix Privacy
open Sylvanite.Comp hiding pure
attribute [local instance] xrNe
variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {c : ClientCfg P F} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)} (ok : c.Ok) {M : Reg Bytes}
variable (T) in
/-- The simulator for `u` keys around the POPRF simulator `X`. -/
noncomputable abbrev simOf' (u : ℕ) (X : Final.QSim (RB Bytes Block) (R₂' C c k) M ℕ) : QSim (RB Bytes Block) Digest M ℕ :=
  mixed' T.W T.Good (picks T.β) clsZ (Dum T (lazyRead T.β) (twoCode ok C.hashes)) u
    (engine T.β (lazyKit T) X (Classical.arbitrary _))

variable (T M) in
/-- The simulator for environments that make no honest key (`QForeignLit`). -/
noncomputable def foreignOf' : QSim (RB Bytes Block) Digest M ℕ :=
  (simOf' T ok 0 (QPrf.emptySim T M ℕ)).global (outside C)

end Sylvanite.Final.Uc
