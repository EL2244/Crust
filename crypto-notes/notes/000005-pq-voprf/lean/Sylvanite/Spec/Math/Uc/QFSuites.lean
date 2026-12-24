import Sylvanite.Spec.Math.Uc.QFWhole
import Sylvanite.Spec.Lemmas.Math.Uc.QFLeftDefs
import Sylvanite.Spec.Lemmas.Math.Quantum.ChainFix
import Sylvanite.Spec.Math.Quantum.AlgCost
import Sylvanite.Spec.Math.Quantum.PrfVal
import Sylvanite.Spec.Uc.QFPhys
/-! The transformer `renamer` of world 2, for the foreign hop of each suite. -/
open ENNReal
namespace Sylvanite.Final.Uc.QF
open Quantum Nizk Foreign
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {QR : Type} {RR : QR → Type} [∀ q, Fintype (RR q)]
  [∀ q, Nonempty (RR q)] (W : (C.suite (Nz C c k)).Codec) (Good : P.PkWit → Prop) (pc : Picks C c k)

/-- The transformer of world 2. -/
noncomputable def renamer (M : Reg (Z C c k QR)) :=
  (foreign (RR := RR) W Good pc).phys Digest (reg₃ RR M) (dom C c k QR) 3

end Sylvanite.Final.Uc.QF
