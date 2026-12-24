import Sylvanite.Proof.Math.Uc.QMixLeft
import Sylvanite.Proof.Math.Uc.QMixFlags
import Sylvanite.Proof.Math.Uc.QMixFaithful
import Sylvanite.Proof.Math.Uc.QMixEngCost
import Sylvanite.Proof.Math.Uc.QMixDrop
/-!
What the step from dummy sessions in front of the functionality for honest keys to the ideal world needs of the POPRF
simulator.
-/
open ENNReal
namespace Sylvanite.Final.Uc.QF
open Quantum Model Swap Mix Wrap Bridge Nizk
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} (T : Final.Setting C (Nz C c k)) {α : Type}
  {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C (Nz C c k) q)} {X₀ : (C.suite (Nz C c k)).cl.Sim} {code : X₀.Code}
  {M : Reg Bytes} (K : Kit (Sch T ι) Digest) {X : Final.QSim (RB Bytes Block) (R₂' C c k) M ℕ}
attribute [local instance] xrNe xrFin sumFin sumNe

/-- What the step needs of the POPRF simulator. -/
structure Fitted (X : Final.QSim (RB Bytes Block) (R₂' C c k) M ℕ) : Prop where
  passes : ∃ a cs, Nonempty (X.Passes T.β (QPrf.passed C _) (QPrf.reading C _) a cs)
  tame : ∃ I, Tame X I
  calm : Left.Calm X
  keys : RealKeys T X

end Sylvanite.Final.Uc.QF
