import Sylvanite.Spec.Uc.QClaimsMixLite
import Sylvanite.Proof.Math.Uc.QRunsDefs
/-! The claims in two counts for an environment whose own hash calls are partly idle under a tariff. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model Quantum
variable {Leak α Kl : Type} {M : Reg Bytes} {free : Bytes → Prop} {Z : Suite} [Nonempty (Fin Z.P.m)]
  (t : Comp.Tariff Bytes Kl) (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (k : Numbers)
  (X : ℕ → QSim (Bridge.RB Bytes Block) Digest M Leak)

/-- `Weighed`, where `h` counts the environment's hash calls under `t`, and `h + x` all of them. -/
def Graded (E : Env (Qrom M) free Leak α) (n : Count) (x h T : ℕ) : Prop :=
  Within E Call.srvCalls Call.cliCalls n ∧ ∃ g m r, Calls E Call.wHash g ∧ Calls E Call.wCorrupt m ∧
    Reads t E r ∧ qmixLight { n with hash := r } g m ≤ h ∧ qmixLight n g m ≤ h + x ∧
    qmixWork n g m + 2 ^ 43 ≤ T

def QForeignBy (v : Bool) : Prop :=
  ∀ (lim : ℕ∞) (R : ℕ) E n x h T, Graded t E n x h T → n.key = 0 → (v → lim = R) →
    NearBy (free := free) (α := α) S X v lim E 0
      (k.qinnerLite n.start (withKeys n h) T + if v then k.qtries R else 0)
      (qextract (withKeys n h)) (k.qouterLite n (h + x) T)

end Sylvanite.Final.Uc
