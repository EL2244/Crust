import Graupel.Statement.OneMore.Game
import Graupel.Witness.LastMessage.Spec
/-! # Graupel: controls for one-more unforgeability

The statements show that the game can be won, and that the count of answered attempts decides in both directions. -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- The forger's signature, n times in one list. -/
def repeated (n : ℕ) (pk : PK) (msg : Bytes) : Player F T N Many :=
  (fun f => (f.origin, f.msg, List.replicate n f.sig)) <$> breaker F T N pk msg
/-- With no message to any party, one signature wins. No signature does not win, and one signature listed twice does not. -/
def WonMore : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) msg, #C < T →
  forgeMore F T N C (fun y => repeated F T N 1 y.1.pk msg) = 1 ∧ forgeMore F T N C (fun y => repeated F T N 0 y.1.pk msg) = 0 ∧
  forgeMore F T N C (fun y => repeated F T N 2 y.1.pk msg) = 0
/-- One signature wins if one signer was not sent the last round. If all were, it wins only when no attempt had a good
challenge. Both hold whatever values the coordinator reports. -/
def CountsAttempts : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) → ∀ lie,
  (∀ j ∈ t.signers, forgeMore F T N C (fun y => do
    let _ ← stopped F T N lie y.1.pk t I msg (t.signers.erase j); repeated F T N 1 y.1.pk msg) = 1) ∧
  (model F T N).adv (.random Oracle.dist) C
    (fun r g => (· ∧ ∃ a, (r.1 a).isSome) <$> (model F T N).oneMore (answered F T N) r.2 g)
    (fun y => do let c ← stopped F T N lie y.1.pk t I msg t.signers; (c, ·) <$> repeated F T N 1 y.1.pk msg) = 0
/-- Fifty-seven short vectors with short images. -/
def Kernel (A : Mat) (l : Fin 57 → Vec 5 Fq) : Prop :=
  Injective l ∧ ∀ i, size (centred (l i)) ≤ 262144 ∧ size (centred (A.app (l i))) ≤ 16000
/-- The forger finds such vectors by search, and adds each to its response. -/
def spread (pk : PK) (msg : Bytes) : Player F T N Many :=
  (fun f => (f.origin, f.msg, List.ofFn fun i => { f.sig with z := f.sig.z + epsilon (Kernel pk.A) i })) <$> breaker F T N pk msg
/-- After a whole signing run, which has at most 56 attempts, 57 signatures win. -/
def Beyond : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) → ∀ lie,
  forgeMore F T N C (fun y => do let _ ← stopped F T N lie y.1.pk t I msg t.signers; spread F T N y.1.pk msg) = 1
end Graupel.Control
