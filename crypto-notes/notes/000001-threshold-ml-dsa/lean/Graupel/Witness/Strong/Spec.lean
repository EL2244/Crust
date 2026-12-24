import Graupel.Statement.Strong.Game
import Graupel.Witness.OneMore.Spec
/-! # Graupel: controls for strong unforgeability at the last message

The statements show that each of the two goals can be met, that the marks decide in both directions, and that both
stronger games are won by each forgery at the last message. The controls on a signing run ask for an evaluator that passes
every block. Their lines on picked hashes also hold if no attempt has a good challenge, and no claim here shows that one
has. Nor does a claim here show that an honest run's own signature is valid and excused. -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- The forger's signature, given as both signatures. -/
def doubled (pk : PK) (msg : Bytes) : Player F T N (Forgery types × Sig) := (fun f => (f, f.sig)) <$> breaker F T N pk msg
/-- The forger's response moved by two short vectors with short images, which gives two signatures with one hash. -/
def twins (pk : PK) (msg : Bytes) : Player F T N (Forgery types × Sig) := (fun f =>
  let moved (i : Fin 57) : Sig := { f.sig with z := f.sig.z + epsilon (Kernel pk.A) i }
  ({ f with sig := moved 0 }, moved 1)) <$> breaker F T N pk msg
/-- With no message to any party, one signature wins. -/
def WonStrong : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) msg, #C < T →
  forgeStrong F T N C (fun y => doubled F T N y.1.pk msg) = 1
/-- With no message to any party, two signatures with one hash meet the second goal. -/
def WonTwice : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) msg, #C < T →
  (model F T N).adv (.random Oracle.dist) C (twice F T N) (fun y => twins F T N y.1.pk msg) = 1
/-- One signature given twice never meets the second goal. -/
def NotTwice : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) (A : Adversary F T N),
  (model F T N).adv (.random Oracle.dist) C (twice F T N) (fun y => (fun f => (f, f.sig)) <$> A y) = 0
/-- One signature wins if one signer was not sent the last round. After a whole signing run, two signatures with one hash
win, and no signature with the hash that an attempt picked meets the first goal, however it is computed. All this
holds also if the coordinator changes the values that it reports by lie. -/
def MarksDecide : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) → ∀ lie,
  (∀ j ∈ t.signers, forgeStrong F T N C (fun y => do
    let _ ← stopped F T N lie y.1.pk t I msg (t.signers.erase j); doubled F T N y.1.pk msg) = 1) ∧
  forgeStrong F T N C (fun y => do let _ ← stopped F T N lie y.1.pk t I msg t.signers; twins F T N y.1.pk msg) = 1 ∧
  ∀ B : PK → ByAttempt Pick → Prog Oracle Oracle.Ans Sig, (model F T N).adv (.random Oracle.dist) C
    (fun r g => (· ∧ ∃ a, ∃ c ∈ r.1 a, r.2.sig.ct = List.ofFn c.1) <$> unmarked F T N r.2 g)
    (fun y => do
      let c ← stopped F T N lie y.1.pk t I msg t.signers
      (fun σ => (c, (⟨⟨y.1.pk, committee T N⟩, msg, σ⟩ : Forgery types))) <$> asks F T N (B y.1.pk c)) = 0
/-- After a whole signing run, the forger's signature meets the first goal unless an attempt picked its hash. -/
def OnlyPicked : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) → ∀ lie,
  (model F T N).adv (.random Oracle.dist) C
    (fun r g => (· ∨ ∃ a, ∃ c ∈ r.1 a, r.2.sig.ct = List.ofFn c.1) <$> unmarked F T N r.2 g)
    (fun y => do let c ← stopped F T N lie y.1.pk t I msg t.signers; (c, ·) <$> breaker F T N y.1.pk msg) = 1
/-- Each forgery that counts at the last message wins the one-more game as a list of one signature, and the strong game. -/
def Stronger : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N),
  forge F T N .answered C A ≤ forgeMore F T N C (fun y => (fun f => (f.origin, f.msg, [f.sig])) <$> A y) ∧
  forge F T N .answered C A ≤ forgeStrong F T N C (fun y => (fun f => (f, f.sig)) <$> A y)
end Graupel.Control
