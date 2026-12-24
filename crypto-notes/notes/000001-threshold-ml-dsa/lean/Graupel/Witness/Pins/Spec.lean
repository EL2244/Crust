import Graupel.Statement.Quantum
/-! # Graupel: the game on forgery, read from what the parties send

The game reads notes that a party's step adds to the log, and it bars steps past two caps. A game with more notes or
with lower caps would make the claims weaker and keep them true. The claims here bound both from the other side, and they
place each classical adversary among the quantum ones. -/
noncomputable section
namespace Graupel.Pins
open Classical Finset Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- In a run on the request r, party c sent its openers under the view y. -/
def Sent (w : Log (scheme F T N)) (y : Digest) (c : Party) (r : Request types) : Prop :=
  ∃ run x a b n, w.Started c run (.sign r) ∧ .step c run x (.openers y a b) n ∈ w.events
/-- The verifier accepts the signature under the dealt key, no command to reshare was given, and for each request on the
message and each view under which a party sent its openers, some signer outside C did not send them under this view. -/
def plain (C : Finset Party) : Goal (scheme F T N) (Forgery types) := fun f g =>
  (fun ok => ok ∧ f.origin = ⟨g.log.pub.pk, committee T N⟩ ∧ (∀ i run h new aux, ¬ g.log.Started i run (.reshare h new aux)) ∧
    ∀ y r, r.msg = f.msg → (∃ c, Sent F T N g.log y c r) → ∃ c ∈ r.signers, c ∉ C ∧ ¬ Sent F T N g.log y c r) <$>
    accepts (fun x => call (Oracle.H x)) 55 g.log.pub.pk f.msg f.sig
/-- Each such signature counts as a forgery. So a refused request, and a request that honest signers opened on different
views, leave the message unsigned. -/
def Counted : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) (A : Adversary F T N), #C < T →
  (model F T N).adv (.random Oracle.dist) C (plain F T N C) A ≤ forge F T N .opened C A
/-- The caps bar no step, in any run and on any input, while the log is shorter than 2 ^ 54 events, of which each can name
56 attempts. They bar no start of a batch while it is shorter than 2 ^ 61 events, of which none is a request. -/
def Room : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (w : Log (scheme F T N)) i run,
  (w.events.length < 2 ^ 54 → ∀ x, (model F T N).allows w i run x) ∧
  (w.events.length < 2 ^ 61 → (∀ j run r, ¬ w.Started j run (.sign r)) → ∀ t, (model F T N).allows w i run (.inl (.other (.inl t))))
/-- A classical adversary as a quantum program with no slot. -/
def classical (A : Adversary F T N) : QuantumAdversary F T N :=
  ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun y => Quantum.after (A y) .ret⟩
/-- It plays as A does and meets the counts, so the witnesses and controls of the classical game hold in the quantum one. -/
def Covers : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (A : Adversary F T N) qH M, Bounded F T N A qH M →
  (classical F T N A).shadow = A ∧ (classical F T N A).Caps Move.isOracle 1 0 0 qH
def Claims : Prop := Counted ∧ Room ∧ Covers
end Graupel.Pins
