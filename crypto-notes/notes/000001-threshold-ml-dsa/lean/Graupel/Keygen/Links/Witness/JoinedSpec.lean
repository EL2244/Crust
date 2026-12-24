import Graupel.Keygen.Links.Statement.Own
import Graupel.Keygen.Links.Witness.Spec
import MoulinUnaided.Witness.EnginePlayed
/-! # The game of all rounds reaches a store

All parties are honest, no test on loading is run, and the coordinator relays. It hands each capsule on as it was sent, relays rounds 0
to 32 with true sums, and then forges with unbounded time. A win needs a store. The chance is shown to be positive and no more, along
one path, on which the oracles give simple values and a guess would win as well. So the claims show a store, and not that the stored
key is true or signs. -/
noncomputable section
namespace Graupel.Keygen.Links.Control
open Classical Finset Function Common Common.Threshold Common.Channels Whole
open MoulinUnaided MoulinUnaided.EngineWire
variable {T N R : ℕ} (J : Joint (Program.setup T N ∅ R)) {E : Evaluator} (F : Primitives E) (Q n : ℕ)

/-- The task that deals nothing, and the name of its session on the first N runs. -/
def task : Moulin.Engine.Task (Program.setup T N ∅ R) := ⟨.batch univ 0 0 4⟩
def named : J.late.Name := (task, Played.nonces task 0)
/-- The relay of Spec on the rows that the parties hold, and the forgery. -/
def lastRounds (msg : Bytes) : Played.Player (J.face (fun _ => True) F Q) J.engine (Forgery types) :=
  (forging J.late T N F msg ()).via fun
    | .inl x => .ask (.inl (.base (.inl (.within (named J) x)))) fun r => .ret (r.join.getD (idle x))
    | .inr _ => pure ()
where idle : (x : Call J.late T N F) → x.Ans
  | .inl x => Tamper.refusal F T N x | .inr (.inl z) => z.dist.support_nonempty.some | .inr (.inr (.inl _)) => 0 | .inr (.inr (.inr _)) => none
/-- Rounds 0 to 22 with the pass of the least party, and then the last rounds. -/
def allRounds (msg : Bytes) : Asker (J.face (fun _ => True) F Q) J.engine (Forgery types) := fun y => do
  let _ ← Played.session J.wider task 0 y.2 (Program.rules T N ∅ R n) 21 fun _ => ()
  lastRounds J F Q msg
open Played in
/-- Rounds 0 to 22 with a pass of each party on the relayed tags, and then the last rounds. -/
def eachPasses (msg : Bytes) : Asker (J.face (fun _ => True) F Q) J.engine (Forgery types) := fun _ => do
  let _ ← turn (crowd task) false fun _ j => move (.start j task)
  let m ← turn (crowd task) none fun c _ => move (.begin c (named J).2)
  let z ← (List.range 21).foldlM (round J.wider task 0 _ (Program.layout task)) ⟨[], m, fun _ => .inl none⟩
  let _ ← turn (crowd task) none fun c i => move (.pass c () (Witness.tagsFor task z.y i))
  lastRounds J F Q msg
variable {K₀ : Type} {κ : Capsule K₀} {σ : Slots}
/-- Party i encapsulates to j in the slot a i j, and each party gets the capsule that its peer sent. -/
def handing (a : Fin N → Fin N → Fin σ.n) (A : Asker (J.face (fun _ => True) F Q) J.engine (Forgery types)) :
    Links.Player J (fun _ => True) F Q (Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key) := fun y => do
  let _ ← each N fun i => each N fun j => if i = j then pure () else .ask (.inr (.inl (.send (a j i)))) fun c =>
    .ask (.inr (.inr (((named J, min i j, max i j), decide (j < i)), a i j, σ.host (a j i), c))) .ret
  (A y).via fun x => .ask (.inl x) .ret
/-- The slot a i j goes to party j, and no two parties use one slot. -/
def Laid (party : Fin σ.U → Fin N) (a : Fin N → Fin N → Fin σ.n) : Prop :=
  ∀ i j, i ≠ j → party (σ.host (a i j)) = j ∧ ∀ i' j', i' ≠ j' → a i j = a i' j' → i = i'

/-- **A store is reached and the game is won**, under uniform keys and under keys from a KEM with σ.n failures below 1, for any hash, PRF
of pairs and encodings, and for some PRF of coins, which is a constant in the proof. Both forgers meet the caps of the claims. -/
def Reached : Prop := ∀ T N R (J : Joint (Program.setup T N ∅ R)) (E : Evaluator) (F : Primitives E) Q n msg, Program.Sized T N ∅ → 0 < Q → N ≤ n →
  22 * N + 1 ≤ R → ∃ own, let J := { J with own }
  (let A : Links.Player J (fun _ => True) F Q Empty.elim := fun y => (allRounds J F Q n msg y).via (fun x => .ask (.inl x) .ret);
    0 < OnKeys.forgery ⟨0, 0⟩ n A ∧ Bounded A 10 0 1281 (22 * N + 1) (N * (21 * N + 25))) ∧
  ∀ (K₀ : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N) G
    (a : Fin N → Fin N → Fin σ.n), Laid party a → Injective party → σ.n * κ.failure < 1 →
    let A := handing (κ := κ) J F Q a (allRounds J F Q n msg)
    0 < OnKem.forgery ⟨0, 0⟩ n party G A ∧ Bounded A 10 0 1281 (22 * N + 1) (N * (21 * N + 25))
/-- **The same with no hand-over**, where each party passes its own last echo and the coins come from the keys hk. -/
def ReachedOwn : Prop := ∀ T N R (J : Joint (Program.setup T N ∅ R)) (E : Evaluator) (F : Primitives E) Q n msg, Program.Sized T N ∅ → 0 < Q →
  N ≤ n → 23 * N ≤ R → ∃ own, let J := { J with own }; ∃ Φ : Rooted J.late,
  ∀ (K₀ : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N) G
    (a : Fin N → Fin N → Fin σ.n), Laid party a → Injective party → σ.n * κ.failure < 1 →
    let A := handing (κ := κ) J F Q a (eachPasses J F Q msg)
    0 < Own.forgery ⟨0, 0⟩ n party G A Φ ∧ Bounded A 10 0 (1280 + N) (23 * N) 0
/-- **The same for any tools, with coins from a random function** and a KEM that can decapsulate all capsules rightly. -/
def ReachedOnRandom : Prop := ∀ T N R (J : Joint (Program.setup T N ∅ R)) (E : Evaluator) (F : Primitives E) Q n msg, Program.Sized T N ∅ →
  0 < Q → N ≤ n → ∀ (K₀ : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N) G
    (a : Fin N → Fin N → Fin σ.n), Laid party a →
    (∃ w ∈ (drawAll (κ := κ) (σ := σ)).support, ∀ a, κ.decaps (w.1 (σ.host a)).2 (w.2 a).1 = (w.2 a).2) →
    0 < (Env.random Outer.dist).Pr (Own.real ⟨0, 0⟩ n party G (handing (κ := κ) J F Q a (eachPasses J F Q msg)))
/-- **These premises can be met**, with two parties. The KEM that meets them is a toy with no security. -/
def Meets : Prop := ∃ (_ : Joint (Program.setup 2 2 ∅ 46)) (κ : Capsule Key) (σ : Slots) (party : Fin σ.U → Fin 2) (a : Fin 2 → Fin 2 → Fin σ.n),
  Laid party a ∧ Injective party ∧ σ.n * κ.failure < 1 ∧ Crossed.Spread κ (1 / 2 ^ 240)
end Graupel.Keygen.Links.Control
