import Graupel.Keygen.Joins.Witness.Spec
import Graupel.Keygen.Links.Witness.JoinedSpec
/-! # The game of all rounds reaches a store, before any later game

This is the claim ReachedOwn of Graupel.Keygen.Links.Witness.JoinedSpec, with its limits. All parties are honest, no test on loading is
run, and the coordinator relays rounds 0 to 32 with true sums. It then runs a program that wins the later game once parties have stored.
The chance is shown to be positive and no more, along one path, on which the oracles give simple values. The PRF of coins is a constant
there, and a guess would win as well. So the claims show that the
later game takes the stores of all parties and can be won, and not that the stored key is true or signs. Links.Control.Meets shows that the premises on
tools, slots and the KEM can be met. -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.Control
open Classical Finset Function Common Common.Channels Whole _root_.Graupel.Keygen.Joins Keygen.Joins.Control
open MoulinUnaided MoulinUnaided.EngineWire
open Links.Control (task named Laid)
variable {T N R : ℕ} (J : Joint (Program.setup T N ∅ R)) {α : Type} (F : After J.late.Hist α) (Q : ℕ) (p : Table → Closer F)

/-- A value in place of a reply that does not come. -/
def idle : (x : Call J.late F) → x.Ans
  | .inl x => (fixed (fun z => z.dist.support_nonempty.some) (F.answer x F.init)).support_nonempty.some.1
  | .inr (.inl z) => (Public.dist (.inl z)).support_nonempty.some | .inr (.inr (.inl _)) => 0 | .inr (.inr (.inr _)) => none
/-- The relay of Spec on the rows that the parties hold, and then p. -/
def lastRounds : Played.Player (face J (fun _ => True) F Q) J.engine α := (winning F p ()).via fun
  | .inl (.inl x) => .ask (.inl (.base (.inl (.later x)))) fun r => .ret (r.getD (idle J F (.inl x)))
  | .inl x => .ask (.inl (.base (.inl (.within (named J) x)))) fun r => .ret (r.join.getD (idle J F x))
  | .inr _ => pure ()
open Played in
/-- Rounds 0 to 22 with a pass of each party on the relayed tags, and then the last rounds. -/
def eachPasses : Asker (face J (fun _ => True) F Q) J.engine α := fun _ => do
  let _ ← turn (crowd task) false fun _ j => move (.start j task)
  let m ← turn (crowd task) none fun c _ => move (.begin c (named J).2)
  let z ← (List.range 21).foldlM (round J.wider task 0 _ (Program.layout task)) ⟨[], m, fun _ => .inl none⟩
  let _ ← turn (crowd task) none fun c i => move (.pass c () (Witness.tagsFor task z.y i))
  lastRounds J F Q p
/-- Party i encapsulates to j in the slot a i j, each party gets the capsule that its peer sent, and then all rounds run. -/
def handing {K₀ : Type} {κ : Capsule K₀} {σ : Slots} (a : Fin N → Fin N → Fin σ.n) :
    Joins.Player J (fun _ => True) F Q (Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key) := fun y => do
  let _ ← each N fun i => each N fun j => if i = j then pure () else .ask (.inr (.inl (.send (a j i)))) fun c =>
    .ask (.inr (.inr (((named J, min i j, max i j), decide (j < i)), a i j, σ.host (a j i), c))) .ret
  (eachPasses J F Q p y).via fun x => .ask (.inl x) .ret

/-- The relay and then a program with sure win with a positive chance, under keys from a KEM with σ.n failures below 1, for any hash, PRF
of pairs and encodings, and for some PRF of coins, which is a constant in the proof. The adversary meets the caps of the claims. -/
def Reaching (sure : ∀ (_ : ℕ) (D α : Type) (F : After D α), (Table → Closer F) → Prop) : Prop :=
  ∀ T N R (J : Joint (Program.setup T N ∅ R)) Q n, Program.Sized T N ∅ → 0 < Q → N ≤ n → 23 * N ≤ R →
  ∃ own, let J := { J with own }; ∃ Φ : Rooted J.late, ∀ (α : Type) (F : After J.late.Hist α) p k m, sure N _ _ F p → Few p k m →
  ∀ (K₀ : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N) G
    (a : Fin N → Fin N → Fin σ.n), Laid party a → Injective party → σ.n * κ.failure < 1 → let A := handing (κ := κ) J F Q p a
    0 < Own.forgery ⟨0, 0⟩ n party G A Φ ∧ Bounded A (6 + k) 0 (1281 + N + m) (23 * N) 0
/-- **A store is reached and the later game is won.** -/
def Reached : Prop := Reaching fun _ _ _ F p => Sure F p
/-- **All parties store.** The second part is a game that is won if each party has stored. -/
def ReachedAll : Prop := (Reaching fun N _ _ F p => SureAll F N p) ∧
  ∀ N (D : Type), SureAll (ledger (D := D) fun l => ∀ i : Party, i.val < N → ∃ y ∈ l, y.secrets.id = i) N fun _ => pure ()
end Graupel.Keygen.Links.Joins.Control
