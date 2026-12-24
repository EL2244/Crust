import Mathlib
/-! # Heights are deadlines

Committees change by height, and each member leaves and stops at some height. Votes and proposals wait for nothing else.
A signature needs an item that a party makes after it was named and that another party must receive. Then the network can
let heights pass, deliver the resharing of the key on time and keep both premises on delivery, and yet no signature
appears.

**The model.** Time goes in ticks. All parties are honest. At each tick a party that runs takes one step, which reads its
state, the clock, the messages that have reached it and the records that the chain has taken. It returns a new state and
*items*: messages to parties, and records for the chain. Coins lie in the first states, and the committees are fixed
beforehand. The design marks some items as *prompt*, and these arrive at the next tick in every run that we consider.
They stand for votes, proposals with all that a leader puts into its own proposal, and the resharing of the key. For the
other items the network picks a tick of arrival, if any, from the tick of sending, the author and the addressee. This
includes records, since a record reaches a leader by a message that the network can hold. The network reads whether an
item is prompt, and it lets prompt items pass held ones on the same link, even those of the same tick. On a design whose
signature needs prompt items alone the claim says nothing.

**The attack** is written out as `hold`. It depends on the committees and the heights alone, later ones included. It has
two forms. The wide form drops what named parties send, prompt items apart, which is fair since they stop. The narrow form lets every
message arrive, and covers items for named parties and records of named parties.

**Five ways out**, each with a control among the witnesses: leavers who stay until they hold the signature, votes that
wait for the signer, items that each leader carries in its own proposal, a link that items share with votes and that
keeps order or hides the kind of an item, and epochs that outlast a bound on delays. On such a link the network can
hold an item only together with the votes beside or behind it. -/
noncomputable section
namespace LowerBounds.Signer.Deadline
open Classical Function

/-- A height for each tick, which never falls and passes every bound, and the committees. Committee `e`
is named at height `named e`, one after the other, and its term ends at height `stop e`. -/
structure Terms (P : Type) where
  height : ℕ → ℕ
  rises : Monotone height
  passes : ∀ h, ∃ t, h ≤ height t
  committee : ℕ → Finset P
  named : ℕ → ℕ
  inTurn : StrictMono named
  stop : ℕ → ℕ

/-- The code of the parties `P`. A step reads messages and records, each by the tick at which it was sent and by its
author. It sends items to parties, and to `none` for the chain. The records give the chain's height, and whether a party
runs depends on its state and this height. -/
structure Design (P : Type) where
  (State Item : Type)
  height : (ℕ → P → List Item) → ℕ
  runs : P → State → ℕ → Prop
  step : P → State → ℕ → (mail chain : ℕ → P → List Item) → State × (Option P → List Item)
  prompt : Item → Bool
  signed : State → Prop

/-- For each tick of sending, author and addressee, the tick before which an item that is not prompt does not arrive. -/
abbrev Schedule (P : Type) := ℕ → P → Option P → ℕ∞

variable {P : Type} (T : Terms P) (D : Design P) (S : Schedule P)

/-- A committee of `p` has been named by tick `t`. -/
def Terms.Named (p : P) (t : ℕ) : Prop := ∃ e, p ∈ T.committee e ∧ T.named e ≤ T.height t
/-- `p` has served, and the terms of all its committees have ended at height `h`. -/
def Terms.Left (p : P) (h : ℕ) : Prop := (∃ e, p ∈ T.committee e) ∧ ∀ e, p ∈ T.committee e → T.stop e ≤ h
/-- Each party of a committee leaves at some height. -/
def Terms.AllLeave : Prop := ∀ e, ∀ p ∈ T.committee e, ∃ h, T.Left p h
/-- Leavers stop by height. -/
def Design.StopsByHeight : Prop := ∀ p s h, T.Left p h → ¬ D.runs p s h

/-- The states, and the items sent at each earlier tick, by author and addressee. -/
structure Cfg where
  state : P → D.State
  sent : ℕ → P → Option P → List D.Item

/-- The items for `d` that have arrived by tick `t`. -/
def arrived (c : Cfg D) (d : Option P) (t : ℕ) : ℕ → P → List D.Item := fun s p =>
  (c.sent s p d).filter fun m => s < t ∧ (D.prompt m ∨ S s p d ≤ t)

/-- The step of `p` at tick `t`, if it runs. -/
def act (c : Cfg D) (t : ℕ) (p : P) : D.State × (Option P → List D.Item) :=
  if D.runs p (c.state p) (D.height (arrived D S c none t)) then
    D.step p (c.state p) t (arrived D S c (some p) t) (arrived D S c none t)
  else (c.state p, fun _ => [])

/-- The run from the states `init`, before tick `t`. -/
def run (init : P → D.State) : ℕ → Cfg D
  | 0 => ⟨init, fun _ _ _ => []⟩
  | t + 1 => ⟨fun p => (act D S (run init t) t p).1, update (run init t).sent t fun p => (act D S (run init t) t p).2⟩

variable (init : P → D.State)

/-- The height of the chain at tick `t` of the run. -/
def heightAt (t : ℕ) : ℕ := D.height (arrived D S (run D S init t) none t)
/-- `p` runs at tick `t`. -/
def Runs (p : P) (t : ℕ) : Prop := D.runs p ((run D S init t).state p) (heightAt D S init t)
/-- `p` sends `m` to `d` at tick `s`. -/
def Sends (s : ℕ) (p : P) (d : Option P) (m : D.Item) : Prop := m ∈ (act D S (run D S init s) s p).2 d
/-- The item `m`, which `p` sent to `d` at tick `s`, has arrived by tick `t`. -/
def Arrived (t s : ℕ) (p : P) (d : Option P) (m : D.Item) : Prop := m ∈ arrived D S (run D S init t) d t s p
/-- Some party holds a signature before tick `t`. -/
def Signed (t : ℕ) : Prop := ∃ p, D.signed ((run D S init t).state p)

/-- Votes and proposals wait for nothing else: whatever the network does with the other items, the chain has the heights
of `T`. -/
def Unhindered : Prop := ∀ S t, heightAt D S init t = T.height t

/-- The two premises on delivery. A message arrives in the end if its sender and receiver keep running, and the chain
takes in the end what `f + 1` parties each submit again and again. -/
def Fair (f : ℕ) : Prop :=
  (∀ s p q m, Sends D S init s p (some q) m → (∀ t ≥ s, Runs D S init p t ∧ Runs D S init q t) →
    ∃ t, Arrived D S init t s p (some q) m) ∧
  ∀ m (G : Finset P), f < G.card → (∀ p ∈ G, ∀ s, ∃ t ≥ s, Sends D S init t p none m) →
    ∃ t s p, Arrived D S init t s p none m

/-- At tick `t` party `q` runs and reads an item of another party `p` that is not prompt. It was sent after a committee
of `q` was named, by its maker or by a relay, or `p` sent it after a committee of `p` was named. In the narrow form the
second case covers records alone. -/
def Reads (wide : Bool) (q : P) (t : ℕ) : Prop :=
  Runs D S init q t ∧ ∃ s p d m, Arrived D S init t s p d m ∧ (d = some q ∨ d = none) ∧ p ≠ q ∧ D.prompt m = false ∧
    (T.Named q s ∨ (wide ∨ d = none) ∧ T.Named p s)

/-- A signature needs such an item: in each fair run, some party reads one before a signature appears. -/
def Needs (wide : Bool) (f : ℕ) : Prop :=
  ∀ S, Fair D S init f → ∀ t, Signed D S init t → ∃ q, ∃ u < t, Reads T D S init wide q u

/-- The chain never takes a record of a named party, and in the wide form no message of such a party arrives. The network
holds each other item that is not prompt until all parties that were named when it was sent have left. -/
def hold (wide : Bool) : Schedule P := fun s p d =>
  if (wide ∨ d = none) ∧ T.Named p s then ⊤ else (sInf {t | ∀ q, T.Named q s → T.Left q (T.height t)} : ℕ)

/-- If committees share no party, each member leaves. Let each member leave, let leavers stop by height, and let votes and
proposals wait for nothing else. Then under `hold` the premises on delivery are kept, prompt items arrive at the next
tick, and no party reads an item that a signature could need. So no signature appears. In the narrow form every message
arrives. -/
def Claim : Prop :=
  ∀ (P : Type) (T : Terms P), (Pairwise (Disjoint on T.committee) → T.AllLeave) ∧
    ∀ (D : Design P) (init : P → D.State) (f : ℕ) (wide : Bool),
      T.AllLeave → D.StopsByHeight T → Unhindered T D init →
      let S := hold T wide
      Fair D S init f ∧ (∀ s p d m, Sends D S init s p d m → D.prompt m → Arrived D S init (s + 1) s p d m) ∧
      (∀ q t, ¬ Reads T D S init wide q t) ∧ (Needs T D init wide f → ∀ t, ¬ Signed D S init t) ∧
      (¬ wide → ∀ s p q m, Sends D S init s p (some q) m → ∃ t, Arrived D S init t s p (some q) m)

end LowerBounds.Signer.Deadline
