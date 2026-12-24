import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
/-! # Nilas: the host's count, under returns, clones and repeated seeds

A host that cannot rule out a return to an older state keeps a count for each run in a store that no return reaches
(section 7 of `specs/nilas.md`, Tables C and D of `proofs/resets-short-keys.md`). This file models host and store, and states
what `proofs/short-keys-count.md` draws from them in its Lemma 2 and in the steps on Lemmas 1 and 6 of Nilas's proof: over all
versions of the host's memory, an offer leaves under one matrix and opens on one request, a nonce binds one request, and the
answered challenges of a share stay within its budget.

**The model.** Hashes have no collisions, so a name or a digest is the value that it hashes. The name of a run is its
*origin*, the input of the draw in Offer, and a *token* is the input of a draw in Commit. The adversary picks both seeds, so
origins and tokens repeat at will. It directs each step to any version of the host's memory, old or new, and each step adds a
version. It carries the calls, so the store serves a call at any time and on any digest, and a yes passes again in each version
that waits on its digest. The host looks a nonce up by origin and `kid`, as the crate does, so two runs on one origin in one
memory share their nonces. The charge of a challenge is a function `e` of token and request, since the request lists the
digests of all openings and the key follows from the one Open of the origin.

**Limits.** No probability enters: collisions, forged tags and the step from these facts to the bound on forgery are on paper.
The store is never set back, each of its steps is one act, and no step is faulty. Finish makes no call and is left out,
and so are approvals, reads and the caps on Commits and Reveals, so nothing here bounds the number of Reveals. -/
namespace Nilas.Returns
open Function Classical

/-- Origins, matrices, requests, key ids, seeds of Commit and roots; the key id of a request of Open, the charge of a
challenge at each root, the reserve for an open Reveal and the budget. -/
structure Setting where
  (Origin Matrix Request Kid Seed Root : Type) (kid : Request → Kid)
  (e : Origin × Kid × Seed × ℕ → Request → Root → ℕ) (W B : ℕ)
/-- The four rules that the controls of `Nilas.Witness.Returns` drop: Offer refuses a name that the memory holds, a name goes only with all nonces filed
under it, and Open and Reveal wait for a raise. -/
structure Rules where (refusesHeld erasesAll raisesAtOpen raisesAtReveal : Prop)
def Rules.all : Rules := ⟨True, True, True, True⟩
variable (Y : Setting)
/-- The input of a draw in Commit: the origin (by its hedge), the key id, the seed and the number `made`. -/
abbrev Token := Y.Origin × Y.Kid × Y.Seed × ℕ
/-- What the digest of a raise holds beside name and count. The reply follows from it. -/
inductive Act | «open» (q : Y.Request) | reveal (t : Token Y) (q : Y.Request)
structure Run where
  (o : Y.Origin) (count : ℕ) (opened : Option Y.Request) (made revealed answered : ℕ) (ledger : Y.Root → ℕ)
/-- A version of the host's memory: its runs, and its nonces, unbound or bound to a request. -/
structure Memory where (runs : ℕ → Option (Run Y)) (nonces : Token Y → Option (Option Y.Request))
/-- The versions; the store's counts and marks; each yes that it gave; and the replies that left, by step. -/
structure World where
  (versions : Set (Memory Y)) (count : Y.Origin → Option ℕ) (marked : Set Y.Origin)
  (made : Set (Y.Origin × Y.Matrix)) (raised : Set (Y.Origin × ℕ × Act Y))
  (offered : Set (Y.Origin × Y.Matrix)) (opened : Set (Y.Origin × Y.Request))
  (bound answered : Set (Token Y × Y.Request))
def start : World Y := ⟨{⟨fun _ => none, fun _ => none⟩}, fun _ => none, ∅, ∅, ∅, ∅, ∅, ∅, ∅⟩
variable {Y}
def Memory.Holds (m : Memory Y) (o : Y.Origin) : Prop := ∃ ℓ r, m.runs ℓ = some r ∧ r.o = o
noncomputable def Memory.run (m : Memory Y) (ℓ : ℕ) (r : Option (Run Y)) : Memory Y := { m with runs := update m.runs ℓ r }
noncomputable def Memory.nonce (m : Memory Y) (t : Token Y) (v : Option (Option Y.Request)) : Memory Y :=
  { m with nonces := update m.nonces t v }
def World.add (w : World Y) (m : Memory Y) : World Y := { w with versions := insert m w.versions }
/-- The test by which a run takes a nonce: its origin, and the key id of its Open. -/
def Run.Owns (r : Run Y) (t : Token Y) : Prop := t.1 = r.o ∧ ∃ q, r.opened = some q ∧ t.2.1 = Y.kid q

/-- Four moves of the store and seven of the host. A close sets any value that is no lower, which covers `2^64 - 1`. `burn` is a
refused Reveal or Answer, and `erase` the end of a run, also after a refusal of the store or a timeout. -/
inductive Step (R : Rules) : World Y → World Y → Prop
  | make {w o} (a) : w.count o = none → o ∉ w.marked →
      Step R w { w with count := update w.count o (some 0), made := insert (o, a) w.made }
  | raise {w o j} (x) : w.count o = some j →
      Step R w { w with count := update w.count o (some (j + 1)), raised := insert (o, j, x) w.raised }
  | close {w o} (n) : (∀ j, w.count o = some j → j ≤ n) → (w.count o = none → o ∉ w.marked) →
      Step R w { w with count := update w.count o (some n) }
  | drop {w} (o) : Step R w { w with count := update w.count o none, marked := insert o w.marked }
  | offer {w m} (ℓ o a) : m ∈ w.versions → m.runs ℓ = none → (R.refusesHeld → ¬ m.Holds o) → (o, a) ∈ w.made →
      Step R w { w.add (m.run ℓ (some ⟨o, 0, none, 0, 0, 0, fun _ => 0⟩)) with offered := insert (o, a) w.offered }
  | «open» {w m} (ℓ r q) : m ∈ w.versions → m.runs ℓ = some r → r.opened = none →
      (R.raisesAtOpen → (r.o, r.count, Act.open q) ∈ w.raised) →
      Step R w { w.add (m.run ℓ (some { r with count := r.count + 1, opened := some q })) with
        opened := insert (r.o, q) w.opened }
  | commit {w m} (ℓ r q s) : m ∈ w.versions → m.runs ℓ = some r → r.opened = some q →
      Step R w (w.add ((m.run ℓ (some { r with made := r.made + 1 })).nonce (r.o, Y.kid q, s, r.made) (some none)))
  | reveal {w m} (ℓ r t q) : m ∈ w.versions → m.runs ℓ = some r → r.Owns t → m.nonces t = some none →
      (R.raisesAtReveal → (r.o, r.count, Act.reveal t q) ∈ w.raised) →
      Step R w { w.add ((m.run ℓ (some { r with count := r.count + 1, revealed := r.revealed + 1 })).nonce t (some (some q))) with
        bound := insert (t, q) w.bound }
  | answer {w m} (ℓ r t q) : m ∈ w.versions → m.runs ℓ = some r → r.Owns t → m.nonces t = some (some q) →
      r.answered < r.revealed → (∀ j, r.ledger j + Y.W * (r.revealed - r.answered - 1) + Y.e t q j ≤ Y.B) →
      Step R w { w.add ((m.run ℓ (some { r with answered := r.answered + 1, ledger := fun j => r.ledger j + Y.e t q j })).nonce t none) with
        answered := insert (t, q) w.answered }
  | burn {w m} (t) : m ∈ w.versions → Step R w (w.add (m.nonce t none))
  | erase {w m} (ℓ r) : m ∈ w.versions → m.runs ℓ = some r →
      Step R w (w.add ⟨update m.runs ℓ none, fun t => if R.erasesAll ∧ t.1 = r.o then none else m.nonces t⟩)
def Reached (R : Rules) (w : World Y) : Prop := Relation.ReflTransGen (Step R) (start Y) w

/-- Each offer left under one matrix and opened on one request. -/
def World.OpensOnce (w : World Y) : Prop :=
  (∀ o a a', (o, a) ∈ w.offered → (o, a') ∈ w.offered → a = a') ∧ ∀ o q q', (o, q) ∈ w.opened → (o, q') ∈ w.opened → q = q'
/-- Each nonce opened on one request, and was answered on no other. -/
def World.BindsOnce (w : World Y) : Prop :=
  (∀ t q q', (t, q) ∈ w.bound → (t, q') ∈ w.bound → q = q') ∧ w.answered ⊆ w.bound
/-- Each Reveal that passed is a raise of its origin, after raises from all lower values, and none of these holds its token. -/
def World.InTurn (w : World Y) : Prop := ∀ t q, (t, q) ∈ w.bound → ∃ k, ∃ f : ℕ → Act Y, 1 ≤ k ∧
  (∀ i ≤ k, (t.1, i, f i) ∈ w.raised) ∧ f k = .reveal t q ∧ ∀ i q', 1 ≤ i → i < k → f i ≠ .reveal t q'
/-- The challenges that any versions answered on one origin fit the budget together, at each root. -/
def World.InBudget (w : World Y) : Prop :=
  ∀ o (s : Finset (Token Y × Y.Request)), (∀ p ∈ s, p ∈ w.answered ∧ p.1.1 = o) → ∀ j, ∑ p ∈ s, Y.e p.1 p.2 j ≤ Y.B
def Act.charge : Act Y → Y.Root → ℕ | .open _, _ => 0 | .reveal t q, j => Y.e t q j
/-- An answered Reveal is raise number `k` of its origin, and the challenges of all Reveals up to it, answered or not, fit the
budget. So it is kept in the one list of challenges that Lemma 6 of Nilas's proof forms. -/
def World.Kept (w : World Y) : Prop := ∀ t q, (t, q) ∈ w.answered → ∃ k, ∃ f : ℕ → Act Y,
  (∀ i ≤ k, (t.1, i, f i) ∈ w.raised ∧ ∀ x, (t.1, i, x) ∈ w.raised → x = f i) ∧ f k = .reveal t q ∧
    ∀ j, ∑ i ∈ Finset.Icc 1 k, (f i).charge j ≤ Y.B

/-- **The count gives one line.** Under all rules, if no charge passes the reserve, these facts hold at all times. -/
def OneLine : Prop := ∀ (Y : Setting), (∀ t q j, Y.e t q j ≤ Y.W) → ∀ w : World Y, Reached .all w →
  w.OpensOnce ∧ w.BindsOnce ∧ w.InTurn ∧ w.InBudget ∧ w.Kept
end Nilas.Returns
