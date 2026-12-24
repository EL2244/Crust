import Ogive.Statement.Row
/-! # Sessions on one pool, as a machine of states (Lemma 3 (a), the first clause of (c) but for extraction, and the order in (d))

The honest signers H of one pool run Commit, Reveal, Score and Respond in any order that the adversary asks for. A session is named by its block (a, K) and by x, which stands for all else that ssid
hashes, so names do not collide. A tag is ideal: it passes only if its honest giver has bound the same session. The true value o of a group is a function of the session and the index, and all signers run one test (S8).
So equal picks, one challenge and equal values e are assumed. Built in, with no control, are that H is fixed at the start, that the pool is kept once with no restart, that a step uses up its state, that no
state is copied, the test that j lies in the block, and (S8). There are no bytes, keys, picks or chances here: part (b), extraction, the uniform halves of (d), parts (e) and (f), the tests (S2) to (S4), and (S6) but for
the cap of four and the test on the block are left out, and no claim joins this machine to the core. -/
namespace Glaze.Committees.Sessions
open Function Ogive
variable {X C : Type}

inductive Stage (X : Type) | committed | bound (x : X) | scored (x : X) | spent
inductive Event (X C : Type) | bind (i : Fin 3) (a K : ℕ) (x : X) | score (i : Fin 3) (a K : ℕ) (x : X) | answer (i : Fin 3) (a K : ℕ) (x : X) (j : ℕ) (o : Fin 3 → C)
/-- The counter next and the states of each place, and what the honest signers have sent. -/
structure World (X C : Type) where (next : Fin 3 → ℕ) (state : Fin 3 → ℕ × ℕ → Option (Stage X)) (log : List (Event X C))
def World.set (w : World X C) (i : Fin 3) (a K : ℕ) (s : Stage X) (e : List (Event X C)) : World X C :=
  { w with state := update w.state i (update (w.state i) (a, K) (some s)), log := e ++ w.log }
/-- The honest places, the size of the pool, the true values o, the test (S8), and which of the tests (S1) on next, (S5) and (S7) are kept. -/
structure Pool (X C : Type) where (H : Finset (Fin 3)) (J : ℕ) (value : ℕ → ℕ → X → ℕ → Fin 3 → C) (passes : ℕ → (Fin 3 → C) → Prop) (s1 s5 s7 : Prop)
variable (P : Pool X C)
inductive Step : World X C → World X C → Prop
  | commit {w i a K} : i ∈ P.H → (P.s1 → w.next i ≤ a) → 1 ≤ K → K ≤ 64 → a + K ≤ P.J → Step w { w.set i a K .committed [] with next := update w.next i (a + K) }
  | reveal {w i a K} (x) : w.state i (a, K) = some .committed → Step w (w.set i a K (.bound x) [.bind i a K x])
  | score {w i a K x} : w.state i (a, K) = some (.bound x) → (P.s5 → ∀ l ∈ P.H, l ≠ i → .bind l a K x ∈ w.log) → Step w (w.set i a K (.scored x) [.score i a K x])
  | respond {w i a K x} (ts : List (ℕ × (Fin 3 → C))) : w.state i (a, K) = some (.scored x) → ts.length ≤ 4 →
      (∀ t ∈ ts, a ≤ t.1 ∧ t.1 < a + K ∧ (P.s7 → ∀ g, Form.three.Holds i g → t.2 g = P.value a K x t.1 g) ∧ P.passes t.1 t.2) →
      Step w (w.set i a K .spent (ts.map fun t => .answer i a K x t.1 t.2))
  | abort {w i a K s} : w.state i (a, K) = some s → Step w (w.set i a K .spent [])
def Reach (w : World X C) : Prop := Relation.ReflTransGen (Step P) ⟨0, fun _ _ => none, []⟩ w
/-- All honest signers have bound the session, and all have answered with the tuple. -/
def Complete (w : World X C) (a K : ℕ) (x : X) : Prop := ∀ l ∈ P.H, .bind l a K x ∈ w.log
def Released (w : World X C) (a K : ℕ) (x : X) (j : ℕ) (o : Fin 3 → C) : Prop := ∀ l ∈ P.H, .answer l a K x j o ∈ w.log
def Holds (a K j : ℕ) : Prop := a ≤ j ∧ j < a + K
def Event.answers (i : Fin 3) (a K : ℕ) : Event X C → Bool | .answer i' a' K' .. => i' = i ∧ a' = a ∧ K' = K | _ => false

/-- **Single use.** Under all rules and with two honest signers or more: (a) an index lies in at most one state of a signer, which binds at most one session,
and in at most one complete session; (c) a Score passes on a complete session
alone, so all Scores that read an index are on one session; (d) a released tuple lies in a complete session, has the true values and passes, an index has at
most one released tuple, and a state answers four tuples at most. -/
def SingleUse : Prop := ∀ (X C : Type) (P : Pool X C), P.s1 → P.s5 → P.s7 → 2 ≤ P.H.card → ∀ w, Reach P w →
  (∀ i a K a' K' j, w.state i (a, K) ≠ none → w.state i (a', K') ≠ none → Holds a K j → Holds a' K' j → (a, K) = (a', K')) ∧
  (∀ i a K x x', .bind i a K x ∈ w.log → .bind i a K x' ∈ w.log → x = x') ∧
  (∀ a K x a' K' x' j, Complete P w a K x → Complete P w a' K' x' → Holds a K j → Holds a' K' j → (a, K, x) = (a', K', x')) ∧
  (∀ i a K x, .score i a K x ∈ w.log → Complete P w a K x) ∧
  (∀ a K x j o, Released P w a K x j o → Complete P w a K x ∧ Holds a K j ∧ o = P.value a K x j ∧ P.passes j o) ∧
  (∀ a K x a' K' x' j o o', Released P w a K x j o → Released P w a' K' x' j o' → (a, K, x, o) = (a', K', x', o')) ∧
  ∀ i a K, w.log.countP (Event.answers i a K) ≤ 4
/-- A pool of 16 with the honest places 0 and 1, where each true value is false and all tuples pass. -/
def toy (s1 s5 s7 : Prop) : Pool Bool Bool := ⟨{0, 1}, 16, fun _ _ _ _ _ => false, fun _ _ => True, s1, s5, s7⟩
/-- **A run, and controls.** Under all rules a tuple is released. With no test on next an index lies in two complete sessions. With no tags two signers score one index on two sessions. With no test of the own
values a false value is released. -/
def Runs : Prop := (∃ w, Reach (toy True True True) w ∧ Released (toy True True True) w 0 1 true 0 fun _ => false) ∧
  (∃ w, Reach (toy False True True) w ∧ Complete (toy False True True) w 0 1 true ∧ Complete (toy False True True) w 0 1 false) ∧
  (∃ w, Reach (toy True False True) w ∧ .score 0 0 1 true ∈ w.log ∧ .score 1 0 1 false ∈ w.log) ∧
  ∃ w, Reach (toy True True False) w ∧ Released (toy True True False) w 0 1 true 0 fun _ => true
end Glaze.Committees.Sessions
