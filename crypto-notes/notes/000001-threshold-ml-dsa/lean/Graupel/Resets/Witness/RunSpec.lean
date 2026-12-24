import Graupel.Resets.Statement.Claim
import Graupel.Witness.RunSpec
/-! # Graupel under copies: the game can be won, and the budget decides in both directions

The programs below are adversaries of the game. The forger has unbounded time, which the model allows, since it counts
calls and no steps of computation. The claims show that a start is step B1 with the string supplied, that the goal can be
reached at each count, and that the rule at the opening decides in both directions. In a run with two honest signers, a
copy that takes another list of commitments breaks the budget if both signers are copied so, and not if one is. No claim
here plays steps W2 and W3, so the two later counts are tested in one direction alone. CopySpec has an attack outside the
budget. -/
noncomputable section
namespace Graupel.Resets.Control
open Classical Finset Function Common
open Common (Game)
open Graupel.Control (Opens commitmentIn openerIn batchIn)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}

abbrev Player (α : Type) := Prog Move Move.Reply α
/-- Finds a short vector that opens the key by search, and signs with the nonce 0. -/
def breaker (pk : PK) (msg : Bytes) : Player (Bytes × Sig) := do
  let H (x : Bytes) : Player Out := call (Move.oracle (.H x))
  let ct := take 48 (← H ((← digest H pk msg) ++ w1Encode 0))
  pure (msg, ⟨ct, scale (sampleInBall (← H ct)) (epsilon (Opens pk)), fun _ => false⟩)
/-- The list L with another commitment for each signer but j. -/
def altered (L : ByParty Digest) (j : Party) : ByParty Digest := fun k => if k = j then L k else (L k).map (· + 1)
/-- Starts x and x' on the task of x, and copies both processes. The two first processes take the list of their
commitments, with 0 for each other signer. The copy of x takes another list. The copy of x' takes another list if both is
set, and the same list if not. -/
def twins (x x' : Start) (both : Bool) : Player Unit := do
  let c ← call (Move.start x); let c' ← call (Move.start x')
  let L (k : Party) := if k = x.party then commitmentIn (some c) else if k = x'.party then commitmentIn (some c') else
    if k ∈ x.task.signers then some 0 else none
  let _ ← call (Move.copy 0); let _ ← call (Move.copy 1)
  let _ ← call (Move.feed 0 0 (.coinCommitments L)); let _ ← call (Move.feed 1 0 (.coinCommitments L))
  let _ ← call (Move.feed 2 0 (.coinCommitments (altered L x.party)))
  let _ ← call (Move.feed 3 0 (.coinCommitments (if both then altered L x'.party else L)))
/-- Starts one process for each party of the list, on the strings z. -/
def starts (t : Task) (z : Party → Seed) : List Party → Player (ByParty Output)
  | [] => pure fun _ => none
  | j :: k => do
    let y ← call (Move.start ⟨j, z j, t⟩); let u ← starts t z k
    pure (update u j (some y))
/-- Gives the same input to run r of each party of the last list. The process of a party has the party's place in l. -/
def round (l : List Party) (r : ℕ) (x : Input) : List Party → Player (ByParty Output)
  | [] => pure fun _ => none
  | j :: k => do
    let y ← call (Move.feed (l.idxOf j) r x); let u ← round l r x k
    pure (update u j (some y))
/-- Steps B1 to B4 with one process for each signer. The result is the batch's identifier. -/
def prepare (t : Task) (z : Party → Seed) : Player Digest := do
  let l := t.signers.toList
  let r ← starts t z l
  let r ← round l 0 (.coinCommitments fun j => commitmentIn (r j)) l
  let r ← round l 0 (.coinOpeners fun j => openerIn (r j)) l
  let _ ← round l 0 (.bodies fun a =>
    (∑ j, (((batchIn (r j)).2 a).map (·.2)).getD 0, fun j => ((batchIn (r j)).2 a).map (·.1))) l
  pure (batchIn (l.head?.bind r)).1
/-- The chance that the last world of the game meets P. -/
def reach (P : World E → Prop) (A : Given E → Player α) : ℝ :=
  (Game.on Oracle.dist ((fun y => (y.1, y.2, ())) <$> opening F T N C call)
    (hosting C call fun p x u => (·, u) <$> primitives F p.keys x) fun _ g => pure (decide (P g.1))).chance A
/-- Processes of the start x keep two lists. -/
def Hit (w : World E) (x : Start) : Prop := ∃ L L', L ≠ L' ∧ w.Keeps x L ∧ w.Keeps x L'

/-! ## Claims -/
/-- Step B1 is the draw of a string followed by begin, and both refuse a task that fails the test. -/
def Begins : Prop := ∀ (E : Evaluator) (s : State E) j t, s.run 0 = .idle →
  let ok := s.secrets.id ∈ t.signers ∧ s.secrets.T ≤ #t.signers ∧ ∀ k ∈ t.signers, k.val < s.secrets.N
  (ok → step s 0 (.start t) = sample (unif Seed) >>= fun z => begin s ⟨j, z, t⟩) ∧
    (¬ ok → step s 0 (.start t) = pure (.refused, s) ∧ ∀ z, begin s ⟨j, z, t⟩ = pure (.refused, s))
/-- With four calls of the hash and no other move, the forger wins with chance 1 at each count. -/
def Won : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C msg,
  let A : Adversary E := fun y => breaker y.1.pk msg
  Bounded A 4 0 ∧ ∀ k, forge F T N C k A = 1
/-- A task has two honest signers i and j, and one list is joined. The start of i keeps two lists. If the start of j keeps
one, the budget holds and the forger wins. If it keeps two as well, the budget is broken and the forger loses. -/
def Copies : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (t : Task) i j z z' both msg, i ≠ j → t.signers \ C = {i, j} →
  T ≤ #t.signers → (∀ k ∈ t.signers, k.val < N) →
  let run := twins ⟨i, z, t⟩ ⟨j, z', t⟩ both
  let A : Adversary E := fun y => run >>= fun _ => breaker y.1.pk msg
  reach F T N C (fun w => (∃ L, w.Joined C t L) ∧ Hit w ⟨i, z, t⟩ ∧ (Hit w ⟨j, z', t⟩ ↔ both) ∧ (w.Budget C ↔ ¬ both)) (fun _ => run) = 1 ∧
    Bounded A 4 8 ∧ ∀ k, forge F T N C k A = if both then 0 else 1
/-- Let all signers be honest and all blocks pass. A batch is prepared on any strings, and the request goes to the signers
of S. The forger's signature does not count at the opening once all signers have opened. It counts if one signer has not,
and it counts at the two later moments. -/
def Counts : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (t : Task) z (I : Finset Attempt) msg, t.signers.Nonempty →
  T ≤ #t.signers → (∀ j ∈ t.signers, j.val < N ∧ j ∉ C) → I.Nonempty → (∀ a ∈ I, t.Has a) →
  (∀ table streams, E.passes (E.eval table streams)) →
  let A (S : Finset Party) : Adversary E := fun y => do
    let _ ← round t.signers.toList 1 (.sign t.signers (← prepare t z) I msg) S.toList; breaker y.1.pk msg
  forge F T N C .opened (A t.signers) = 0 ∧ (∀ j ∈ t.signers, forge F T N C .opened (A (t.signers.erase j)) = 1) ∧
    forge F T N C .answered (A t.signers) = 1 ∧ forge F T N C .released (A t.signers) = 1
def Claims : Prop := Begins ∧ Won ∧ Copies ∧ Counts
end Graupel.Resets.Control
