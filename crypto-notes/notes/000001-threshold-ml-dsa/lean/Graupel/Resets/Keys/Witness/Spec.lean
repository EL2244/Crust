import Graupel.Adaptive.Keys.Witness.Spec
import Graupel.Resets.Keys.Statement.Claim
import Graupel.Resets.Statement.Clear
import Graupel.Resets.Witness.RunSpec
/-! # Graupel under copies, after influenced keys: the game can be played and won, and the budget decides

The programs below are adversaries of the game in three stages. The claims tie the game after the dealer to the game of
Resets.Statement.Game, show what an honest process holds after the change, and show that the goal can be reached for both
sources. The forger with unbounded time and the runs are those of Resets.Witness.RunSpec. The chance that the keys pass
the test on errors is that of Adaptive.Keys.Witness.Spec, where Passes ties it to the static games, in which Often bounds it.

In the runs the choice and the change are fixed ones, which read neither the view nor the halves c0. The witnesses for the
two premises on the evaluator are those of Witness/Tamper and Witness/IdealKeygen. No run plays steps W2 and W3, so no claim
shows a message that counts as signed at a later count, and no run reads a picked key in a pad or a gate value. The count by
attempts that were answered on the same pad inputs has no match in the game with a dealt key. No claim plays an honest run
to a signature, shows an attack outside the budget, takes out the test on errors or the bound on the move of Γ, or lets the
adversary pick the key of two honest parties. MoreSpec has a size of the bounds and a control on the number of corrupt parties. -/
noncomputable section
namespace Graupel.Resets.After.Control
export Graupel.Adaptive.After.Control (passes nothing)
open Classical Finset Function Common
open Graupel.Resets.Control (breaker twins prepare round Hit)
open Graupel.Tamper.Release (Opens Clear)
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}

abbrev Player (α : Type) := Prog (Call S) (Reply S) α
/-- Makes the choice c and the change d, and runs p, a program of the game with a dealt key, on the changed table. The table
t is the one that the opening shows. -/
def around (c : S.Choice) (d : Change) (p : Table → Resets.Control.Player α) (t : Table) : Player S α := do
  let b : Option Bodies ← call (Sum.inr c); let _ ← call (Sum.inl (Sum.inr d))
  (p (d.table (fill (b.getD 0) t))).via fun x => call (Sum.inl (Sum.inl x))
/-- The chance that the first state, the output and the last state of the game meet P. -/
def reach (P : Play E → α → Play E → Prop) (A : Given E → Player S α) : ℝ := (Env.random Oracle.dist).Pr do
  let y ← opening F T N C call
  let r ← (A y.1).serve (answering S F T N C call fun p x u => (·, u) <$> primitives F p.keys x) (y.2, ())
  pure (P y.2 r.1 r.2.1)
/-- The later counts: at the last message, and at a release under any test. -/
def Late (r : Rule E) : Prop := r = answered F C ∨ ∃ test, r = passed F C test
/-- All counts of the claims. -/
def Counted (r : Rule E) : Prop := r = opened F C ∨ Late F C r

/-! ## The tie to the game with a dealt key -/
/-- Draws keys K, makes the empty choice and the change that picks K and moves nothing, and runs the adversary A of the game
with a dealt key. A gets the states of the corrupt parties with the table, its handle and the keys K. -/
def plain (A : Resets.Adversary E) : Adversary dealer E := fun y => do
  let K ← sample (unif (Party × Party → Key))
  around dealer () { nothing with keys := K } (fun t => A (t, fun i => (y.2 i).map fun s =>
    dealt F T N t s.secrets.share (fun j => K (min i j, max i j)) i)) y.1
/-- At each of the four counts of the game with a dealt key, A keeps its chance up to that of long errors of the dealer,
and it gains nothing. It makes two more moves. -/
def Covers : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Resets.Adversary E),
  let new (r : Rule E) := forge dealer F T N C r (plain F T N A)
  let Near (new old : ℝ) := new ≤ old ∧ old ≤ new + 2 ^ (-993 : ℝ)
  Near (new (opened F C)) (Resets.forge F T N C .opened A) ∧ Near (new (answered F C)) (Resets.forge F T N C .answered A) ∧
  Near (new (passed F C Clear)) ((inClear F T N C).chance A) ∧
  (1 ≤ T → Near (new (passed F C Opens)) (Resets.forge F T N C .released A)) ∧
  ∀ q M, Resets.Bounded A q M → Bounded (plain F T N A) q (M + 2)

/-! ## After a fixed choice and change -/
/-- Starts x, names d', makes the choice c, starts x, names d and then d', makes the choice c', and starts x. The result holds
the replies to the three starts and to the second choice. -/
def probe (c c' : S.Choice) (d d' : Change) (x : Start) : Player S (Output × Output × Option Bodies × Output) := do
  let start := call (R := Reply S) (Sum.inl (Sum.inl (Move.start x)))
  let name (d : Change) := call (R := Reply S) (Sum.inl (Sum.inr d))
  let a ← start; let _ ← name d'; let _ ← call (Sum.inr c); let b ← start
  let _ ← name d; let _ ← name d'; let u ← call (Sum.inr c'); let v ← start
  pure (a, b, u, v)
/-- Both starts before the change are refused, and only the choice c and the change d count. The third start makes the one
process. It holds the changed table, the handle, its dealt share plus the named vector, the picked keys with the corrupt
parties and its dealt keys with all others, and it begins the batch under this handle. -/
def Served : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N C c c' d d' (x : Start), x.party ∉ C → x.party ∈ x.task.signers →
  T ≤ #x.task.signers → (∀ k ∈ x.task.signers, k.val < N) → reach S F T N C (fun first r last =>
    let old := (first.world.dealt x.party).secrets; let h := handle F T N d last.κ.table
    r.1 = .refused ∧ r.2.1 = .refused ∧ r.2.2.1 = none ∧
    (∃ z ∈ (S.draw c first.κ).support, last.κ = d.moved (withParts first.κ z)) ∧ last.world.table = last.κ.table ∧
    ∃ p, last.world.procs = [p] ∧ p.start = x ∧ let new := p.state.secrets
      new.table = last.κ.table ∧ new.handle = h ∧ new.share = old.share + d.shares x.party ∧
      (∀ k ∈ C, new.keys k = d.keys (min x.party k, max x.party k)) ∧ (∀ k ∉ C, new.keys k = old.keys k) ∧
      ∃ o u, r.2.2.2 = .coinCommitment u ∧ p.state.run 0 = .coinCommitted x.task x.string (F.hash (.task h x.task)) o u)
    (fun _ => probe S c c' d d' x) = 1
/-- With four calls of the hash, the forger wins at each count exactly if the keys pass the test. -/
def Won : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N C c d msg,
  let A : Adversary S E := fun y => around S c d (breaker ·.pk msg) y.1
  Bounded A 4 2 ∧ ∀ r, Counted F C r → forge S F T N C r A = passes S c d
/-- A task has two honest signers i and j, and one list is joined. The start of i keeps two lists. If the start of j keeps
one, the budget holds and the forger wins whenever the keys pass. If it keeps two as well, the budget is broken and the
forger loses. -/
def Copies : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N C c d (t : Task) i j z z' both msg, i ≠ j → t.signers \ C = {i, j} →
  T ≤ #t.signers → (∀ k ∈ t.signers, k.val < N) →
  let run := twins ⟨i, z, t⟩ ⟨j, z', t⟩ both
  let A : Adversary S E := fun y => around S c d (fun table => run >>= fun _ => breaker table.pk msg) y.1
  reach S F T N C (fun _ _ last => let w := last.world
    (∃ L, w.Joined C t L) ∧ Hit w ⟨i, z, t⟩ ∧ (Hit w ⟨j, z', t⟩ ↔ both) ∧ (w.Budget C ↔ ¬ both))
    (fun y => around S c d (fun _ => run) y.1) = 1 ∧
  Bounded A 4 10 ∧ ∀ r, Counted F C r → forge S F T N C r A = if both then 0 else passes S c d
/-- Let all signers be honest and all blocks pass. A batch is prepared on any strings, and the request goes to the signers
of l. The forger's signature does not count at the opening once all signers have opened. It counts whenever the keys pass
if one signer has not opened, and at the later counts. -/
def Counts : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N C c d (t : Task) z (I : Finset Attempt) msg, t.signers.Nonempty →
  T ≤ #t.signers → (∀ j ∈ t.signers, j.val < N ∧ j ∉ C) → I.Nonempty → (∀ a ∈ I, t.Has a) →
  (∀ table streams, E.passes (E.eval table streams)) →
  let A (l : Finset Party) : Adversary S E := fun y => around S c d (fun table => do
    let _ ← round t.signers.toList 1 (.sign t.signers (← prepare t z) I msg) l.toList; breaker table.pk msg) y.1
  forge S F T N C (opened F C) (A t.signers) = 0 ∧
    (∀ j ∈ t.signers, forge S F T N C (opened F C) (A (t.signers.erase j)) = passes S c d) ∧
    ∀ r, Late F C r → forge S F T N C r (A t.signers) = passes S c d
def Claims : Prop := Covers ∧ Served ∧ Won ∧ Copies ∧ Counts
end Graupel.Resets.After.Control
