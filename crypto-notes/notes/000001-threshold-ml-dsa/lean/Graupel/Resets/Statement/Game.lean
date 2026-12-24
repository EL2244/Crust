import Graupel.Statement.Reductions.Outer
import Graupel.Statement.Release.Game
/-! # Graupel under copies, restarts and chosen strings: the game

The parties run the code of the static game (Statement.Protocol) on a dealt key, and fewer than T of them are corrupt from
the start. A process runs an honest party's code and holds one batch. The adversary starts processes, as many as it
likes, and chooses the 48-byte string of each. So a known, biased or repeated source is a special case, and so is a
restart on the stored record. It may copy a process between two steps and run both. Steps run whole. A request to sign
that the adversary hands to a process counts as approved by its party.

The adversary loses if it breaks the budget: at the end, each list of coin commitments that all its honest signers kept
must have one good signer, which keeps it from a start whose processes took the same inputs in the same order. It also loses above
2 ^ 64 blocks or 2 ^ 60 attempts, counted over distinct steps. A message counts as signed once some process of each honest
signer of one request has reached the moment on the same inputs. The three moments are those of the static games: the
opening, the last message and a true release.

The budget is global: one joined list with no good signer voids the verdict for each message. The adversary picks the
tasks, so a task with one honest signer leaves no room for a hit. With T signers of which T - 1 are corrupt, the claim ends
once a start that keeps a list has a second process that takes another input, also if this input only drops the process. The budget holds if
the corrupt parties and the parties that can be hit number fewer than T together (Witness.ReachSpec). A copy shows nothing
of its state, and a copy or a record that the adversary reads is a corruption. The adversary loses above the caps, and the
game does not stop there.

A process has no memory of other batches, so the same batch may run in many processes of one party. Each signing run of a
process has a number, which is a part of its inputs. A process may keep several signing runs at a time, as in the static
game, and the game has no order to abandon a run. The game leaves out what the static game leaves out, but for repeated
strings and restored state: derived seeds, builds that differ in the blocks or samplers, key generation, resharing,
adaptive corruption and side channels. All processes of one party run one build. -/
noncomputable section
namespace Graupel.Resets
open Classical Finset Function Common
open Common (Game)
open Graupel.Release (Opens padInputs)
variable {E : Evaluator} {Z σ : Type} {V : Z → Type}

/-! ## Processes -/
/-- A start names the party, the string that the adversary supplies, and the task. -/
structure Start where (party : Party) (string : Seed) (task : Task)
/-- A step that was not refused: the run, its state before the step, the input and the output. -/
structure Event (E : Evaluator) where (run : ℕ) (before : Run E) (input : Input) (output : Output)
/-- A process: its start, its state, and its steps since the start, newest first. -/
structure Process (E : Evaluator) where (start : Start) (state : State E) (past : List (Event E))
/-- Step B1 of Protocol in run 0, with the supplied string in place of the draw. -/
def begin (s : State E) (x : Start) : Code E (Output × State E) :=
  let p := s.secrets; let t := x.task
  if p.id ∈ t.signers ∧ p.T ≤ #t.signers ∧ ∀ j ∈ t.signers, j.val < p.N then do
    let tid ← hash (.task p.handle t)
    let o ← coins p x.string .coinOpener ⟨tid, 0, 0⟩; let c ← oracle (.coinCommit tid p.id o)
    pure (.coinCommitment c.1, s.put 0 (.coinCommitted t x.string tid o c.1))
  else pure (.refused, s)
/-- The inputs that reach the code of a process whose steps used the runs of the list. It starts no second batch, and a
signing run takes a new number. -/
def Takes (used : List ℕ) (r : ℕ) : Input → Prop
  | .start _ => False
  | .sign .. => r ≠ 0 ∧ r ∉ used
  | _ => True
/-- The process after a step of run r on the input x, with the output and the state y. -/
def Process.after (p : Process E) (r : ℕ) (x : Input) (y : Output × State E) : Process E :=
  if y.1 = .refused then p else ⟨p.start, y.2, ⟨r, p.state.run r, x, y.1⟩ :: p.past⟩

/-! ## Moves -/
/-- The adversary calls an oracle, starts a process, copies process number p, or hands it an input for its run r. -/
inductive Move | oracle (z : Oracle) | start (x : Start) | copy (p : ℕ) | feed (p r : ℕ) (x : Input)
abbrev Move.Reply : Move → Type | oracle z => z.Ans | start _ | copy _ | feed .. => Output
/-- Marks oracle calls. -/
def Move.isOracle : Move → Bool | oracle _ => true | _ => false
/-- The table, the state that the dealer gave each party, and all processes in the order of their making. -/
structure World (E : Evaluator) where (table : Table) (dealt : Party → State E) (procs : List (Process E))
/-- The adversary gets the table and the states of the corrupt parties. It outputs a message and a signature. -/
abbrev Adversary (E : Evaluator) := Given E → Prog Move Move.Reply (Bytes × Sig)
variable (F : Primitives E) (T N : ℕ) (C : Finset Party) (ora : (z : Oracle) → Prog Z V z.Ans)
/-- The dealer of the static game. -/
def opening : Prog Z V (Given E × World E) :=
  (fun d => ((d.1, fun i => if i ∈ C then some (d.2 i) else none), ⟨d.1, d.2, []⟩)) <$> (deal F T N).via ora
/-- The answers to the moves, where answer p serves the calls of the code of the party with the secrets p. A new process
takes the next number. -/
def hosting (answer : Secrets → (x : Call E) → σ → Prog Z V (x.Ans × σ)) :
    (x : Move) → World E × σ → Prog Z V (x.Reply × World E × σ)
  | .oracle z, g => (·, g) <$> ora z
  | .start x, (w, u) => if x.party ∈ C then pure (.refused, w, u) else
      let s := w.dealt x.party
      (fun y => (y.1.1, if y.1.1 = .refused then w else { w with procs := w.procs ++ [⟨x, y.1.2, []⟩] }, y.2)) <$>
        (begin s x).serve (answer s.secrets) u
  | .copy p, (w, u) => pure (w.procs[p]?.elim (.refused, w, u) fun q => (.done, { w with procs := w.procs ++ [q] }, u))
  | .feed p r x, (w, u) => match w.procs[p]? with
    | some q => if Takes (q.past.map (·.run)) r x then
        (fun y => (y.1.1, { w with procs := w.procs.set p (q.after r x y.1) }, y.2)) <$>
          (step q.state r x).serve (answer q.state.secrets) u
      else pure (.refused, w, u)
    | none => pure (.refused, w, u)

/-! ## The budget and the caps -/
/-- The inputs since the start that changed the state of the process or ended it, newest first. -/
def Process.history (p : Process E) : List (ℕ × Input) := p.past.map fun e => (e.run, e.input)
/-- The process passed the test of step B2 on the list L, and opened its commitment. -/
def Process.Keeps (p : Process E) (L : ByParty Digest) : Prop :=
  ∃ e ∈ p.past, e.input = .coinCommitments L ∧ ∃ o, e.output = .coinOpener o
namespace World
variable (w : World E)
/-- A process of the start x keeps L. -/
def Keeps (x : Start) (L : ByParty Digest) : Prop := ∃ p ∈ w.procs, p.start = x ∧ p.Keeps L
/-- Of any two histories from the start x, one is the beginning of the other. -/
def Chain (x : Start) : Prop := ∀ p ∈ w.procs, ∀ p' ∈ w.procs, p.start = x → p'.start = x →
  p.history <:+ p'.history ∨ p'.history <:+ p.history
/-- The task has an honest signer, and each honest signer keeps L. -/
def Joined (t : Task) (L : ByParty Digest) : Prop :=
  (t.signers \ C).Nonempty ∧ ∀ j ∈ t.signers \ C, ∃ s, w.Keeps ⟨j, s, t⟩ L
/-- Party g keeps L from a start whose histories form one chain. -/
def Good (g : Party) (t : Task) (L : ByParty Digest) : Prop := ∃ s, w.Keeps ⟨g, s, t⟩ L ∧ w.Chain ⟨g, s, t⟩
/-- Each joined list has a good signer. -/
def Budget : Prop := ∀ t L, w.Joined C t L → ∃ g ∈ t.signers \ C, w.Good g t L
/-- A block counts once for each pair of a start and a list that it keeps, and once for a start that keeps none. -/
def blocks : ℕ := ∑ x ∈ (w.procs.map (·.start)).toFinset, (x.task.extra.val + 1) * max 1 {L | w.Keeps x L}.ncard
/-- The attempts on which a process ran step W1, each named by its batch and number. -/
def attempts : Set (Digest × Attempt) :=
  {y | ∃ p ∈ w.procs, ∃ e ∈ p.past, ∃ S I msg, e.input = .sign S y.1 I msg ∧ y.2 ∈ I}
end World

/-! ## Signed messages -/
/-- A request: the signers, the batch, the attempts and the message. -/
structure Request where (signers : Finset Party) (rid : Digest) (attempts : Finset Attempt) (msg : Bytes)
/-- What the signers must share at a moment: the view of step W1, the openers, the reported values, and the inputs of the
pads on the lock and on z. Each moment reads a part of it. -/
structure Shared where
  (view : Digest) (openers : Attempt → ByParty Opener) (values : ByAttempt (Fin P4)) (pads : Context × Context)
/-- The moments at which a message may count as signed. -/
inductive Count | opened | answered | released
section
variable (p : Process E) (q : Request) (y : Shared) (r : ℕ)
/-- In run r the process took the request and opened on the view. -/
def Process.Opened : Prop := ∃ e ∈ p.past, e.run = r ∧ e.input = .sign q.signers q.rid q.attempts q.msg ∧ ∃ u v, e.output = .openers y.view u v
/-- It also answered the openers in step W2, and the values in step W3 for one attempt or more. -/
def Process.Answered : Prop := p.Opened q y r ∧ (∃ a, (y.values a).isSome) ∧
  (∃ e ∈ p.past, e.run = r ∧ e.input = .openers y.openers ∧ ∃ u, e.output = .valueShares u) ∧
  ∃ e ∈ p.past, e.run = r ∧ e.input = .values y.values ∧ ∃ u, e.output = .responseShares u
/-- For one attempt it did so on these pad inputs, and its own ciphertexts held the reported value and an accepting bit.
They are read with the dealt shares of all signers, as in Release.Game. -/
def Process.Released (dealt : Party → State E) : Prop := p.Answered q y r ∧
  ∃ e ∈ p.past, e.run = r ∧ e.input = .values y.values ∧ ∃ t rid view live a k l,
    e.before = .told t rid view live ∧ live a = some k ∧ y.values a = some l ∧ Opens dealt t.signers p.state.secrets a k l ∧
    y.pads = padInputs F p.state.secrets (F.hash (.values view y.values)) a k l
def Process.Reached (dealt : Party → State E) : Count → Prop
  | .opened => p.Opened q y r
  | .answered => p.Answered q y r
  | .released => p.Released F q y r dealt
end
/-- One request for the message has an honest signer, and some process of each honest signer reached the moment on the
same inputs. -/
def World.Signed (w : World E) (k : Count) (msg : Bytes) : Prop := ∃ (q : Request) (y : Shared), q.msg = msg ∧
  (q.signers \ C).Nonempty ∧ ∀ j ∈ q.signers \ C, ∃ p ∈ w.procs, p.start.party = j ∧ ∃ r, p.Reached F q y r w.dealt k
/-- The adversary kept the budget and the caps. -/
def World.Within (w : World E) : Prop := w.Budget C ∧ w.blocks ≤ 2 ^ 64 ∧ w.attempts.ncard ≤ 2 ^ 60
/-- The verdict: a valid signature on a message that does not count as signed, within the budget and the caps. -/
def verdict (k : Count) (f : Bytes × Sig) (w : World E) : Prog Z V Bool :=
  (fun ok => decide (ok ∧ ¬ w.Signed F C k f.1 ∧ w.Within C)) <$> accepts (fun x => ora (.H x)) 55 w.table.pk f.1 f.2
/-- The game in the random oracle model. -/
def game (k : Count) : Game (Given E) Move.Reply (Bytes × Sig) :=
  .on Oracle.dist ((fun y => (y.1, y.2, ())) <$> opening F T N C call)
    (hosting C call fun p x u => (·, u) <$> primitives F p.keys x) fun f g => verdict F C call k f g.1
/-- The chance that A forges, with the parties of C corrupt. -/
def forge (k : Count) (A : Adversary E) : ℝ := (game F T N C k).chance A
end Graupel.Resets
