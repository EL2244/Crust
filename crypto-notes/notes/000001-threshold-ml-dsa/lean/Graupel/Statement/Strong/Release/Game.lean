import Graupel.Statement.OneMore.Game
import Graupel.Statement.Release.Game
import Graupel.Statement.Strong.Game
/-! # Graupel: the strong and one-more games at a true release

An attempt is released once all honest signers of its request have sent their last message (step W3) for it on the same
inputs and pad inputs, with the true value (v' = v) and an accepting bit (b = 1), as in Release.Game. The strong game
excuses the commitment hashes of released attempts alone, and the one-more game counts released attempts alone. So a
rejected attempt, a false value and a last round on different pad inputs excuse nothing.

The record is that of Release.Game, and each entry also holds the commitment hash that its party picked for the attempt.
The picked points are computed again from the log. No step reads the record, and the adversary does not see it. The
model, the caps and the list of what the game leaves out are those of Game. -/
noncomputable section
namespace Graupel.Release.Marks
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}

/-- The commitment hash that a run, which waits for step W3, picked for the attempt a. -/
def hashAt (s : State E) (run : ℕ) (a : Attempt) : Option Seed :=
  match s.run run with | .told _ _ _ live => (live a).map (·.2.1) | _ => none
/-- An entry of the record with a commitment hash. -/
abbrev Mark := Entry × Option Seed
/-- The entries l that a move adds, each with the hash that its party picked, read in the state g before the move. -/
def marked (g : Config (scheme F T N)) (l : List Entry) : List Mark :=
  l.map fun e => (e, hashAt (g.state e.1) e.2.1 e.2.2.1.attempt)
/-- The released attempts on the message, each named by its batch and number, with the hash that an honest signer picked
for it. -/
def releases (l : List Mark) (w : Log (scheme F T N)) (h : Threshold.Holding types) (msg : Bytes) :
    Set ((Digest × Attempt) × Seed) :=
  {x | ∃ y z r I, r.share = h ∧ r.msg = msg ∧ r.aux = .inr (x.1.1, I) ∧ z.1.attempt = x.1.2 ∧
    (model F T N).Enough w h (Released F T N (l.map (·.1)) w y z · r) ∧
    (∀ c ∈ r.signers, (model F T N).Honest w h c → Released F T N (l.map (·.1)) w y z c r) ∧
    ∃ c run, w.Started c run (.sign r) ∧ ((c, run, z), some x.2) ∈ l}
/-- The number of released attempts on the message. -/
def released (l : List Mark) (w : Log (scheme F T N)) (h : Threshold.Holding types) (msg : Bytes) : ℕ :=
  (Prod.fst '' releases F T N l w h msg).ncard
/-- A released attempt on the message picked the hash ct. -/
def Excused (l : List Mark) (w : Log (scheme F T N)) (h : Threshold.Holding types) (msg ct : Bytes) : Prop :=
  ∃ x ∈ releases F T N l w h msg, List.ofFn x.2 = ct
/-- The point μ ‖ w₁ that step W2 picks for attempt a. -/
def pointOf (A : Mat) (μ : Bytes) (S : Finset Party) (rid : Digest) (x : Bodies) (o : Attempt → ByParty Opener) (a : Attempt) :
    Code E (Option Bytes) :=
  openAll S (fun j o => oracle (.wCommit rid a j o)) (x a).2 (o a) >>= fun
    | none => pure none
    | some streams => do
      let y := rankedPoints A μ ((x a).1 - ∑ j ∈ S, (streams j).getD 0)
      let v ← each 16 fun j => shake (y j)
      let c ← each 16 fun j => sampleInBall <$> shake (take 48 (v j))
      pure ((firstGood c).map y)
/-- The points that the parties and attempts with P picked on the message, computed again for each answer of step W2. -/
def points (w : Log (scheme F T N)) (msg : Bytes) (P : Party → Request types → (Attempt → ByParty Opener) → Attempt → Prop) :
    Code E (List Bytes) := do
  let μ ← digest shake w.pub.pk msg
  List.flatten <$> w.events.mapM fun
    | .step c run (.inr (.openers o)) (.valueShares _) _ => (requestOf F T N w c run).elim (pure []) fun (r, rid) =>
        (bodiesOf F T N w c rid).elim (pure []) fun x => (fun p => (List.finRange 56).filterMap p) <$>
          each 56 fun a => if P c r o a then pointOf w.pub.A μ r.signers rid x o a else pure none
    | _ => pure []
/-- Attempt a of the request r is released on the openers o. -/
def ReleasedOn (l : List Mark) (w : Log (scheme F T N)) (r : Request types) (o : Attempt → ByParty Opener) (a : Attempt) : Prop :=
  ∃ view v' z, z.1.attempt = a ∧ (model F T N).Enough w r.share (Released F T N (l.map (·.1)) w (view, o, v') z · r) ∧
    ∀ c ∈ r.signers, (model F T N).Honest w r.share c → Released F T N (l.map (·.1)) w (view, o, v') z c r
/-- The picked points of the released attempts on the message, each read at the least honest signer of its request. -/
def picked (l : List Mark) (w : Log (scheme F T N)) (h : Threshold.Holding types) (msg : Bytes) :
    Prog Oracle Oracle.Ans (List Bytes) :=
  (points F T N w msg fun c r o a => r.share = h ∧ r.msg = msg ∧ ReleasedOn F T N l w r o a ∧
    IsLeast {j | j ∈ r.signers ∧ (model F T N).Honest w h j} c).via (primitives F fun _ => 0)
/-- A valid signature whose commitment hash is not excused. -/
def unmarked (l : List Mark) : Goal (scheme F T N) (Forgery types) :=
  (model F T N).forged 4 fun w f => ¬ Excused F T N l w f.origin f.msg f.sig.ct
/-- Such a signature, or two different valid signatures with one hash. -/
def strongGoal (l : List Mark) : Goal (scheme F T N) (Forgery types × Sig) := fun y g => do
  pure ((← unmarked F T N l y.1 g) ∨ (← twice F T N y g))
/-- More distinct valid signatures than there are released attempts. -/
def moreGoal (l : List Mark) : Goal (scheme F T N) Many := (model F T N).oneMore (released F T N l)
/-- The game's answer to a move, with the record. new gives the entries that the move adds. -/
def answer (new : Config (scheme F T N) → (x : Move (scheme F T N)) → x.Reply → List Entry) (x : Move (scheme F T N))
    (g : Config (scheme F T N) × List Mark) : Prog Oracle Oracle.Ans (x.Reply × Config (scheme F T N) × List Mark) :=
  (fun r => (r.1, r.2, marked F T N g.1 (new g.1 x r.1) ++ g.2)) <$> (model F T N).answer x g.1
/-- The run of the game: Model.play with the record, which starts empty. -/
def play (C : Finset Party) (A : Threshold.Adversary (scheme F T N) α) :
    Prog Oracle Oracle.Ans (α × Config (scheme F T N) × List Mark) := do
  let (pub, state, shared) ← (scheme F T N).setup
  (A (pub, fun i => if i ∈ C then some (state i) else none)).serve (answer F T N (entries F T N))
    (⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩, [])
/-- The chance that A reaches a goal which reads the record, with the parties of C corrupt. -/
def success (win : List Mark → Goal (scheme F T N) α) (C : Finset Party) (A : Threshold.Adversary (scheme F T N) α) : ℝ :=
  (Env.random Oracle.dist).Pr (play F T N C A >>= fun r => win r.2.2 r.1 r.2.1)
/-- The chance of a strong forgery. -/
def forgeStrong := success F T N (strongGoal F T N)
/-- The chance of one signature more. -/
def forgeMore := success F T N (moreGoal F T N)
end Graupel.Release.Marks
