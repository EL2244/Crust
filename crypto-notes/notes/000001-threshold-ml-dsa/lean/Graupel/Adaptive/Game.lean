import Graupel.Statement.Problems
import Graupel.Statement.Release.Game
/-! # Graupel in the game with adaptive corruption and no erasure

The parties run the code of the static game. Three things change. The PRF is a random oracle on its key and input, which
the adversary may call. The adversary may corrupt parties at any time, fewer than T in all. A corruption shows each state
that the party ever had, so each batch's fresh string, and from these the adversary recomputes all coins and pads.

The game refuses the T-th corruption. All 128 machines hold shares, so each of them counts, as in the static game. A
signer counts as honest if it is not corrupted by the end of the run. So a message counts as signed once each signer of
one request has reached the moment on the same inputs or is corrupted by the end. The three moments are those of the static
games (Statement.Game and Statement.Release.Game): the opening, the last message and a true release. The caps and the
list of what the game leaves out are those of the static game, but for adaptive corruption. The adversary is classical,
and Adaptive/Quantum runs the game on the shadow of a quantum one.

The parties refuse each command to reshare, but the common game logs it as consent. So these commands can make the key
count as lost, and then no forgery counts. One command suffices beside T - 1 corrupt members. Adaptive/Refused has the
bounds without this loss. -/
noncomputable section
namespace Graupel.Adaptive
open Classical Finset Function Common Common.Threshold

/-- The oracles of the static game, and the PRF on a key and an input. -/
abbrev Query := Oracle ⊕ Key × PrfInput
abbrev Query.Ans : Query → Type := Two Oracle.Ans fun x => x.2.Ans
def Query.law : (z : Query) → PMF z.Ans
  | .inl z => z.dist
  | .inr x => x.2.dist
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)
/-- How the calls of a party's code are answered. The hash of F stays a fixed function, and the PRF of F is not read. -/
def answers (keys : Party → Key) : (x : Call E) → Prog Query Query.Ans x.Ans
  | .oracle z => call (R := Query.Ans) (.inl z)
  | .hash x => pure (F.hash x)
  | .prf j x => call (R := Query.Ans) (.inr (keys j, x))
/-- A party keeps each of its earlier states beside the present one. -/
def scheme : Scheme types Query Query.Ans where
  In := Input
  Out := Output
  State := State E × List (State E)
  setup := (fun d => (d.1, fun i => (d.2 i, []), ())) <$> (deal F T N).via fun z => call (R := Query.Ans) (.inl z)
  card _ i := i
  given pub h := h = ⟨pub.pk, committee T N⟩
  coins := pure ()
  step _ r x _ s := onOracles <| (input s.1.secrets x).elim (pure ((.refused, []), s)) fun x =>
    (fun y => ((y.1, notes y.1), y.2, s.1 :: s.2)) <$> (step s.1 r x).via (answers F s.1.secrets.keys)
  ideal _ _ x := x.elim
  verify _ pk msg σ := accepts (fun x => call (R := Query.Ans) (.inl (Oracle.H x))) 55 pk msg σ

/-- The blocks and the attempts, counted as in the static game at parties that are honest when they step. -/
def blocks (w : Log (scheme F T N)) : ℕ :=
  (w.events.map fun | .step _ _ (.inl (.other (.inl t))) .. => t.extra.val + 1 | _ => 0).sum
def attempts (w : Log (scheme F T N)) : Set (Digest × Attempt) :=
  {x | ∃ i run r I, w.Started i run (.sign r) ∧ r.aux = .inr (x.1, I) ∧ x.2 ∈ I}
/-- Corruption at any time of fewer than T machines in all, with the caps of the static game. -/
def model : Model (scheme F T N) where
  tolerates c B := #B < c.T
  corruptible w _ := #{j | w.Corrupt j} + 1 < T
  allows w i run x := let w' := w.add (.step i run x Output.refused [])
    blocks F T N w' ≤ 2 ^ 64 ∧ (attempts F T N w').ncard ≤ 2 ^ 60
abbrev Adversary := Threshold.Adversary (scheme F T N) (Forgery types)
/-- In one run on the request r, party c opened on the view y.1, answered the openers y.2.1 in step W2, and answered the
values y.2.2 in step W3 for one attempt or more, as in Graupel.Finished. -/
def Finished (w : Log (scheme F T N)) (y : Digest × (Attempt → ByParty Opener) × ByAttempt (Fin P4)) (c : Party)
    (r : Request types) : Prop := (∃ a, (y.2.2 a).isSome) ∧ ∃ run x x', w.Started c run (.sign r) ∧
  w.Noted c run (.release y.1) ∧ .step c run (.inr (.openers y.2.1)) (.valueShares x) [] ∈ w.events ∧
  .step c run (.inr (.values y.2.2)) (.responseShares x') [] ∈ w.events
/-- No request for the message reached the moment with the same inputs at all its signers that are never corrupted. -/
def Unsigned : Moment → Log (scheme F T N) → Forgery types → Prop
  | .opened, w, f => ∀ y, (model F T N).New w (w.Released y) true 4 f
  | .answered, w, f => ∀ y, (model F T N).New w (Finished F T N w y) true 4 f
/-- The chance that A forges on a message that does not count as signed at the moment. -/
def forge (moment : Moment) (A : Adversary F T N) : ℝ :=
  (model F T N).adv (.random Query.law) ∅ ((model F T N).forged 4 (Unsigned F T N moment)) A

/-! ## The count at a true release -/
open Graupel.Release (Entry Opens padInputs)
/-- The entries that a move adds to the record, as in Release.entries: one for each attempt that a step W3 answers with
a true value and an accepting bit, read from the party's ciphertexts with the shares of all signers. -/
def entries (g : Config (scheme F T N)) : (x : Move (scheme F T N)) → x.Reply → List Entry
  | .step i run (.inr (.values v')), some (.responseShares _, _) =>
    let s : State E := (g.state i).1
    match s.run run with
    | .told t _ view live => (List.finRange 56).filterMap fun a => (live a).bind fun k => (v' a).bind fun l =>
        if Opens (fun j => (g.state j).1) t.signers s.secrets a k l then
          some (i, run, padInputs F s.secrets (F.hash (.values view v')) a k l) else none
    | _ => []
  | _, _ => []
/-- Party c finished a run on the request r with the inputs y, and the record l lists a run of c on r with the pad inputs z.
The record of this file lists the attempts answered with a true value and an accepting bit, and a record of After.entries those that meet its test. -/
def Released (l : List Entry) (w : Log (scheme F T N)) (y : Digest × (Attempt → ByParty Opener) × ByAttempt (Fin P4))
    (z : Context × Context) (c : Party) (r : Request types) : Prop :=
  Finished F T N w y c r ∧ ∃ run, w.Started c run (.sign r) ∧ (c, run, z) ∈ l
/-- The game's answer to a move, with the record, which no step reads and the adversary does not see. -/
def answer (x : Move (scheme F T N)) (g : Config (scheme F T N) × List Entry) :
    Prog Query Query.Ans (x.Reply × Config (scheme F T N) × List Entry) :=
  (fun r => (r.1, r.2, entries F T N g.1 x r.1 ++ g.2)) <$> (model F T N).answer x g.1
/-- The chance that A forges on a message for which no request was released, with the same inputs and pad inputs, at all
its signers that are never corrupted. -/
def forgeUnreleased (A : Adversary F T N) : ℝ := (Env.random Query.law).Pr do
  let (pub, state, shared) ← (scheme F T N).setup
  let r ← (A (pub, fun _ => none)).serve (answer F T N) (⟨⟨pub, []⟩, state, shared⟩, [])
  (model F T N).forged 4 (fun w f => ∀ y z, (model F T N).New w (Released F T N r.2.2 w y z) true 4 f) r.1 r.2.1

end Graupel.Adaptive
