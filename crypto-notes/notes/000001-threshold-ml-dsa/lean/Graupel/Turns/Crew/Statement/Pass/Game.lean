import Graupel.Statement.Release.Game
import Graupel.Turns.Crew.Statement.Game
/-! # Graupel by turns: the game that counts at a pass

An attempt has passed once all honest members of the crew have sent their last message on the same inputs of the pads, with the true value (v' = v) and a rejection test that
accepts (b = 1). A message counts as signed once an attempt on it has passed and each honest party of the signer set has
approved it on that batch. So a forgery counts after a last round on a false value, after a rejected attempt, and after a
last round in which the builds of two honest members gave different inputs to a pad, unless another attempt on the message
passed. The game here asks for equal inputs of both pads, on the lock and on the share of z, as Graupel's count at a true
release does.

The game is that of Crew/Statement/Game with one more record, which no step reads and the adversary does not see. It is
the record of Graupel/Statement/Release/Game, with the crew as the signers. The two ciphertexts are read under the key that
the shares of the crew define. For keys that meet the bounds of the premise on the evaluator, they hold the value v and the
bit 1 - b of the rejection test (Decrypts in Pass/Reading). For other keys the record follows the ciphertexts. No honest
party learns the bit, so no log of an application can follow this count.

The model, the caps and the lists of what the game leaves out are those of Crew/Statement/Game and Crew/Statement/Protocol. -/
noncomputable section
namespace Graupel.Turns.Crew.Pass
open Classical Finset Function Common Common.Threshold
open Graupel.Release (Entry Opens padInputs)
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) {α : Type}

/-- A test on the parties' states, the crew, a member's secrets, an attempt with its kept values, and the reported value. -/
abbrev Test (E : Evaluator) := (Party → State E) → Finset Party → Secrets → Attempt → Kept E × Pick → Fin P4 → Prop
/-- The entries that a move adds, from the parties' states before it: one for each attempt that a last round answers and
that meets the test. -/
def meeting (test : Test E) (state : Party → State E) : (x : Move (scheme F Z)) → x.Reply → List Entry
  | .step i run (.inr (.values v')), some (.other (.responseShares _), _) =>
    match (state i).run run with
    | .told t _ view live => (List.finRange 56).filterMap fun a => (live a).bind fun k => (v' a).bind fun l =>
        if test state t.signers (state i).secrets a k l then
          some (i, run, padInputs F.toPrimitives (state i).secrets (F.hash (.values view v')) a k l) else none
    | _ => []
  | _, _ => []
/-- The entries for a true value and an accepting bit. -/
def entries := meeting F Z Opens

section
variable (l : List Entry) (w : Log (scheme F Z)) (rid : Digest) (y : Inputs) (z : Context × Context) (S : Finset Party) (msg : Bytes)
/-- Member c finished a run on the inputs y, as in Finished, and the record holds the pad inputs z for this run. -/
def Locked (c : Party) : Prop := ∃ run cmd I masked gates x x', asked cmd = some (S, msg, rid, I) ∧
  .step c run (.inl cmd) (Output.openers y.1 y.2.1 masked gates) [] ∈ w.events ∧
  .step c run (.inr (.openers y.2.2.1)) (Output.other (.valueShares x)) [] ∈ w.events ∧
  .step c run (.inr (.values y.2.2.2)) (Output.other (.responseShares x')) [] ∈ w.events ∧ (c, run, z) ∈ l
/-- The attempt that z names has passed: it had a reported value, some member sent its last message on z, and so did each
honest member of the crew, each with a true value and an accepting bit. -/
def Passed : Prop := (y.2.2.2 z.1.attempt).isSome ∧ (∃ c, Locked F Z l w rid y z S msg c) ∧
  ∀ c ∈ y.2.1, ¬ w.Corrupt c → Locked F Z l w rid y z S msg c
end
/-- No request for the message was approved by its honest signers and passed on one attempt. -/
def Unsigned (l : List Entry) (w : Log (scheme F Z)) (f : Forgery types) : Prop := ∀ rid y z,
  (model F Z).New w (fun c r => Approved F Z w rid c r ∧ Passed F Z l w rid y z r.signers r.msg) false 4 f
/-- A valid signature on such a message. -/
def goal (l : List Entry) : Goal (scheme F Z) (Forgery types) := (model F Z).forged 4 (Unsigned F Z l)
/-- The game's answer to a move, with the record. -/
def answer (x : Move (scheme F Z)) (g : Config (scheme F Z) × List Entry) :
    Prog Oracle Oracle.Ans (x.Reply × Config (scheme F Z) × List Entry) :=
  (fun r => (r.1, r.2, entries F Z g.1.state x r.1 ++ g.2)) <$> (model F Z).answer x g.1
/-- The run of the game: Model.play with the record, which starts empty. -/
def play (C : Finset Party) (A : Adversary F Z α) : Prog Oracle Oracle.Ans (α × Config (scheme F Z) × List Entry) := do
  let (pub, state, shared) ← (scheme F Z).setup
  (A (pub, fun i => if i ∈ C then some (state i) else none)).serve (answer F Z)
    (⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩, [])
/-- The chance of a forgery, with the parties of C corrupt. -/
def forge (C : Finset Party) (A : Adversary F Z (Forgery types)) : ℝ :=
  (Env.random Oracle.dist).Pr (play F Z C A >>= fun r => goal F Z r.2.2 r.1 r.2.1)
end Graupel.Turns.Crew.Pass
