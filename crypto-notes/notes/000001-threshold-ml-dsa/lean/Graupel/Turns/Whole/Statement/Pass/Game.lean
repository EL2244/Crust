import Graupel.Statement.Release.Game
import Graupel.Turns.Whole.Statement.Game
/-! # Graupel with tokens: the game that counts at a pass

An attempt has passed once all honest members of the crew
have sent their locks (step R3) on one input of the lock's pad, with the true value (v' = v) and a rejection test that
accepts (b = 1). A message counts as signed once an attempt on it has passed and each honest party of the signer set has
approved it on that batch. So a forgery counts after locks on a false value, after a rejected attempt, and after locks for
which the builds of two honest members gave different values of LockHash, unless another attempt on the message passed.

The game is that of Whole/Statement/Game with one more record, which no step reads and the adversary does not see. At each
step R3 of an honest member it notes the input of the lock's pad for each attempt on which the member's own ciphertexts
hold v' and an accepting bit. The two ciphertexts are read under the key that the shares of the crew define. For keys that
meet the bounds of the premise on the evaluator, they hold the value v and the bit 1 - b of the rejection test (Decrypts in
Pass/Reading). For other keys the record follows the ciphertexts, and Pass/Clear prices the step to the test in the clear.
A member learns of a pass only if the coordinator returns its token in round R4, so no log of an application can follow
this count.

The model, the caps and the list of what the game leaves out are those of Whole/Statement/Game. -/
noncomputable section
namespace Graupel.Turns.Whole.Pass
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) {α : Type}

/-- The constant modulo m that the ciphertext holds, read with the shares of all members of the crew A and no noise. -/
def plaintext (state : Party → State E) (A : Finset Party) (m : ℕ) (ct : Ciphertext) : ℕ :=
  Release.nearest m (coefficients (∑ j ∈ A, phaseShare (state j).secrets A ct) 0)
/-- The encryption of v, as the build of the member with the secrets p forms it, holds v', and its encryption of 1 - b at
the range of v' holds 0. -/
def Opens (state : Party → State E) (A : Finset Party) (p : Secrets) (a : Attempt) (k : Kept E × Pick) (v' : Fin P4) : Prop :=
  plaintext state A P4 (E.valueAt p.id p.table k.1.block a.position k.2.2) = v' ∧
    plaintext state A P (E.rejectAt p.id p.table k.1.block a.position (rangeOf v')) = 0
/-- The input of the pad on the lock, as shareLock forms it: the view, the attempt and LockHash. -/
def lockInput (p : Secrets) (view : Digest) (a : Attempt) (k : Kept E × Pick) (v' : Fin P4) : Context :=
  let half (j : Fin 5) := (E.switch p.id p.table j (E.lockInput p.id p.table k.1.block a.position k.2.2 v' j)).2
  ⟨view, a, F.hash (.inl (.lock (F.hash (.inl (.ciphertext (E.valueAt p.id p.table k.1.block a.position k.2.2))))
    fun j => F.hash (.inl (.half (half j)))))⟩
/-- An entry of the record: a member, its run and the input of the pad. -/
abbrev Entry := Party × ℕ × Context
/-- The entries that a move adds, from the state g before it: one for each attempt that a step R3 answers and that meets
the test. -/
def meeting (test : Finset Party → Secrets → Attempt → Kept E × Pick → Fin P4 → Prop) (g : Config (scheme F Z)) :
    (x : Move (scheme F Z)) → x.Reply → List Entry
  | .step i run (.inr (.values v')), some (.locks _, _) =>
    let s : State E := g.state i
    match s.run run with
    | .told t _ view live => (List.finRange 56).filterMap fun a => (live a).bind fun k => (v' a).bind fun l =>
        if test t.signers s.secrets a k l then
          some (i, run, lockInput F s.secrets (F.hash (.inl (.values view v'))) a k l) else none
    | _ => []
  | _, _ => []
/-- The entries for a true value and an accepting bit. -/
def entries (g : Config (scheme F Z)) := meeting F Z (Opens g.state) g

section
variable (l : List Entry) (w : Log (scheme F Z)) (rid : Digest) (y : Crew.Inputs) (z : Context) (S : Finset Party) (msg : Bytes)
/-- Member c finished a run on the inputs y, as in Finished, and the record holds the input z for this run. -/
def Locked (c : Party) : Prop := ∃ run cmd I masked gates x x', asked cmd = some (S, msg, rid, I) ∧
  .step c run (.inl cmd) (Output.openers y.1 y.2.1 masked gates) [] ∈ w.events ∧
  .step c run (.inr (Input.openers y.2.2.1)) (Output.valueShares x) [] ∈ w.events ∧
  .step c run (.inr (Input.values y.2.2.2)) (Output.locks x') [] ∈ w.events ∧ (c, run, z) ∈ l
/-- The attempt that z names has passed: it had a reported value, some member sent its lock on z, and so did each honest
member of the crew, each with a true value and an accepting bit. -/
def Passed : Prop := (y.2.2.2 z.attempt).isSome ∧ (∃ c, Locked F Z l w rid y z S msg c) ∧
  ∀ c ∈ y.2.1, ¬ w.Corrupt c → Locked F Z l w rid y z S msg c
end
/-- A goal that also reads the record. -/
abbrev Aim (α : Type) := List Entry → Goal (scheme F Z) α
/-- A valid signature on a message for which no request was approved by its honest signers and passed on one attempt. -/
def goal : Aim F Z (Forgery types) := fun l => (model F Z).forged 4 fun w f => ∀ rid y z,
  (model F Z).New w (fun c r => Approved F Z w rid c r ∧ Passed F Z l w rid y z r.signers r.msg) false 4 f
/-- Such a forgery in a run in which no member was barred. -/
def clean : Aim F Z (Forgery types) := fun l f g => (fun a b => a ∧ ¬ b) <$> goal F Z l f g <*> barred F Z f g
/-- The game's answer to a move, with the record. -/
def answer (x : Move (scheme F Z)) (g : Config (scheme F Z) × List Entry) :
    Prog Oracle Oracle.Ans (x.Reply × Config (scheme F Z) × List Entry) :=
  (fun r => (r.1, r.2, entries F Z g.1 x r.1 ++ g.2)) <$> (model F Z).answer x g.1
/-- The run of the game: Model.play with the record, which starts empty. -/
def play (C : Finset Party) (A : Adversary F Z α) : Prog Oracle Oracle.Ans (α × Config (scheme F Z) × List Entry) := do
  let (pub, state, shared) ← (scheme F Z).setup
  (A (pub, fun i => if i ∈ C then some (state i) else none)).serve (answer F Z)
    (⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩, [])
/-- The chance that A reaches the goal, with the parties of C corrupt. -/
def chance (win : Aim F Z α) (C : Finset Party) (A : Adversary F Z α) : ℝ :=
  (Env.random Oracle.dist).Pr (play F Z C A >>= fun r => win r.2.2 r.1 r.2.1)
end Graupel.Turns.Whole.Pass
