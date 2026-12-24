import Graupel.Statement.Game
/-! # Graupel: the game that counts at a true release

Section 1 of proofs/graupel.md calls an attempt released once all honest signers have sent their last message (step W3) for it on the
same pad inputs, with the true value (v' = v) and a rejection test that accepts (b = 1). A message counts as signed only
then. So a forgery counts after a last round with a false value, after a rejected attempt, and after a last round in
which the builds of two honest signers gave different inputs to the pads of the lock.

The game is that of Game with one more record, which no step reads and the adversary does not see. At each step W3 of an
honest party it notes the pad inputs of each attempt on which the party's own ciphertexts hold v' and an accepting bit.
The two ciphertexts are read under the key that the shares of all signers define. For keys that meet the bounds of the
premise on the evaluator, they hold the value v and the bit 1 - b of the rejection test (Decrypts in Release.Reading). For
other keys the record follows the ciphertexts, and Release.Clear prices the step to the test in the clear. No honest party
learns the bit, so no log of an application can follow this count.

The model, the caps and the list of what the game leaves out are those of Game. -/
noncomputable section
namespace Graupel.Release
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- The integer nearest to m x / Q, modulo m. -/
def nearest (m : ℕ) (x : ZQ) : ℕ := (2 * m * x.val + Q) / (2 * Q) % m
/-- The constant modulo m that the ciphertext holds, read with the shares of all signers of S and no noise. -/
def plaintext (state : Party → State E) (S : Finset Party) (m : ℕ) (ct : Ciphertext) : ℕ :=
  nearest m (coefficients (∑ j ∈ S, phaseShare (state j).secrets S ct) 0)
/-- The encryption of v, as the build of the party with the secrets p forms it, holds v', and its encryption of 1 - b at
the range of v' holds 0. -/
def Opens (state : Party → State E) (S : Finset Party) (p : Secrets) (a : Attempt) (k : Kept E × Pick) (v' : Fin P4) : Prop :=
  plaintext state S P4 (E.valueAt p.id p.table k.1.block a.position k.2.2) = v' ∧
    plaintext state S P (E.rejectAt p.id p.table k.1.block a.position (rangeOf v')) = 0
/-- The inputs of the pads on the lock and on the share of z, as shareResponse forms them. -/
def padInputs (p : Secrets) (view : Digest) (a : Attempt) (k : Kept E × Pick) (v' : Fin P4) : Context × Context :=
  let half (j : Fin 5) := (E.switch p.id p.table j (E.lockInput p.id p.table k.1.block a.position k.2.2 v' j)).2
  (⟨view, a, F.hash (.lock (F.hash (.ciphertext (E.valueAt p.id p.table k.1.block a.position k.2.2)))
    fun j => F.hash (.half (half j)))⟩, ⟨view, a, F.hash (.ciphertext (p.table.ctResponse k.2.2))⟩)
/-- An entry of the record: a party, its run and the two pad inputs. -/
abbrev Entry := Party × ℕ × Context × Context
/-- The entries that a move adds, from the state g before it: one for each attempt that a step W3 answers with a true value
and an accepting bit. -/
def entries (g : Config (scheme F T N)) : (x : Move (scheme F T N)) → x.Reply → List Entry
  | .step i run (.inr (.values v')), some (.responseShares _, _) =>
    let s : State E := g.state i
    match s.run run with
    | .told t _ view live => (List.finRange 56).filterMap fun a => (live a).bind fun k => (v' a).bind fun l =>
        if Opens g.state t.signers s.secrets a k l then
          some (i, run, padInputs F s.secrets (F.hash (.values view v')) a k l) else none
    | _ => []
  | _, _ => []
/-- Party c finished a run on the request r with the inputs y, and the record l lists a run of c on r with the pad inputs z.
The record of this file lists the attempts answered with a true value and an accepting bit, and a record of Tamper.Release.entries those that meet its test. -/
def Released (l : List Entry) (w : Log (scheme F T N)) (y : Digest × (Attempt → ByParty Opener) × ByAttempt (Fin P4))
    (z : Context × Context) (c : Party) (r : Request types) : Prop :=
  Finished F T N w y c r ∧ ∃ run, w.Started c run (.sign r) ∧ (c, run, z) ∈ l
/-- A valid signature on a message for which no request was released at all its honest signers with the same inputs and
the same pad inputs. -/
def goal (l : List Entry) : Goal (scheme F T N) (Forgery types) :=
  (model F T N).forged 4 fun w f => ∀ y z, (model F T N).New w (Released F T N l w y z) true 4 f
/-- The game's answer to a move, with the record. -/
def answer (x : Move (scheme F T N)) (g : Config (scheme F T N) × List Entry) :
    Prog Oracle Oracle.Ans (x.Reply × Config (scheme F T N) × List Entry) :=
  (fun r => (r.1, r.2, entries F T N g.1 x r.1 ++ g.2)) <$> (model F T N).answer x g.1
/-- The run of the game: Model.play with the record, which starts empty. -/
def play {α : Type} (C : Finset Party) (A : Threshold.Adversary (scheme F T N) α) :
    Prog Oracle Oracle.Ans (α × Config (scheme F T N) × List Entry) := do
  let (pub, state, shared) ← (scheme F T N).setup
  (A (pub, fun i => if i ∈ C then some (state i) else none)).serve (answer F T N)
    (⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩, [])
/-- The chance that A forges, with the parties of C corrupt. -/
def forge (C : Finset Party) (A : Adversary F T N) : ℝ :=
  (Env.random Oracle.dist).Pr (play F T N C A >>= fun r => goal F T N r.2.2 r.1 r.2.1)
end Graupel.Release
