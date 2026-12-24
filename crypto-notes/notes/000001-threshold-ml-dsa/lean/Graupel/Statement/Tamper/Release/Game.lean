import Graupel.Statement.Release.Clear
import Graupel.Statement.Tamper.Game
/-! # Graupel after a tampered key generation: the game that counts at a true release

The game is that of Tamper.Game with the record of Release.Game, for a test on each last message.

The test Opens reads the two ciphertexts under the dealer's opening key. After the change the shares of T or more signers
give the exact phase under this key plus an amount that the adversary can compute (Readings in Release.Claim). By reading,
it can also take this amount off the rounded and noisy shares that the parties send, so a record under the shares' own key
would miss true releases. No claim shows this step, or that the lock then opens. On dealt shares the two readings agree.
After a real key generation Theorem 2 (ii) of proofs/graupel-strong.md reaches this count only for a committee with T honest parties whose shares
are true.

The test Clear reads the value v and the bit b of the rejection test in the clear, on the changed table, seed and Γ. It
covers the count of proofs/graupel.md, with the limits that Release.Clear names: it asks all streams that give the block,
it is no efficient program, and no claim reaches the reading on the oracle's streams. The test Answered reads nothing, and
it gives the count of proofs/graupel-keygen.md. -/
noncomputable section
namespace Graupel.Tamper.Release
open Classical Finset Function Common Common.Threshold
open Graupel.Release (Entry nearest padInputs)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-- A test on the keys, a party's secrets, an attempt and the reported value. -/
abbrev Test (E : Evaluator) := Keys → Secrets → Attempt → Kept E × Pick → Fin P4 → Prop
/-- Under the opening key, the party's encryption of v holds v', and its encryption of 1 - b at the range of v' holds 0. -/
def Opens : Test E := fun κ p a k v' =>
  nearest P4 (coefficients (phase κ.ok (E.valueAt p.id p.table k.1.block a.position k.2.2)) 0) = v' ∧
    nearest P (coefficients (phase κ.ok (E.rejectAt p.id p.table k.1.block a.position (rangeOf v'))) 0) = 0
/-- In the clear, v' is the value of the rejection test and its bit accepts. -/
def Clear : Test E := fun κ _ => Graupel.Release.Clear κ
/-- Each last message counts, so a message is signed once all honest signers have answered on the same pad inputs. -/
def Answered : Test E := fun _ _ _ _ _ => True
variable (test : Test E)
/-- The entries that a move adds: one for each attempt that a step W3 answers and that meets the test. -/
def entries (κ : Keys) (g : Config (scheme F T N)) : (x : Move (scheme F T N)) → x.Reply → List Entry
  | .step i run (.inr (.values v')), some (.responseShares _, _) =>
    let s : State E := g.state i
    match s.run run with
    | .told _ _ view live => (List.finRange 56).filterMap fun a => (live a).bind fun k => (v' a).bind fun l =>
        if test κ s.secrets a k l then some (i, run, padInputs F s.secrets (F.hash (.values view v')) a k l) else none
    | _ => []
  | _, _ => []
/-- The game's answers, with the record. -/
def answer : (x : Move (scheme F T N) ⊕ Change) → (Bool × Keys × Config (scheme F T N)) × List Entry →
    Prog Oracle Oracle.Ans (Named (Moves F T N) Change x × (Bool × Keys × Config (scheme F T N)) × List Entry)
  | .inl x, s => (fun r => (r.1, r.2, entries F T N test s.1.2.1 s.1.2.2 x r.1 ++ s.2)) <$> Tamper.answer F T N C (.inl x) s.1
  | .inr d, s => (fun r => (r.1, r.2, s.2)) <$> Tamper.answer F T N C (.inr d) s.1
/-- The chance that A makes a change that leaves all errors short, and then forges on a message with no released attempt. -/
def forge (A : Adversary F T N) : ℝ := (Env.random Oracle.dist).Pr do
  let y ← opening F T N C
  let r ← (A y.1).serve (answer F T N C test) ((false, y.2), [])
  (fun forged => r.2.1.1 ∧ Short r.2.1.2.1 ∧ forged) <$> Graupel.Release.goal F T N r.2.2 r.1 r.2.1.2.2
end Graupel.Tamper.Release
