import Common.Threshold.Refused.Statement.Deaf
import Graupel.Adaptive.Quantum.Ideal.Statement
import Graupel.Adaptive.Quantum.Statement.AfterSolvers
import Graupel.Adaptive.Refused.Statement
/-! # Graupel under adaptive corruption, in the clear and after influenced keys, when a command to reshare counts for nothing

In these games, with one committee, the parties refuse each command to reshare (NeverReshares in Adaptive/Refused, NoLoss).
The common game logs such a command as consent. So the key counts as lost after one command toward a committee that the
model does not bear beside T - 1 corrupt members, or after T commands with none, and no later forgery counts.

The first part carries the count with the value and the bit read in the clear. Its goal is read on the log without refused
commands, and its terms at the adversary behind the sieve of Adaptive/Refused. The sieve keeps the whole log, and this
memory and work are not counted. As written it makes about 2 ^ 127 reads at 2 ^ 64 moves.
Its test of the cap on attempts, which the solvers decide too, costs more as written: about 2 ^ 140 steps by
sorting and 2 ^ 194 by pairs (Adaptive/Quantum/Statement/StrongClaim). Counters with indexed sets make the work constant
for each move.

The second part carries the game in three stages (a choice, a change, then signing), which refuses steps and logs none
before the change. Its goals are read on the log in which each command to reshare names a void holding, with no party and
threshold 1, from which no move is agreed (Common/Threshold/Refused/Statement/Deaf). Its terms are read at the adversary
behind the swap, which writes the void holding into each such command, makes one move for each move and keeps no state.
On both logs no consent to a move is left, and no claim here states that the two wins are equal.

The models, premises and other limits are those of Keys/Statement, Quantum/Statement/AfterClaim and Quantum/Ideal/Statement.
Counts lets the claims on solvers and the forms with standard problems apply behind the swap, and
Common.Threshold.Refused.Counts does so behind the sieve. These forms are not written out. Quantum/Refused has the dealt
strong forms on ciphertexts. The strong forms in the clear and after altered keys, the forms on seeds, the hidden form and the games with key generation
written out keep the loss, as far as this folder goes. -/
noncomputable section
namespace Graupel.Adaptive.Refused
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)
/-- Adaptive.forgeClear written out, with the stricter goal in its last lines. -/
def forgeClear (A : Adversary F T N) : ℝ := (Env.random Query.law).Pr do
  let y ← (Tamper.dealer F T N).via fun z => call (R := Query.Ans) (.inl z)
  let r ← (A (y.1.table, fun _ => none)).serve (fun x (g : Config (scheme F T N) × List Release.Entry) =>
      (fun r => (r.1, r.2, After.entries F T N Tamper.Release.Clear y.1 g.1 x r.1 ++ g.2)) <$> (model F T N).answer x g.1)
    (⟨⟨y.1.table, []⟩, fun i => (y.2 i, []), ()⟩, [])
  ((model F T N).forged 4 fun w f => ∀ y z, (model F T N).New w (Released F T N r.2.2 w y z) true 4 f).heeded
    Output.refused r.1 r.2.1
/-- For each adversary, the shadow of a quantum one among them, the stricter chance is the chance behind the sieve and at
least the chance in the game as it stands. The answers without the record are those of Adaptive/Game, where NoLoss says
what is left of the loss. -/
def ClearTransfers : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (A : Adversary F T N),
  forgeClear F T N A = Adaptive.forgeClear F T N (behind F T N A) ∧ Adaptive.forgeClear F T N A ≤ forgeClear F T N A
/-- The two clauses of Graupel.Adaptive.InClear. -/
def InClear : Prop := Always fun _ F T N A ε qH M => |forgeClear F T N A - forgeUnreleased F T N A| ≤ ε ∧
  forgeClear F T N A ≤ limit F T N (behind F T N A) true (2 * ε) qH M
/-- The bound of Graupel.Adaptive.QuantumInClear. -/
def QuantumInClear : Prop := Steady.Always fun _ F T N B ε q d h M =>
  forgeClear F T N B.shadow ≤ Steady.limit F T N (quantumBehind F T N B).shadow true (2 * ε) q d h M
end Graupel.Adaptive.Refused

namespace Graupel.Adaptive.After.Refused
open Classical Finset Function Common Common.Threshold Graupel.Falls
open Graupel.Tamper.Release (Test Answered Opens Clear)
open Graupel.Release (Entry)
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ)
/-- The swap, in the interface of the game in three stages. -/
def swap : Quantum.Code (Given E) (Reply S F T N) (Forgery types) (Given E) (Reply S F T N) (Forgery types) where
  σ := Unit
  first y := pure (y, ())
  host
    | .inl (.inl (.step i run x)), _ => (·, ()) <$> call (R := Reply S F T N) (.inl (.inl (.step i run (voided x))))
    | x, _ => (·, ()) <$> call x
  last a _ := pure a
/-- After.chance written out, with the stricter goal in its last line. -/
def chance (test : Test E) (new : List Entry → Log (scheme F T N) → Forgery types → Prop) (A : Adversary S F T N) : ℝ :=
  (Env.random Query.law).Pr do
    let y ← opening F T N
    let r ← (A y.1).serve (answer S F T N test) ⟨false, false, y.2.1, y.2.2, []⟩
    (fun forged => r.2.changed ∧ Short r.2.κ ∧ forged) <$> ((model F T N).forged 4 (new r.2.record)).voided r.1 r.2.g
/-- The count at the opening or at the last message. -/
def forge (moment : Moment) := chance S F T N (fun _ _ _ _ _ => True) fun _ => Unsigned F T N moment
/-- The count at a release, which the test decides. -/
def forgeBy (test : Test E) := chance S F T N test fun l w f => ∀ y z, (model F T N).New w (Released F T N l w y z) true 4 f
/-- Neither the steps nor the model read the old committee of a command to reshare, and each stricter chance is the chance
behind the swap. At each count it is at least the chance in the game as it stands. On each log with voided commands a
holding is protected exactly if it was born and fewer than its threshold of members are corrupt, and its line is that
holding alone. -/
def Transfers : Prop := ∀ (S : Source) (E : Evaluator) (F : Primitives E) (T N : ℕ), (model F T N).Deaf ∧
  (∀ test new A, chance S F T N test new A = After.chance S F T N test new ((swap S F T N).run A)) ∧
  (∀ A, (∀ moment, After.forge S F T N moment A ≤ forge S F T N moment A) ∧
    ∀ test, After.forgeBy S F T N test A ≤ forgeBy S F T N test A) ∧
  ∀ (w : Log (scheme F T N)) strict h, ((model F T N).Protects w.voided strict h ↔ w.Born h ∧ (model F T N).Fit w h) ∧
    ∀ h', (model F T N).Line w.voided strict h h' ↔ h' = h
/-- For T ≥ 1 the dealt holding is protected at the end of each play in three stages, whatever the adversary chooses,
changes, corrupts or commands. -/
def Kept : Prop := ∀ (S : Source) (E : Evaluator) (F : Primitives E) (T N : ℕ) test (A : Adversary S F T N) strict, 1 ≤ T →
  Leaves (fun r => (model F T N).Protects r.2.g.log.voided strict ⟨r.2.g.log.pub.pk, committee T N⟩)
    (opening F T N >>= fun y => (A y.1).serve (answer S F T N test) ⟨false, false, y.2.1, y.2.2, []⟩)
/-- The swap keeps the counts of calls and other moves. As the quantum program B.inside, it keeps the premises of the claims
on solvers, and its shadow has the distribution and the calls of the swap's run on the shadow of B. -/
def Counts : Prop := ∀ (S : Source) (E : Evaluator) (F : Primitives E) (T N : ℕ),
  (∀ (A : Adversary S F T N) qH M, Bounded F T N A qH M → Bounded F T N ((swap S F T N).run A) qH M) ∧
  ∀ (B : QuantumAdversary S F T N) q d h M, Steady.Solver.Meets B q d h M →
    Steady.Solver.Meets (B.inside (swap S F T N)) q d h M ∧
    ∀ x, Alike ((swap S F T N).run B.shadow x) ((B.inside (swap S F T N)).shadow x)
variable {S} (D : Drift S) (table : Bool → Caller S → ℝ)
/-- The five bounds of Graupel.Adaptive.After.Bounds. -/
def Bounds (Correct : Evaluator → ℝ → Prop) : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (A : Adversary S F T N) ε qH M,
  1 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → Correct E ε → Bounded F T N A qH M → let A' := (swap S F T N).run A
  forge S F T N .opened A ≤ limit F T N A' D table false ε qH M ∧ forge S F T N .answered A ≤ limit F T N A' D table true ε qH M ∧
  forgeBy S F T N Answered A ≤ limit F T N A' D table true ε qH M ∧ forgeBy S F T N Opens A ≤ limit F T N A' D table true ε qH M ∧
  forgeBy S F T N Clear A ≤ limit F T N A' D table true (2 * ε) qH M
/-- The five bounds of Graupel.Adaptive.After.Steady.Bounds. The program B.inside runs B behind the swap, on its registers. -/
def QuantumBounds (Correct : Evaluator → ℝ → Prop) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) T N (B : QuantumAdversary S F T N) ε q d h M, 1 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → Correct E ε →
  B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) →
  let A : Adversary S F T N := B.shadow; let A' : Adversary S F T N := (B.inside (swap S F T N)).shadow
  forge S F T N .opened A ≤ Steady.limit F T N A' D table false ε q d h M ∧
  forge S F T N .answered A ≤ Steady.limit F T N A' D table true ε q d h M ∧
  forgeBy S F T N Answered A ≤ Steady.limit F T N A' D table true ε q d h M ∧
  forgeBy S F T N Opens A ≤ Steady.limit F T N A' D table true ε q d h M ∧
  forgeBy S F T N Clear A ≤ Steady.limit F T N A' D table true (2 * ε) q d h M
/-- The bounds after a dealer whose output is altered. -/
def Altered : Prop := Bounds dealt Dealt.table Tamper.Correct
def QuantumAltered : Prop := QuantumBounds dealt Dealt.table Tamper.Correct
/-- The bounds after the ideal key generation. -/
def AfterIdeal : Prop := Bounds drawn Ideal.table IdealKeygen.Correct
def QuantumAfterIdeal : Prop := QuantumBounds drawn Ideal.table IdealKeygen.Correct
end Graupel.Adaptive.After.Refused
