import Graupel.Adaptive.Quantum.Statement.StrongClaim
import Graupel.Adaptive.Refused.Statement
/-! # The strong forms under adaptive corruption, when a refused command to reshare counts for nothing

In the dealt adaptive game the parties refuse each command to reshare, and the common game logs it as consent. So the key
counts as lost after one command toward a committee that the model does not bear beside T - 1 corrupt members, or after T
commands with none, and no later forgery counts. Here the goals of Quantum/Statement/StrongGame are read on the same record
and on the log without refused commands. The bounds hold with the same terms and counts at the adversary behind the program
Model.sieve of Common/Threshold/Refused, which is no lattice algorithm. Adaptive/Refused names the refusal and the forecast.

This program keeps the whole log and decides the model's tests at each move, and this memory and work are not counted.
The solvers decide the same tests, and StrongClaim prices the test on attempts at about 2 ^ 140 steps by sorting and
2 ^ 194 by pairs at 2 ^ 64 moves. Counters with indexed sets make it constant for each move. The model, the premises and the
limits apart from the loss are those of StrongClaim. The forms with standard problems follow from Kept (by points also from Common.Threshold.Refused.counts, for the length of the list) and are not written
out. The forms in the clear, on seeds and after altered keys keep the loss, as far as this folder goes. -/
noncomputable section
namespace Graupel.Adaptive.Strong.Refused
open Classical Finset Function Common Common.Threshold Graupel.Falls
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}
/-- The sieve, for adversaries with outputs in α. -/
def sieve := (model F T N).sieve (α := α) (Adaptive.Refused.refusal F T N) ∅
/-- The quantum program that runs B behind the sieve, on the registers of B. -/
def quantumBehind (B : Player F T N α) : Player F T N α := B.inside (sieve F T N)
/-- The chance of a goal, read on the log without refused commands to reshare. -/
def success (win : List Mark → Goal (scheme F T N) α) (A : Threshold.Adversary (scheme F T N) α) : ℝ :=
  Strong.success F T N (fun l => (win l).heeded Output.refused) A
/-- Each stricter chance is the chance behind the sieve. For the two goals it is at least the chance in the game as it stands. -/
def Transfers : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ),
  (∀ α win (A : Threshold.Adversary (scheme F T N) α), success F T N win A = Strong.success F T N win ((sieve F T N).run A)) ∧
  (∀ A, forgePoints F T N A ≤ success F T N (pointGoal F T N) A) ∧ ∀ A, forgeHashes F T N A ≤ success F T N (hashGoal F T N) A
/-- At the end of each play with the record, a holding is protected exactly if it was born and fewer than its threshold of
members are corrupt. For T ≥ 1 the dealt holding is protected, whatever the adversary corrupts or commands. -/
def NoLoss : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) α (A : Threshold.Adversary (scheme F T N) α),
  Leaves (fun r => let w := r.2.1.log.heeded Output.refused; ∀ strict h,
      ((model F T N).Protects w strict h ↔ w.Born h ∧ (model F T N).Fit w h) ∧
      (1 ≤ T → (model F T N).Protects w strict ⟨w.pub.pk, committee T N⟩))
    ((scheme F T N).setup >>= fun d => (A (d.1, fun _ => none)).serve (answer F T N) (⟨⟨d.1, []⟩, d.2.1, d.2.2⟩, []))
/-- The quantum program keeps the caps and the count of other moves, so Strong.Lifted and Strong.FromStandard apply to it, and
its shadow has the stricter chance in the game as it stands. -/
def Kept : Prop := ∀ α, Always α fun _ F T N B _ q d h M => (quantumBehind F T N B).Caps Move.isOracle 1 q d h ∧
  (∀ x, Law.Calls (!Move.isOracle ·) ((quantumBehind F T N B).shadow x) M) ∧
  ∀ win, success F T N win B.shadow = Strong.success F T N win (quantumBehind F T N B).shadow
/-- The bound of Graupel.Adaptive.Strong.ByPoints. -/
def ByPoints : Prop := Always Many fun _ F T N B ε q d h M => ∀ n, (∀ x, Leaves (·.2.2.length ≤ n) (B.shadow x)) →
  let A := (quantumBehind F T N B).shadow
  success F T N (pointGoal F T N) B.shadow ≤ World.rom.msis65 ((msis F T N n).run A) +
    limit F T N ((sorted F T N n).run A) (d * q + calls (q + (h + 11 * n)) M) ε
/-- The bound of Graupel.Adaptive.Strong.ByHashes. -/
def ByHashes : Prop := Always (Forgery types × Sig) fun _ F T N B ε q d h M =>
  let A := (quantumBehind F T N B).shadow; let c := calls (q + (h + 7)) M; let D := d * q + c
  success F T N (hashGoal F T N) B.shadow ≤ World.rom.msis65 ((msisBoth F T N).run A) + D * c / 2 ^ 379 +
    limit F T N ((alone F T N).run A) D ε
end Graupel.Adaptive.Strong.Refused
