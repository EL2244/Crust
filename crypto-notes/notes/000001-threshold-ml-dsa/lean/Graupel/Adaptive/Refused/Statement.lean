import Common.Threshold.Refused.Statement
import Graupel.Adaptive.Quantum.Statement.Claim
/-! # Graupel under adaptive corruption, when a refused command to reshare counts for nothing

In Adaptive/Game, with one committee and a dealer, the parties refuse each command to reshare and keep their state and
history. The common game logs such a command as consent, so one of them toward a committee that the model does not bear,
beside T - 1 corrupt members, makes the key count as lost. Here the goals are read on the log without these commands (the
stricter win of Common/Threshold/Refused). The refusal is the reply refused, and the forecast is the constant true. The
bounds hold with the same terms and counts, read at the adversary behind the sieve, which runs the adversary once, answers
commands to reshare and moves that the game refuses by itself, and passes the other moves on. For each move it counts
blocks, attempts or corrupt parties. It keeps the whole log, and this memory and work are not counted. As written it reads the log at each
move, about 2 ^ 127 reads at 2 ^ 64 moves.
Its test of the cap on attempts, which the solvers decide too, costs more as written: about 2 ^ 140 steps by
sorting and 2 ^ 194 by pairs (Adaptive/Quantum/Statement/StrongClaim). Counters with indexed sets make the work constant
for each move.
The model, the premises and the other limits are those of Adaptive/Game and of the claims in Whole and Quantum. This file
does not restate the count in the clear, the games after altered or generated keys, the strong forms, or the forms with
standard problems or seeds. Keys/Refused treats the count in the clear and the game in three stages, and
Quantum/Refused the strong forms. -/
noncomputable section
namespace Graupel.Adaptive.Refused
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- The reply refused, forecast for each command to reshare. -/
def refusal : Refusal (scheme F T N) := { no := Output.refused }
/-- The adversary A behind the sieve. -/
def behind (A : Adversary F T N) : Adversary F T N := ((model F T N).sieve (refusal F T N) ∅).run A
/-- The quantum program that runs B behind the sieve, on the registers of B. -/
def quantumBehind (B : QuantumAdversary F T N) : QuantumAdversary F T N := B.inside ((model F T N).sieve (refusal F T N) ∅)
/-- The chance of a forgery at the moment, read on the log without refused commands to reshare. -/
def forge (moment : Moment) (A : Adversary F T N) : ℝ := (model F T N).adv (.random Query.law) ∅
  (((model F T N).forged 4 (Unsigned F T N moment)).heeded Output.refused) A
/-- The same at a true release. This is Adaptive.forgeUnreleased written out, with the stricter goal in its last lines. -/
def forgeUnreleased (A : Adversary F T N) : ℝ := (Env.random Query.law).Pr do
  let (pub, state, shared) ← (scheme F T N).setup
  let r ← (A (pub, fun _ => none)).serve (answer F T N) (⟨⟨pub, []⟩, state, shared⟩, [])
  ((model F T N).forged 4 fun w f => ∀ y z, (model F T N).New w (Released F T N r.2.2 w y z) true 4 f).heeded
    Output.refused r.1 r.2.1
/-- The scheme never reshares and meets the condition of the common claim. Each stricter chance is the chance behind the
sieve, and at least the chance in the game as it stands. At the end of each play a holding is protected exactly if it was
born and fewer than its threshold of members are corrupt, and its line is that holding alone. For T ≥ 1 the dealt holding
is protected, whatever the adversary corrupts or commands. -/
def NoLoss : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ),
  (scheme F T N).NeverReshares Output.refused ∧ (model F T N).Foretold (refusal F T N) ∅ ∧ ∀ A : Adversary F T N,
    (∀ moment, forge F T N moment A = Adaptive.forge F T N moment (behind F T N A) ∧
      Adaptive.forge F T N moment A ≤ forge F T N moment A) ∧
    (forgeUnreleased F T N A = Adaptive.forgeUnreleased F T N (behind F T N A) ∧
      Adaptive.forgeUnreleased F T N A ≤ forgeUnreleased F T N A) ∧
    Leaves (fun r => let w := r.2.log.heeded Output.refused; ∀ strict h,
      ((model F T N).Protects w strict h ↔ w.Born h ∧ (model F T N).Fit w h) ∧
      (∀ h', (model F T N).Line w strict h h' ↔ h' = h) ∧
      (1 ≤ T → (model F T N).Protects w strict ⟨w.pub.pk, committee T N⟩)) ((model F T N).play ∅ A)
/-- The bound of Graupel.Adaptive.Unforgeable. -/
def Unforgeable : Prop := Always fun _ F T N A ε qH M =>
  forge F T N .opened A ≤ limit F T N (behind F T N A) false ε qH M
/-- The bound of Graupel.Adaptive.UnforgeableAtLastMessage. -/
def UnforgeableAtLastMessage : Prop := Always fun _ F T N A ε qH M =>
  forge F T N .answered A ≤ limit F T N (behind F T N A) true ε qH M
/-- The bound of Graupel.Adaptive.UnforgeableAtRelease. -/
def UnforgeableAtRelease : Prop := Always fun _ F T N A ε qH M =>
  forgeUnreleased F T N A ≤ limit F T N (behind F T N A) true ε qH M
/-- The bound of Graupel.Adaptive.QuantumUnforgeable. -/
def QuantumUnforgeable : Prop := Steady.Always fun _ F T N B ε q d h M =>
  forge F T N .opened B.shadow ≤ Steady.limit F T N (quantumBehind F T N B).shadow false ε q d h M
/-- The bound of Graupel.Adaptive.QuantumUnforgeableAtLastMessage. -/
def QuantumUnforgeableAtLastMessage : Prop := Steady.Always fun _ F T N B ε q d h M =>
  forge F T N .answered B.shadow ≤ Steady.limit F T N (quantumBehind F T N B).shadow true ε q d h M
/-- The bound of Graupel.Adaptive.QuantumUnforgeableAtRelease. -/
def QuantumUnforgeableAtRelease : Prop := Steady.Always fun _ F T N B ε q d h M =>
  forgeUnreleased F T N B.shadow ≤ Steady.limit F T N (quantumBehind F T N B).shadow true ε q d h M
end Graupel.Adaptive.Refused
