import Glaze.Game.Quantum.At228.Quantum.Statement.Whole
import Common.Threshold.Refused.Statement.Deaf
/-! # Glaze against calls in superposition: the bounds when commands to reshare do not lose the key

Glaze has no resharing, and each party refuses a command to move the key. The common game logs such a command, and at level
0 one command to one honest party makes the key count as lost. Here the win is read on the log in which each such command
names a void committee (Common/Threshold/Refused/Statement/Deaf). The bounds are those of Unforgeable over ideal coins, with
the argument at 192 and at 228 bits, at the same counts. They stand at the adversary swapped, which has the registers,
operations, slots and layers of the adversary, writes the void committee into these commands and passes all other calls on.
It is an adversary of the same class with the same counts, so WholeSolvers, WholeNamed and SolverBorn name the circuits of
its solvers. The limits of Unforgeable stay. The end problems are not the published ones, the solvers hold two
compressed databases and private random oracles, chances are those of shadows, and time and memory are not counted. The
bounds are void from d q = 2 ^ 190 or 2 ^ 125 calls on, and at 228 bits from d q = 2 ^ 225 or 2 ^ 168 calls on.

The swap keeps no state and reads no rule. In this game nothing is left of the loss by commands to reshare (Stricter). Each
such command still counts as one of the M moves. Game/Refused reads the win on the log without refused commands. At the end
of a play both forms ask that the key was born and its committee is fit, by Plain and SwapPlain, and no claim equates them.
No other bound of these folders is restated, so these keep the loss: Seeds, Sampled, the classical bounds at 228 bits, and
the bounds on the engine and on real messages (secure, netSecure, allSecure, shortSecure and those with all oracles), with
the figures summed from them. The games on the engine have hosts of their own and need a step of their own. -/
noncomputable section
namespace Glaze.Game.Quantum.Refused
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
variable {Γ : Setting} {Z O : Type} {V : Z → Type} {RO : O → Type} {S : Scheme (types Γ) O RO}
/-- The adversary with the swap between it and the game. Calls of its own oracles pass. -/
def swapped (𝒜 : Quantal S V) : Quantal S V :=
  let move (x : Move S ⊕ Z) := (·, ()) <$> call (R := Two Move.Reply V) x
  ⟨𝒜.S, 𝒜.start, fun x => (𝒜.tree x).serve (fun
    | .inl (.step i run y), _ => move (.inl (.step i run (voided y)))
    | y, _ => move y) (fun a _ => pure a) ()⟩
/-- **The condition holds** at both sizes of the argument, and the parties refuse each such command. The swapped adversary
plays as the swap around the adversary's play, in each scheme. It keeps the counts, and each form of the caps whose routines
make oracle calls alone. -/
def Meets : Prop := ∀ Γ : Setting,
  (∀ Qa Qs Qr, (model₃ Γ Qa Qs Qr).Deaf ∧ (At228.model₃ Γ Qa Qs Qr).Deaf) ∧
  ((scheme₃ Γ).NeverReshares (.inner .refused, none) ∧ (At228.scheme₃ Γ).NeverReshares (.inner .refused, none)) ∧
  ∀ (Z O : Type) (V : Z → Type) (RO : O → Type) (S : Scheme (types Γ) O RO) (𝒜 : Quantal S V),
    let o : Move S ⊕ Z → Bool := Sum.elim Move.isOracle fun _ => true
    (∀ ν, (swapped 𝒜).plays ν = S.swap.run (𝒜.plays ν)) ∧ (∀ q d h M, 𝒜.Counts q d h M → (swapped 𝒜).Counts q d h M) ∧
    ∀ ok j, (∀ f, ok f → Law.Plain o f j) → ∀ q d h, 𝒜.Meets o ok q d h → (swapped 𝒜).Meets o ok q d h
/-- **The win is stricter, and the loss is gone.** Each adversary wins at least as often, at both sizes. A key is protected
exactly if it was born and its committee is fit. On the log with one refused command, the game as it stands has lost the key
and this one has not. -/
def Stricter : Prop := ∀ (Γ : Setting) (n : Numbers) Qr, let G := model₃ Γ n.Qa n.Qs Qr; let G' := At228.model₃ Γ n.Qa n.Qs Qr
  (∀ C A, advantage₃ C n Qr A ≤ G.adv (world₃ Γ).env C (G.unapproved 0).voided A) ∧
  (∀ C A, At228.advantage₃ C n Qr A ≤ G'.adv (At228.world₃ Γ).env C (G'.unapproved 0).voided A) ∧
  (∀ w h, G.Protects w.voided false h ↔ w.Born h ∧ G.Fit w h) ∧ (∀ w h, G'.Protects w.voided false h ↔ w.Born h ∧ G'.Fit w h) ∧
  ∀ pub i, 0 < Γ.ρ.T →
    let w : Log (scheme₃ Γ) := ⟨pub, [.step i 0 (.inl (.reshare (holding pub.1) ⟨0, ∅, 0⟩ ())) (.inner .refused, none) []]⟩
    ¬ G.Protects w false (holding pub.1) ∧ G.Protects w.voided false (holding pub.1)
/-- **The bounds of Quantum.Unforgeable.** -/
def Unforgeable : Prop := Stacked fun Γ n Qr C U j _ _ ν 𝒜 q d h M =>
  let B := wholeForger n Qr C U j ν (swapped 𝒜) M; let G := model₃ Γ n.Qa n.Qs Qr
  let strict := G.adv (world₃ Γ).env C (G.unapproved 0).voided (𝒜.plays ν)
  strict ≤ wholeBound n Qr q d h M Γ.ρ.N Γ.ρ.m (keyOnly (shownDeal U) B) ∧ strict ≤ wholeBound n Qr q d h M Γ.ρ.N Γ.ρ.m (hardness U B)
/-- **The bounds of At228.Quantum.Unforgeable.** -/
def UnforgeableAt228 : Prop := At228.Quantum.Stacked fun Γ n Qr C U j _ _ ν 𝒜 q d h M =>
  let B := At228.Quantum.wholeForger n Qr C U j ν (swapped 𝒜) M; let G := At228.model₃ Γ n.Qa n.Qs Qr
  let strict := G.adv (At228.world₃ Γ).env C (G.unapproved 0).voided (𝒜.plays ν)
  strict ≤ At228.Quantum.wholeBound n Qr q d h M Γ.ρ.N Γ.ρ.m (keyOnly (shownDeal U) B) ∧
    strict ≤ At228.Quantum.wholeBound n Qr q d h M Γ.ρ.N Γ.ρ.m (hardness U B)
end Glaze.Game.Quantum.Refused
