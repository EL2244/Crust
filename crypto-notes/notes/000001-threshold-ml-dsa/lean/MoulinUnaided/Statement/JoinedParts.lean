import MoulinUnaided.Statement.JoinedReal
import MoulinUnaided.Statement.EngineParts
/-! # The real engine under the scheme, with calls of `G` for one part

The first claim of `JoinedReal`, for an adversary that may call `G` for one part as in `EngineParts`. All solvers and the reduction to
the scheme run the compiler by parts. The adversary still names the pad of the key step, and no claim here counts the calls of
`reduceParts`. `JoinedWhole` adds the real pad, that count and the form as one protocol on real messages in the later rounds. -/
noncomputable section
namespace MoulinUnaided.JoinedReal
open Common Common.Threshold Moulin MoulinUnaided.Joined
open EngineWire (Limits naming compileParts)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} (L : Limits) (n : ℕ)
  (A : EngineWire.Asker (rest Q Z C R).face Γ (Forgery τ))

def totalParts (m q : ℕ) (x : ℝ) : ℝ := let ν := naming L (Z.setup C R); let B := compileParts L A
  Engine.Shared.trapdoorTerms ν (rules n) (drawn Q Z C R) B + Engine.soundnessError n +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (drawn Q Z C R) B + x) +
    EngineWire.costParts (rules n) L (after Q Z C R) A m q
def reduceParts : Adversary (scheme Q) (Forgery τ) := translate Q (Z := Z) (C := C) (R := R)
  ((Engine.Shared.simulator (F := (rest Q Z C R).face) (naming L (Z.setup C R)) (rules n)).run (compileParts L A))
/-- **A forger on the real engine is a forger against the scheme**, with solvers that draw one part for such a call. -/
def ToSchemeByParts : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (Γ : EngineWire.Suite (Z.setup C R)) L n
  (A : EngineWire.Asker (rest Q Z C R).face Γ (Forgery τ)) m q, Z.Ok C → EngineWire.Asks A m q →
  EngineWire.chanceParts (rules n) L (after Q Z C R) A ≤ totalParts L n A m q (MoulinUnaided.forgery Q C (reduceParts L n A))
end MoulinUnaided.JoinedReal
