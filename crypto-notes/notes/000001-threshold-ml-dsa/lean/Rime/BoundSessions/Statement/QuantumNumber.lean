import Rime.BoundSessions.Proof.Bound.Statement.Small
import Rime.BoundSessions.Statement.Inner
/-! # Bound sessions: a number against quantum adversaries, in the inner game

The number of QuantumNumber in Rime/Statement/Further.lean, for this option: typed oracles, one run of the party h,
identity keys in the game with named rnd, and SelfTargetMSIS as the end. The caps count queries and no work on
lattices, so δ is to be chosen for the work on the key, ML-KEM-1024 and the identity keys. Against one bound on all
advantages the number loses 34 bits. -/
namespace Rime.BoundSessions.Recorded
export Rime.Recorded (Released)
end Rime.BoundSessions.Recorded
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Capped Fit Full HardBox)
end Rime.BoundSessions.Bound
noncomputable section
namespace Rime.BoundSessions.Bound
open Classical Finset Shared.Games Common Rime.BoundSessions.Keygen
open Rime.Bound (Fit Capped HardBox)
open Rime.BoundSessions.Bound (Foe Keeps HardKey)
/-- Each advantage in the terms is at most δ in a lattice problem under the key, and otherwise at most ε. -/
def HardMasked {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (c : Win) (A : Attacker (Sg ρ W))
    (ε δ : ℝ) : Prop := HardKey _ c C' ld A ε δ ∧ ∀ r < W.qG, HardBox (Core.Many.frame ρ W 480) (c = .weak)
  ((Core.Many.toIdeal C').run ((Share.toSums C').run ((loosen ρ W).run ((toDealt _ C' ld r).run A)))) δ
/-- With one run of the party h and the caps on counts and calls, each of the three wins has probability at most 32 δ, if
the lattice advantages under the key are at most δ for a δ of at least 2^-73, the others, ML-KEM-1024 and the identity keys
among them, at most δ / 2^29, and p_pass is at least 1/2. -/
def Sized : Prop := ∀ δ : ℝ, 1 / 2 ^ 73 ≤ δ → ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) ld (A : Foe (Sg ρ W))
  q d h N, Fit C' ld → Capped W → Keeps A q d h N → 1 / 2 ≤ Core.passRate (Masked.setting ρ W) →
  ∀ c, HardMasked C' ld c A.shadow (δ / 2 ^ 29) δ →
    (game _ c).chance A.shadow ≤ 32 * δ ∧ (c = .released → (Recorded.game _ Recorded.Released).chance A.shadow ≤ 32 * δ)
/-- At 2 of 3 with one corrupt party, an adversary that makes no call and sends no message meets all premises. -/
def Idle : Prop := ∃ ρ ∈ rows, ρ.t = 2 ∧ ρ.n = 3 ∧ ∃ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n)
  (A : Foe (Sg ρ W)), #W.C = 1 ∧ Fit C' ld ∧ Full W ∧ Keeps A (2 ^ 120) (2 ^ 30) (2 ^ 90) (2 ^ 93) ∧
  Core.passRate (Masked.setting ρ W) = 1 ∧ ∀ c, HardMasked C' ld c A.shadow 0 0
end Rime.BoundSessions.Bound
