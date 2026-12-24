import Common.Hops.Gains
import Quantum.Statement.Rules
/-! # Collision bound with classical calls counted apart

This module states a bound on how well an adversary finds two inputs whose hash outputs (marks) collide when it
queries the hash oracles both in superposition and classically. The adversary makes `c` calls in superposition over
`δ` layers and `n` classical calls at any depth. The calls that the game itself makes are counted among the classical
calls. Classical calls add in squares in the bound. A routine of depth `i` costs `2 i - 1` calls and layers. The
module also fixes the counts of hash calls. It states no figure for the bound at those
counts. It counts neither gates nor time. -/
noncomputable section
namespace Quantum
open Classical Common
def apart (c δ n γ : ℝ) : ℝ :=
  let a := 2 * √(2 * δ * c * (c + n) * γ); let b := √(n * (c + n) * γ)
  (a + √(3 * b ^ 2 + 6 * a * b)) ^ 2
def ApartRule : Prop := ∀ α, Each α fun o p j q d h => ∀ (k n : ℕ) (γ : ℝ), 0 ≤ γ → let i := max (2 * j * k - 1) 0
  Collide.Resists o p k n γ (apart (i * q) (i * d) (n + k * h) γ)
end Quantum
namespace Shared.Gauss
open Common
def joint (q d h : ℕ) : Gains := { Gains.quantum q d h with
  collide := fun k n μ => let i : ℝ := max (2 * k - 1) 0; Quantum.apart (i * q) (i * d) (n + k * h) μ }
def Joint : Prop := ∀ (I Q α : Type) (R : Q → Type) (o : Q → Bool) (A : Quantum.Attacker I Q R α) q d h,
  A.Caps o 1 q d h → (joint q d h).Bounds o A.shadow
/-- Bounds the hash calls of the adversary: at most 2^180 quantum calls `q`, made in at most 2^32 layers `d`, and at most
2^180 classical calls `h`. -/
def Tabled (q d h : ℕ) : Prop := q ≤ 2 ^ 180 ∧ d ≤ 2 ^ 32 ∧ h ≤ 2 ^ 180
end Shared.Gauss
