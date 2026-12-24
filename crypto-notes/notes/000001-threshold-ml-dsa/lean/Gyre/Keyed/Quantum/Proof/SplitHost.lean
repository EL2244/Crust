import Gyre.Keyed.Quantum.Proof.SplitRoute
import Gyre.Keyed.Quantum.Proof.Lazy
/-! # The real parties on one table, with a list of their digests, and the parts of Splits -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Function Prog Finset
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α : Type}

abbrev Real (p : Setup) (π : Primitives) := State p π × Book p.N π × Log p π
def Real.start : Real p π := (⟨∅, none, [], [], [], [], false⟩, .empty, [])
variable (z : Seeds p.N π) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- Honest code over the ideal service and one table. -/
def within (c : Code p π α) (b : Book p.N π) (l : Log p π) : Prog (In p π) In.Out ((α × Log p π) × Book p.N π) := (logged c l).serve (fun
  | .inl x, b => service p.C True True z x b
  | .inr x, b => (·, b) <$> call x) b
def realHost : (x : In p π ⊕ Move p π) → Real p π → Prog (In p π) In.Out (Two In.Out (fun _ => Sent p π) x × Real p π)
  | .inl (.nonce ..), u => pure (0, u)
  | .inl x, u => (·, u) <$> call x
  | .inr mv, u => (fun y => (y.1.1.1, y.1.1.2, y.2, y.1.2)) <$> within z (drive enc mat Γ H E z.public mv u.1) u.2.1 u.2.2
def realAt (𝒜 : Adversary p π) (φ : (Digest × Bytes × Sig) × Real p π → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lazy In.law ((𝒜 z.public).serve (realHost z enc mat Γ H E) .start) fun _ => none) φ
def RealWins (NG N : ℕ) (y : (Digest × Bytes × Sig) × Real p π) : Prop := y.2.1.forged ∨
  ∃ k ∈ y.2.1.disk.find? (·.name = y.1.1), Valid H (k.rho, E k.rho) k.t y.1.2.1 y.1.2.2 ∧
    #p.C + #{j | (j, (k.rho, k.t), y.1.2.1) ∈ y.2.1.approved} < p.T ∧ y.2.1.born.length ≤ NG ∧ (y.2.1.first.map (·.2.2.2)).sum ≤ N
/-- The client on the ideal service is this run. -/
def Unfolds : Prop := ∀ (p : Setup) (π : Primitives) enc mat Γ H E (𝒜 : Adversary p π) NG N, chance p.C True (client enc mat Γ H E NG N 𝒜) =
  (mean (Env.closed.law (seeds (n := p.N) π)) fun z => realAt z enc mat Γ H E 𝒜 fun y => Common.ind (RealWins H E NG N y)).toReal
/-- A clash is a collision among the looks of a relay that serves `G x - G x₀`. -/
def Collides : Prop := ∀ (p : Setup) (π : Primitives) (z : Seeds p.N π) enc mat Γ H E (𝒜 : Adversary p π) (a : ℕ) (e : ℝ), 0 ≤ e →
  Law.Calls Sum.isRight (𝒜 z.public) a → Collide.Resists Sum.isLeft (𝒜 z.public) 2 (2 * busy p * a) (1 / 2 ^ 512) e →
  (realAt z enc mat Γ H E 𝒜 fun y => Common.ind (Clash y.2.2.2)) ≤ .ofReal e
end Gyre.Keyed.Typed.Lifted
