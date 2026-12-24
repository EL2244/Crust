import Gyre.Records.Quantum.Proof.SplitRoute
import Gyre.Records.Proof.TypedSame
/-! # The real parties on one table, with a list of their digests, and the parts of Splits -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Function Prog Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α : Type}

/-- The state of the parties, with the mark that a newcomer has read vectors of honest givers that disagree. -/
structure Flagged (p : Setup) (π : Primitives) extends State p π where (mark : Prop)
abbrev Real (p : Setup) (π : Primitives) := Flagged p π × Book p.N π × Log p π
def Real.start : Real p π := (⟨⟨[], [], [], [], []⟩, False⟩, .empty, [])
variable (z : Seeds p.N π) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- Honest code over the ideal service and one table. -/
def within (c : Code p π α) (b : Book p.N π) (l : Log p π) : Prog (In p π) In.Out ((α × Log p π) × Book p.N π) := (logged c l).serve (fun
  | .inl x, b => service p.C True True z x b
  | .inr x, b => (·, b) <$> call x) b
def RealWins (NG N : ℕ) (y : Digest × Bytes × Sig) (s : Flagged p π) : Prop :=
  (∃ k ∈ s.disk.find? (·.1.name = y.1), Valid H (k.1.rho, E k.1.rho) k.1.t y.2.1 y.2.2 ∧ k.1.fit ∧
    (∀ x ∈ s.first, x.root = k.1.root → ¬ x.breaks) ∧ ¬ s.Excused k.1.root y.2.1 ∧ s.born.length ≤ NG ∧ (s.first.map (·.count)).sum ≤ N) ∨ s.mark
variable [Inhabited π.kem.EK]
/-- A move of the parties with the mark. -/
def driveM (keys : Public p.N π) (mv : Move p π) (s : Flagged p π) : Code p π (Sent p π × Flagged p π) :=
  (fun y => (y.1, ⟨y.2.1, y.2.2⟩)) <$> Givers.marked enc mat Γ H E keys (.inr mv) (s.toState, s.mark)
theorem driveM_drive (keys : Public p.N π) (mv : Move p π) (s : Flagged p π) :
    (fun y => (y.1, y.2.toState)) <$> driveM enc mat Γ H E keys mv s = drive enc mat Γ H E keys mv s.toState :=
  (Functor.map_map ..).trans (Givers.same p π enc mat Γ H E keys (.inr mv) (s.toState, s.mark))
def realHost : (x : In p π ⊕ Move p π) → Real p π → Prog (In p π) In.Out (Two In.Out (fun _ => Sent p π) x × Real p π)
  | .inl (.nonce ..), u => pure (0, u)
  | .inl x, u => (·, u) <$> call x
  | .inr mv, u => (fun y => (y.1.1.1, y.1.1.2, y.2, y.1.2)) <$> within z (driveM enc mat Γ H E z.public mv u.1) u.2.1 u.2.2
def realAt (𝒜 : Adversary p π) (φ : (Digest × Bytes × Sig) × Real p π → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lazy In.law ((𝒜 z.public).serve (realHost z enc mat Γ H E) .start) fun _ => none) φ
/-- The client on the ideal service is this run. -/
def Unfolds : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] enc mat Γ H E (𝒜 : Adversary p π) NG N,
  chance p.C True (Givers.client enc mat Γ H E NG N 𝒜) =
  (mean (Env.closed.law (seeds (n := p.N) π)) fun z => realAt z enc mat Γ H E 𝒜 fun y => Common.ind (RealWins H E NG N y.1 y.2.1)).toReal
/-- A clash is a collision among the looks of a relay that serves `G x - G x₀`. -/
def Collides : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] (z : Seeds p.N π) enc mat Γ H E (𝒜 : Adversary p π) (a : ℕ) (e : ℝ), 0 ≤ e →
  Law.Calls Sum.isRight (𝒜 z.public) a → Collide.Resists Sum.isLeft (𝒜 z.public) 2 (2 * busy p * a) (1 / 2 ^ 512) e →
  (realAt z enc mat Γ H E 𝒜 fun y => Common.ind (Clash y.2.2.2)) ≤ .ofReal e
end Gyre.Records.Typed.Lifted
