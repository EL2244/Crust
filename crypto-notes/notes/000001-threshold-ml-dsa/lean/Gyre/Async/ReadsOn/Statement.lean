import Gyre.Async.Statement
import Fips204.ReadsOn.Statement
/-! # Gyre on a log where the last verifier reads on

The parties read SampleInBall on 256 bytes of `X.out` and go on with a lighter challenge if these run out.
The verifier of the forged signature reads on (`Fips204/ReadsOn`). It is the model's copy of the games' verifier. `Pins` ties it to
that verifier, and `Challenge` ties its SampleInBall to the standard's. -/
open Gyre.Async.Approval Gyre.Async.Game Gyre.Async.Ordinary Common Common.Coin
noncomputable section
namespace Gyre.Async.ReadsOn
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Join Gyre.Async.Digests Gyre.Async.Circuit Gyre.Async.Claim Classical
open _root_.ReadsOn (whole RunsOut)
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] (p : Game.Setup L) (H H' : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat)
  (S : Game.Inputs L) (𝒜 : Adv L)

/-- The run of `Approval.fails` and `Strong.real`, with the event `last` at its end. -/
def run (last : Public → Ctx Fq (V L) ℕ → State ℕ (V L) → Forgery → Prop) : Coin.P Bool := do
  let u : Public := (← Coin.unif Com, ← Coin.unif (Omega → Game.Rho), Ex)
  let τ := plain (inField sidOf (table S.1.1 (← Coin.unif (S.1.1 → V L))))
  let υ := inField (·.s) (table S.1.2.1 (← Coin.unif (S.1.2.1 → V L)))
  let ς := bytes S.1.2.2 (← Coin.unif (S.1.2.2 → Fin (2 ^ 256))); let π := table S.2 (← Coin.unif (S.2 → V L))
  let c := p.game u H τ υ π
  let (f, σ) ← (𝒜 u).serve (fun x σ => pure (reply p H τ υ ς (c.step .none) x σ)) .init
  pure (decide (last u c σ f))
/-- The chance of this event. -/
def chance (last : Public → Ctx Fq (V L) ℕ → State ℕ (V L) → Forgery → Prop) : ℝ := Coin.Pr (run p H Ex S 𝒜 last)
/-- A forgery on a message that approvals do not back. The parties use H and the verifier uses H'. -/
def wins : ℝ := chance p H Ex S 𝒜 fun u c σ f => ∃ y ∈ p.keysIn u c σ,
  Arith.verify (fun x => pure (H' x)) y.1.rho y.1.A y.1.t f = pure true ∧ Circuit.hints f.h ≤ 55 ∧ ¬ Backed p u c σ y.1 f.msg
/-- A signature that the verifier accepts at H' and that the parties, which use H, did not give. -/
def winsStrong : ℝ := chance p H Ex S 𝒜 fun u c σ f => ∃ y ∈ p.keysIn u c σ,
  PrH H' (Circuit.verify y.1.rho y.1.A y.1.t f) = 1 ∧ ¬ Strong.Gave p u H c σ y.1 f
/-- The chance that the run ends with a signature whose commitment hash has a short answer. -/
def finds : ℝ := chance p H Ex S 𝒜 fun _ _ _ f => RunsOut H f.ct
variable (L)
def Step : Prop := ∀ (p : Game.Setup L) Ex S (𝒜 : Adv L),
  (∀ H, wins p H H Ex S 𝒜 = Coin.Pr (fails p H Ex S 𝒜 (Backed p)) ∧ winsStrong p H H Ex S 𝒜 = Coin.Pr (Strong.real p H Ex S 𝒜)) ∧
  ∀ X : Fips204.Xof, wins p X.out (whole X) Ex S 𝒜 ≤ wins p X.out X.out Ex S 𝒜 + finds p X.out Ex S 𝒜 ∧
    winsStrong p X.out (whole X) Ex S 𝒜 ≤ winsStrong p X.out X.out Ex S 𝒜 + finds p X.out Ex S 𝒜
/-- The two bounds of `Claim.Unforgeable`. -/
def Lead : Prop := ∀ (p : Game.Setup L) (X : Fips204.Xof) Ex (𝒜 : Adversary L) (e n a passes : ℕ), Premises p 𝒜 e n a → 6 ≤ passes →
  let H := X.out
  let small : ℝ := luck e n a + 1 / 2 ^ 137
  let ℬ := wrap p (seeded 𝒜)
  ∀ᶠ S in Filter.atTop,
    wins p H (whole X) Ex S (seeded 𝒜) ≤ terms p H Ex (p.sim H S ℬ) passes
           + ∑ j ∈ Finset.range p.NC, hides H (toHide Ex (p.sim H S ℬ) forged j) + small + finds p H Ex S (seeded 𝒜) ∧
    winsStrong p H (whole X) Ex S (seeded 𝒜) ≤ Strong.terms p H Ex (p.sim H S ℬ) passes
           + ∑ j ∈ Finset.range p.NC, hides H (toHide Ex (Strong.marker p H S ℬ) Strong.marked j) + small + finds p H Ex S (seeded 𝒜)
/-- The last test reads H' alone: a run is won only if its output passes the games' verifier at H'. The term is 0 if no string of 48 bytes has a short answer. -/
def Pins : Prop := ∀ (p : Game.Setup L) H Ex S (𝒜 : Adv L),
  (∀ H', let x := chance p H Ex S 𝒜 fun u c σ f => ∃ y ∈ p.keysIn u c σ,
      Common.fixed H' (accepts Common.call 55 ⟨y.1.rho, y.1.A, Common.high y.1.t⟩ f.msg ⟨f.ct, f.z, f.h⟩) = PMF.pure True;
    wins p H H' Ex S 𝒜 ≤ x ∧ winsStrong p H H' Ex S 𝒜 ≤ x) ∧
  ((∀ y, ¬ RunsOut H y) → finds p H Ex S 𝒜 = 0)
end Gyre.Async.ReadsOn
