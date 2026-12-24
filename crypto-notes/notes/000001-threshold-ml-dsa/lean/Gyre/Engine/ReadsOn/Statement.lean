import Gyre.Engine.Statement.Game
import Fips204.ReadsOn.Statement
/-! # Gyre's engine where the last verifier reads on

The parties read SampleInBall on 256 bytes of `X.out` and go on with a lighter challenge if these run out.
The verifier of the forged signature reads on (`Fips204/ReadsOn`). -/
noncomputable section
namespace Gyre.Engine.ReadsOn
open Common Gyre.Circuit Finset _root_.ReadsOn
open scoped BigOperators
variable {p : Setup} (H H' : Bytes → Out) (E : Rho → Mat) (NG N : ℕ) (𝒜 : Adversary p)

/-- The run of `Engine.game` up to its last test. -/
def run : (World.plain H E).Prog ((Name p × Bytes × Sig) × State p × Unit) := play gyre H E (fun _ _ _ _ _ _ v z => pure (v, z)) () 𝒜
/-- The chance of a forgery where the parties use H and the last test uses H'. -/
def wins : ℝ := (World.plain H E).Pr do
  let ((name, m, σ), s, _) ← run H E 𝒜
  pure ((← accepts (fun x => pure (H' x)) 55 (.of (name.rho, E name.rho) name.t) m σ) ∧ (∃ i, (s.stored i name).isSome) ∧
    ¬ s.Excused name m ∧ s.born.length ≤ NG ∧ (s.first.map (·.2.2)).sum ≤ N)
/-- The chance that key, message and signature at the end of the run meet C. -/
def ends (C : PK × Bytes × Sig → Prop) : ℝ := (World.plain H E).Pr do
  let ((name, m, σ), _) ← run H E 𝒜
  pure (C (.of (name.rho, E name.rho) name.t, m, σ))
/-- The chance that the run ends with a signature whose commitment hash has a short answer. -/
def finds : ℝ := ends H E 𝒜 fun o => RunsOut H o.2.2.ct
def Step : Prop := ∀ (p : Setup) E NG N (𝒜 : Adversary p),
  (∀ H, wins H H E NG N 𝒜 = (World.plain H E).Pr (game gyre H E NG N 𝒜)) ∧
  ∀ X : Fips204.Xof, wins X.out (whole X) E NG N 𝒜 ≤ wins X.out X.out E NG N 𝒜 + finds X.out E 𝒜
/-- The bound of `Engine.Unforgeable`. -/
def Lead : Prop := ∀ (p : Setup) (X : Fips204.Xof) E (𝒜 : Adversary p) (NG N qG a L : ℕ), p.Ok → Bounded 𝒜 qG a → 6 ≤ L →
  let H := X.out; let W := World.plain H E
  wins H (whole X) E NG N 𝒜 ≤ ∑ g ∈ range NG, (W.euf65 true L (Online.toStock W L (toOnline H E g N 𝒜)) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (toOnline H E g N 𝒜) τ)) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299) + (qG + p.N * a) * luck p + finds H E 𝒜
/-- The last test reads H' alone: a run is won only if its output passes the games' verifier at H'. The term is 0 if no string of 48 bytes has a short answer. -/
def Pins : Prop := ∀ (p : Setup) H E NG N (𝒜 : Adversary p),
  (∀ H', wins H H' E NG N 𝒜 ≤ ends H E 𝒜 fun o => fixed H' (accepts call 55 o.1 o.2.1 o.2.2) = PMF.pure True) ∧
  ((∀ x, ¬ RunsOut H x) → finds H E 𝒜 = 0)
end Gyre.Engine.ReadsOn
