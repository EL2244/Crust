import Ml87.Glaze.SetCounts.Statement.Key
import Ml87.Glaze.SetCounts.Statement.Slots
import Ml87.Glaze.Centred.Game.Statement.Continuous
-- A copy of `Glaze.SetCounts.Statement.Embed` at the constants of ML-DSA-87.
/-! # Glaze with a count for each signer set: the embedding beside the copy `V`

Lemma 5 of proofs/glaze-set-counts.md, which is Lemma 3 of proofs/glaze-group-keys.md for a game that also reads `V`, normal with mean `Π₀ s*` and covariance `Π₀`. `Copies` is
the step on errors, for each number
of polynomials and so for both formats. `Embeds` is the lemma on ML-DSA-87.

**The problem.** MLWE with continuous errors is that of `Centred/Game/Statement/Continuous`: it tells `A x + e` from `u + e` modulo `q` for uniform integer vectors `x` and `u`. The deviations are the widths of the key,
1.0 and 0.663 on ML-DSA-87 by Table 4 of proofs/glaze-group-keys.md. They lie below the 1.41 of a key of the standard, so category 5 is not reached. It is an
assumption of its own, and not the instance of ML-DSA-87. Since a game reads the real vector `V`, a test is here its chance of acceptance, as a function of the
real
samples. `Ties` shows that the tests of `Centred/Game/Statement/Continuous` keep their advantage in this form.
**The model.** The proof of Lemma 3 in proofs/glaze-group-keys.md rounds from the fraction of a sample and adds the integer part back. The reduction here rounds
from the sample itself, which gives the same values. A game gets all known values of a
deal, among which are offsets and residues.
**Limits.** The key is dealt, and all draws are exact. The reduction is a formula over exact reals and no program, and neither its work nor its precision is counted. -/
set_option maxRecDepth 2000
noncomputable section
namespace SetCounts
open Common Finset Classical Real MeasureTheory ProbabilityTheory Function
open JointTest (RealPair parts)
open Glaze.Game (noisy cancelling continuousMlwe)
open scoped ENNReal
variable {n r : ℕ} [Fact r.Prime] {κ : Key n} (U : Finset κ.Party) (P : Vec n ℝ)

/-- **The budget (2′)** at each place, for the diagonal `P` of `Π₀`. -/
def Budget : Prop := ∀ k, 0 < P k ∧ precision U 4 k + P k ≤ 1 / κ.ρ k ^ 2 ∧ 0 < κ.ρ k
/-- The law of `V`, as in `Frame.copy`, and `Λ_emb`. -/
def copyOf (s : Vec n ℤ) : Measure (Space n) := multivariateGaussian (onto (.diagonal P) (WithLp.toLp 2 fun i => s i)) (.diagonal P)
def loss (κ : Key n) : ℝ := 256 * n * (κ.inner + 2 * κ.m) * iota
/-- A chance that reads the known values, an integer vector and the copy. -/
abbrev Reader (κ : Key n) (r : ℕ) := Deal κ r → Vec n ℤ → Space n → ℝ≥0∞
/-- The mean on a deal: the known values, `s*` and `V`. -/
def onDeal (Φ : Reader κ r) : ℝ≥0∞ := mean (deal κ r) fun d => ∫⁻ V, Φ (known U d) (d.hidden U) V ∂copyOf P (d.hidden U)

/-! ## The reduction -/
/-- The variances `V'_k` at a place, with `V'₀ = 1/Π₀`, and `σ'² = 1/∑ V'_k⁻¹`. -/
def spread (k : Fin (n * 256)) : Option (Inner U) → ℝ := fun x => x.elim (P k)⁻¹ fun x => (κ.steps #x.1.set k - 4) / 1024
def pooled (k : Fin (n * 256)) : ℝ := (precision U 4 k + P k)⁻¹
/-- The real draws: at each place a normal value of variance `σ'² - ρ²`, and normal values of the variances `V'_k`. -/
def reals : Measure (Fin (n * 256) → ℝ × (Option (Inner U) → ℝ)) :=
  .pi fun k => (gaussianReal 0 (pooled U P k - κ.ρ k ^ 2).toNNReal).prod (.pi fun x => gaussianReal 0 (spread U P k x).toNNReal)
/-- The sample `b` with the added noise, plus `u_k`, the value less the weighted mean of all values. -/
def points (b : Vec n ℝ) (ω : Fin (n * 256) → ℝ × (Option (Inner U) → ℝ)) (x : Option (Inner U)) : Vec n ℝ :=
  fun k => b k + (ω k).1 + (ω k).2 x - pooled U P k * ∑ l, (ω k).2 l / spread U P k l
/-- From the rounded copies `c`: uniform residues `v`, an integer vector `s` of variance `8 m` around `∑ (c_i - v_i)/(32 m)`, and the known values. Those that
read no inner copy come from a deal of its own. -/
def opened (r : ℕ) [Fact r.Prime] (c : Inner U → Vec n ℤ) : PMF (Deal κ r × Vec n ℤ) := do
  let v ← indep fun _ : κ.Party => indep fun _ => interval (-16 * κ.m) (32 * κ.m - 1)
  let c' (x : κ.Copy) : Vec n ℤ := if h : Disjoint x.set U then c ⟨x, h⟩ else 0
  let s ← indep fun k => gauss √(8 * κ.m) ((32 * κ.m : ℝ)⁻¹ * (∑ i with i ∉ U, (c' (.own i) k - v i k) : ℤ))
  let d := known U (← deal κ r)
  pure (⟨fun x => if Disjoint x.set U then c' x - 32 • s else d.copy x, fun i => if i ∈ U then d.noise i else v i - c' (.own i) + 32 • s, d.point⟩, s)
/-- The mean on the sample `b`. The points of the inner copies are rounded to the grid at four squared steps. The further point is not rounded, and gives `V =
Π₀ (s - b' - u₀)`, where `b'` is `b` with the added noise. -/
def onSample (Φ : Reader κ r) (b : Vec n ℝ) : ℝ≥0∞ := ∫⁻ ω, mean (indep fun x : Inner U => indep fun k => gauss 2 (32 * points U P b ω (some x) k)) (fun c =>
  mean (opened U r c) fun o => Φ o.1 o.2 (WithLp.toLp 2 fun k => P k * (o.2 k - points U P b ω none k))) ∂reals U P
/-- Normal errors of the widths of the key. -/
def errors (κ : Key n) : Measure (Vec n ℝ) := .pi fun k => gaussianReal 0 ((κ.ρ k : ℝ) ^ 2).toNNReal

/-! ## ML-DSA-87 -/
/-- The fifteen polynomials of a pair, and `[A | I]` on them. -/
def stack {S : Type} (b : Vec 7 S × Vec 8 S) : Vec 15 S := fun i => if h : i.val < 7 * 256 then b.1 ⟨i, h⟩ else b.2 ⟨i - 7 * 256, by omega⟩
def imageOf (A : Mat) (z : Vec 15 ℤ) : Vec 8 Fq := image A (parts z)
/-- A test: its chance of acceptance on the matrices and the real samples. -/
abbrev Test := Glaze.Game.Square × Mat → RealPair → ℝ≥0∞
/-- **MLWE with continuous errors** at the deviations `s`, for such a test. -/
def continuous (s : ℝ × ℝ) (D : Test) : ℝ :=
  let blur (a) (b : Vec 7 Fq × Vec 8 Fq) := ∫⁻ e, D a (noisy b.1 e.1, noisy b.2 e.2) ∂(normal 7 s.1).prod (normal 8 s.2)
  (mean (Common.unif _) fun a => mean (Common.unif _) fun x => blur a (a.1.app x, a.2.app x)).toReal - (mean (Common.unif _) fun a => mean (Common.unif _) (blur a)).toReal
/-- A game: its chance of a win on the known values, the matrix, a vector and the copy. -/
abbrev Game (κ : Key 15) (r : ℕ) := Deal κ r → Mat → Vec 8 Fq → Space 15 → ℝ≥0∞
variable {κ : Key 15} (U : Finset κ.Party) (P : Vec 15 ℝ) (G : Game κ r)
/-- **The reduction.** It gives up if `A₀` is singular, and else plants `A = -A₁ A₀⁻¹`. In the image of `s` the secret of the instance cancels. -/
def embed : Test := fun a b => if Injective a.1.app then onSample U P (fun o s V => G o (cancelling a) (imageOf (cancelling a) s) V) (stack b) else 0
/-- `Adv_cont` of the reduction, the chance on `t* = A s*₁ + s*₂`, and the chance `Pr'` on a uniform vector. -/
def advantage : ℝ := |continuous (κ.width.1, κ.width.2) (embed U P G)|
def onImage : ℝ := (mean (Common.unif Mat) fun A => onDeal U P fun o s V => G o A (imageOf A s) V).toReal
def onUniform : ℝ := (mean (Common.unif Mat) fun A => onDeal U P fun o _ V => mean (Common.unif _) fun t => G o A t V).toReal

/-! ## The claims -/
/-- **The step on errors.** Under (2′), the mean on a deal and the mean on normal errors lie within `e^Λ` of each other. An integer vector that is added to the sample moves `s` alone. -/
def Copies : Prop := EachKey fun {n} κ r _ U => ∀ (P : Vec n ℝ) (Φ : Reader κ r), Budget U P → (∀ o s, Measurable (Φ o s)) →
  let x := ∫⁻ e, onSample U P Φ e ∂errors κ
  (onDeal U P Φ ≤ .ofReal (exp (loss κ)) * x ∧ x ≤ .ofReal (exp (loss κ)) * onDeal U P Φ) ∧ Measurable (onSample U P Φ) ∧
  ∀ (e : Vec n ℝ) (t : Vec n ℤ), onSample U P Φ (fun k => e k + t k) = onSample U P (fun o s => Φ o (s + t)) e
/-- **Lemma 5.** Under (2′), a game on the known values, `t*` and `V` wins with chance at most `(1 + 2⁻¹⁴) e^Λ (Adv_cont + Pr')`. The test of the reduction is measurable and at most 1. -/
def Embeds : Prop := ∀ (κ : Key 15) (r : ℕ) [Fact r.Prime] (U : Finset κ.Party) (P : Vec 15 ℝ) (G : Game κ r), κ.InRange → κ.N < r → #U = κ.T - 1 → κ.first = 7 → Budget U P →
  (∀ o A t, Measurable (G o A t)) → (∀ o A t V, G o A t V ≤ 1) →
  onImage U P G ≤ (1 + 2⁻¹ ^ 14) * exp (loss κ) * (advantage U P G + onUniform U P G) ∧ (∀ a, Measurable (embed U P G a)) ∧ ∀ a b, embed U P G a b ≤ 1
/-- **The tie of the problem.** A test that reads the samples through `read` and then runs a program has the same advantage in both forms. -/
def Ties : Prop := ∀ (X : Type) [Inhabited X] [Countable X] (s : ℝ × ℝ) (read : RealPair → PMF X) (D : Glaze.Game.Square × Mat → X → Common.P Prop), (∀ x, Measurable (read · x)) →
  continuousMlwe s read D = continuous s fun a b => mean (read b) fun x => law (D a x) (fun _ => none) True

end SetCounts
