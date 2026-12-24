import Flurry.Statement.Leak
/-! # One sample of the copy serves

The reduction of `Flurry.Statement.Leak` keeps the distribution of its copy of the secret, which no machine can store. This file
writes the sampler that keeps one real vector `V` in its place, as the probability with which a player accepts beside it.
`OneSample` says that the two accept with the same probability, in exact arithmetic and for classical players. The sampler is
a formula and no program. `Grid` writes it as a program that draws integers, and `GridGame` runs that around a quantum adversary. -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function MeasureTheory ProbabilityTheory Matrix Ladder
open scoped ENNReal
variable (M : Machine)

/-- The probability that a player accepts when hints come from `V` alone. `T` is the table of `H`, `b` the precision that is
left, and `V` is distributed as `b s` plus Gaussian noise of covariance `b`. A hint draws `u`, which is then distributed as
`c s` plus noise of variance `v`, rounds it at width `2 √k`, and takes its part out of `V` and `b`. -/
def bridged : Beside (fun _ : Ask => Option Pair) Prop → (Bytes → Option Out) → Precision → Copy → ℝ≥0∞
  | .ret a, _, _, _ => if a then 1 else 0
  | .draw p k, T, b, V => mean p fun x => bridged (k x) T b V
  | .ask (.inl y) k, T, b, V => match T y with
    | some o => bridged (k o) T b V
    | none => mean (unif Out) fun o => bridged (k o) (update T y (some o)) b V
  | .ask (.inr x) k, T, b, V => if M.Takes x b then
      let C := times₂ x.c; let v := M.noise x
      ∫⁻ u, mean (around (fun _ => 2 * √x.k) u) (fun z =>
          bridged (k (some z)) T (M.less x b) (V - WithLp.toLp 2 ((Cᵀ * diagonal v⁻¹) *ᵥ u)))
        ∂multivariateGaussian (WithLp.toLp 2 ((C * b⁻¹) *ᵥ V)) (diagonal v - C * b⁻¹ * Cᵀ)
    else bridged (k none) T b V
/-- The start, at the fraction `f`: it draws `j` around `f` at widths `√(π² - a²)`, shows `b + A j₁ + j₂`, and starts from the copy
`(j - f)/a²`. -/
def Machine.lift (D : Hinted Prop) (A : Mat) (f : Vec 5 ℝ × Vec 6 ℝ) (b : Vec 6 Fq) : ℝ≥0∞ :=
  let a := perBlock M.a1 M.a2; let π := perBlock M.π1 M.π2; let f := Sum.elim f.1 f.2
  mean (around (fun i => √(π i ^ 2 - a i ^ 2)) f) fun j => bridged M (D A (b + image A j)) (fun _ => none) M.first
    (WithLp.toLp 2 fun i => (Sum.elim j.1 j.2 i - f i) / a i ^ 2)
/-- **One sample serves.** The sampler draws the continuous Gaussian `e`, widens the sample `b` by the rest `ν`, and runs `lift`. -/
def OneSample : Prop := ∀ M : Machine, M.Fits → ∀ (D : Hinted Prop) a b, World.rom.Pr (M.toMlwe D a b) =
  (∫⁻ e, mean (M.rest e) fun ν => M.lift D a.2 (fracPart e) (b + image a.2 ν) ∂(normal 5 M.a1).prod (normal 6 M.a2)).toReal
end Flurry
