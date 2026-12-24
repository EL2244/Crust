import Glaze.Game.Statement.Heavy
import Glaze.Game.Proof.Figures.HonestGrid
import Glaze.Game.Proof.Figures.Covered
import Pingo.Scores.Proof.Twist.Join
/-! # The parts of the proof on heavy draws -/
noncomputable section
namespace Glaze.Game.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace

/-- `m` times the masses of `s` lie under the weights `p`, and miss at most `m η` of them. -/
def Under {α : Type} (s : PMF (Option α)) (m : ℝ≥0∞) (p : α → ℝ≥0∞) (η : ℝ≥0∞) : Prop :=
  (∀ a, m * s (some a) ≤ p a) ∧ ∑' a, p a ≤ m * (∑' a, s (some a) + η)

/-! ## The opened sum -/
def Leans : Prop := ∀ ρ ∈ rows, ∀ s : ℝ, |s| ≤ 100 →
  Under (leaning ρ s) (leaningMass ρ s) (fun n => Prem.freeMass ρ.B (chiLaw 257) n * Qty.Honest.weigh s n) (2⁻¹ ^ 215)
def Outside : Prop := ∀ (ρ : Row) (h : ℕ), 1 ≤ h → Under (outside ρ h) (h * 2⁻¹ ^ 77) (beyond ρ h) 0

/-! ## The reals behind normal values -/
/-- The two reals behind each pair. -/
def reals (g : Normals) : Twist.Reals := fun j =>
  let x := g ⟨2 * j, by omega⟩; let y := g ⟨2 * j + 1, by omega⟩
  (exp (-(x ^ 2 + y ^ 2) / 2), Int.fract (Complex.arg ⟨x, y⟩ / (2 * π)))
theorem words_eq (g : Normals) : words g = Twist.words (reals g) := rfl
/-- The values that vector `t` reads are replaced by those of `x`. -/
def fill (t : Fin 257) (x : Vec 257) (g : Normals) : Normals := fun k => if h : t.val + k < 257 then x ⟨t + k, h⟩ else g k
/-- The part of `z` from place `t` on. -/
def tailOf (t : Fin 257) (z : Vec 257) : Vec 257 := WithLp.toLp 2 fun i => if t ≤ i then z i else 0
theorem aimed_eq (a z : Vec 257) (t : Fin 257) (g : Normals) : aimed a z t g =
    if tailOf t a = 0 then g else fill t (‖placed t g‖ • toward (tailOf t z) (a t / ‖tailOf t a‖) (placed t g)) g := rfl
/-- Factor `t` of the exact rotation. -/
def factorOf (t : Fin 257) (g : Normals) : Vec 257 ≃ₗᵢ[ℝ] Vec 257 := Twist.factor t (reals g)
/-- All vectors, turned. -/
def allAimed (a z : Vec 257) (g : Fin 257 → Normals) (t : Fin 257) : Normals := aimed a (peeled a z g t) t (g t)
theorem extended_eq (a z : Vec 257) (g : Fin 257 → Normals) : extended a z g = fun t => words (allAimed a z g t) := rfl
/-- The chance that both rules keep all vectors. -/
def stay : ℝ≥0∞ := Measure.pi long {g | Stays fun t => words (g t)}

structure Behind : Prop where
  meas : Measurable reals
  ideal : ∀ t g, Twist.ideal t (reals g) = placed t g
  prob : ∀ t, IsProbabilityMeasure (long t)
  ae : ∀ t, ∀ᵐ g ∂long t, Twist.InUnit (reals g) ∧ placed t g ≠ 0
  /-- A map that fixes the places below `t` keeps the distribution. -/
  turn : ∀ (t : Fin 257) (Q : Vec 257 ≃ₗᵢ[ℝ] Vec 257), Twist.Fixes t Q →
    MeasurePreserving (fun g => fill t (Q (placed t g)) g) (long t) (long t)
  step : ∀ t, Twist.Step t (long t) (factorOf t)
/-- The kept words have the distribution of a toss. -/
def Flat : Prop := .ofReal 0.9999 ≤ stay ∧ stay ≤ 1 ∧
  ∀ ω : Rotation.spec.Word, Measure.pi long {g | (fun t => words (g t)) = ω ∧ Stays ω} = stay * Rotation.spec.law ω

/-! ## Directions -/
/-- A uniform direction, from its cosine with `k`. -/
def Toward : Prop := Measurable (fun p : Vec 257 × ℝ × Vec 257 => toward p.1 p.2.1 p.2.2) ∧ ∀ k : Vec 257, k ≠ 0 →
  ((projLaw 256 1).prod (stdGaussian (Vec 257))).map (fun p => (p.1, toward k p.1 p.2)) =
    (sphereLaw 257).map fun y => (⟪direction k, y⟫, y)
/-- One vector, given the image under its factor. -/
def OneStep : Prop := ∀ (t : Fin 257) (a : Vec 257) (ν : Measure (Vec 257)) [IsProbabilityMeasure ν], Twist.Invariant (t + 1) ν →
  (∀ᵐ y ∂ν, ‖y‖ = ‖a‖ ∧ ∀ i ≤ t, y i = a i) →
  (((((long t).prod ν).map fun p => factorOf t p.1 p.2)).prod (long t)).map (fun p => (aimed a p.1 t p.2, p.1)) =
    ((long t).prod ν).map fun p => (p.1, factorOf t p.1 p.2)
/-- All vectors, given the image of `a` under the exact rotation. -/
def Extends : Prop := ∀ a : Vec 257, Measurable (fun p : Vec 257 × (Fin 257 → Normals) => allAimed a p.1 p.2) ∧
  ((sphereLaw 257).prod (Measure.pi long)).map (fun p => (allAimed a (‖a‖ • p.1) p.2, ‖a‖ • p.1)) =
    (Measure.pi long).map fun g => (g, Twist.rot (fun t => reals (g t)) a)

/-! ## One cheater -/
/-- On all kept words the computed matrix lies near the exact rotation. -/
def Close : Prop := ∀ ω : Fin 257 → Twist.Reals, (∀ t, Twist.InUnit (ω t) ∧ ω t ∈ Twist.keptSet t) → ∀ v,
  ‖Rotation.spec.mean (Twist.stream ω) v - Twist.rot ω v‖ ≤ 2.2 / 10 ^ 3 * ‖v‖
/-- The bound at the inner product `ξ`. -/
def boundAt (ρ : Row) (σ : ℤ) (x : Entry) (j : ZMod 32 × ZMod 32) (ξ : ℝ) : ℝ :=
  let s := shell (x.j + j.1) (x.j' + j.2)
  excess (lowEnd s / 2 ^ 10) (highEnd s / 2 ^ 10) ξ + 0.0037 + ρ.B / 11 - σ * ρ.B ^ 2 / 2
theorem bound_eq (ρ c σ x y) : bound ρ c σ x y = boundAt ρ σ x y.1 (‖padded ρ c σ x‖ * ‖dir x‖ * y.2) := rfl
/-- What the toss does not change in the range of an entry. -/
def Sized (ρ : Row) (c : Chal) (x : Entry) : Prop := ∑ t, x.a t ^ 2 ≤ 4101 ^ 2 ∧ 0 ≤ x.room ρ c
/-- The roundings rarely take the score past the bound. -/
def Slips : Prop := ∀ ρ ∈ rows, ∀ c (σ : ℤ) (t : ℝ) x, σ = 1 ∨ σ = -1 → 0 ≤ t → t ≤ 100 → Sized ρ c x →
  ∀ (ω : Rotation.spec.Word) (j : ZMod 32 × ZMod 32) (ξ : ℝ),
  |⟪padded ρ c σ x, Rotation.spec.mean ω (dir x)⟫ - ξ| ≤ 2.2 / 10 ^ 3 * (‖padded ρ c σ x‖ * ‖dir x‖) →
  mean (Common.unif (Fin 257 → Fin 257 → Fin (2 ^ 26)))
    (fun k => .ofReal (exp (t * (utmost ρ c σ x ⟨ω, k, j.1, j.2⟩ * unit - boundAt ρ σ x j ξ))) - 1) ≤ 2⁻¹ ^ 215
def Turns : Prop := ∀ ρ ∈ rows, ∀ c (σ : ℤ) (t : ℝ) x, σ = 1 ∨ σ = -1 → 0 ≤ t → t ≤ 100 → Sized ρ c x →
  Under (turned ρ c σ t x) (turnedMass ρ c σ t x / stay)
    (fun w => Rotation.spec.twist w * Qty.Honest.weigh t (utmost ρ c σ x w)) (2⁻¹ ^ 215)

/-! ## The masses of the proposals -/
def Masses : Prop := ∀ ρ ∈ rows, (tilt ρ : ℝ) ≤ 100 ∧ ∀ (C : Finset (Party ρ)) h e c, 1 ≤ h → h ≤ ρ.m → h + #C = ρ.T →
  (∀ l ∈ C, ∃ x ∈ e l, Sized ρ c x) →
  (∀ j, ∑' y, pointMass (proposal ρ h j).I ((proposal ρ h j).σ * (proposal ρ h j).t) y ≠ ⊤) ∧
  ∑ j, (proposal ρ h j).mass C e c ≤ .ofReal (0.99 * 2 ^ 11 * (0.274 / 2 ^ 72))

end Glaze.Game.Heavy
