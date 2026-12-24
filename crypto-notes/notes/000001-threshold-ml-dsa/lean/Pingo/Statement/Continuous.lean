import Pingo.Statement.Ramp

/-! # Pingo: the key on a ramp, from MLWE with continuous errors

The premise for the rows on a ramp, as section 5.4 of `proofs/rime-wider.md` states it, is MLWE with a uniform secret and real normal errors modulo `q`, at one width on five rows and
another on six. Both sides carry the errors: the problem tells `A x + e` from `u + e`, where `u` is a uniform vector of integers. ePrint 2020/119
states decisional LWE with these two sides in section 2.4, with neither modules nor two widths. So the problem is our reading: an assumption of its
own at these widths, and not ML-DSA-65's instance. No claim on the ten main rows on a ramp ends at MLWE with integer errors.

The usual change to normal form links it to `mlweR`: if the upper square matrix `A₀` is invertible, the matrix `-A₁ A₀⁻¹` is uniform and the secret
cancels. The change scales the advantage against `mlweR` by the chance of an invertible `A₀` (`Ramp.NormalForm`). So the two bounds below are no further
ground. They rest on the assumption of `Statement/Ramp`, MLWE with a rounded secret, at the same distinguisher and the larger factor `1 + 2⁻¹⁴`.

The problem is not Definition 4.6 of ePrint 2012/090, whose other side is a uniform real vector. A test on the differences alone wins that form with an
advantage of about `2⁻⁵⁷` at the width 1.475 (computed), and it gains nothing here. Figures under this one rest on the form that is stated here.

A real value modulo `q` is held as its nearest integer modulo `q` and the difference, which lies in `[-1/2, 1/2)`. As for `mlweR`, a
distinguisher is the chance of acceptance, as a function on exact reals. `Pingo/Ramp` ties this form to Glaze's and to `mlweR`, shows
that the planted matrix is unique, and gives a reduction that reads the reals once. The factor `R` is free here. -/
noncomputable section
namespace Pingo
open Classical Finset Function Real MeasureTheory
open Common Common.Threshold Coin JointTest Ramp
open scoped ENNReal

/-- A square matrix of five rows, and its product with a vector. -/
abbrev Square := Fin 5 → Fin 5 → Fin 256 → Fq
def Square.app (A : Square) (v : Vec 5 Fq) : Vec 5 Fq := fun c => ∑ j, ringMul (A c.divNat j) v j c.modNat
/-- The uniform distribution on `[-1/2, 1/2)` in each coefficient, for games on a uniform fraction (`Ramp.NormalForm`). -/
def cube (n : ℕ) : Measure (Vec n ℝ) := Measure.pi fun _ => volume.restrict (Set.Ico (-1 / 2) (1 / 2))
/-- A distinguisher reads the matrices, the differences and the nearest integers. -/
abbrev Continuous := Square × Mat → RealPair → Vec 5 Fq × Vec 6 Fq → ℝ≥0∞
/-- **MLWE with continuous errors**: tell `(A₀ x + e₀, A₁ x + e₁)` from `(u₀ + e₀, u₁ + e₁)` modulo `q`, for uniform vectors `x` and `u` of
integers and normal errors of the deviations `a`. -/
def mlweC (a : ℝ × ℝ) (D : Continuous) : ℝ :=
  |(∫⁻ e, mean (unif (Square × Mat)) fun A => mean (unif (Vec 5 Fq)) fun x =>
      D A (fun i => e.1 i - round (e.1 i), fun i => e.2 i - round (e.2 i))
        (A.1.app x + modq fun i => round (e.1 i), A.2.app x + modq fun i => round (e.2 i)) ∂(normal 5 a.1).prod (normal 6 a.2)).toReal -
    (∫⁻ e, mean (unif (Square × Mat)) fun A => mean (unif (Vec 5 Fq × Vec 6 Fq)) fun u =>
      D A (fun i => e.1 i - round (e.1 i), fun i => e.2 i - round (e.2 i))
        (u.1 + modq fun i => round (e.1 i), u.2 + modq fun i => round (e.2 i)) ∂(normal 5 a.1).prod (normal 6 a.2)).toReal|
/-- The change to normal form. It gives up if `A₀` is singular, and else runs `D` on `B = -A₁ A₀⁻¹` and `b₁ + B b₀`. -/
def normalForm (D : Mat → RealPair → Vec 6 Fq → ℝ≥0∞) : Continuous := fun A f b =>
  if h : Bijective A.1.app ∧ ∃ B : Mat, ∀ x, B.app (A.1.app x) = -A.2.app x then D h.2.choose f (b.2 + h.2.choose.app b.1) else 0

/-- **A dealt key on a ramp, from the premise of `proofs/pingo-keys.md`**, for key-only forgery. That file has a factor under
`1 + 2^-13.9` and the variances `7.2² - 2⁻¹⁸` and `1.475² - 2⁻¹⁸`. Its claim K7 on each event, with a shift that corrupt parties fix, is `Ramp.Embeds`. -/
def RampKeyContinuous : Prop := ∀ (ρ : Row) (K : Ramp) (shape : Shape) (U : Finset (Fin ρ.N)) (a : ℝ × ℝ),
  ρ ∈ rows → K.Keeps ρ a → #U = ρ.f → ∀ B,
  let shown := (K.deal ρ shape).map fun d => (K.seen U d.1, d.2); let D := normalForm (K.rounded U a (accepting B))
  keyOnly shown B ≤ (1 + 2⁻¹ ^ 14) * (mlweC a D + World.rom.stmsis65 (solving (shown.map (·.1)) B)) ∧
  (∀ A b, Measurable (D A · b)) ∧ ∀ A f b, D A f b ≤ 1

/-- **Forgery under a key on a ramp reduces to MLWE with continuous errors and SelfTargetMSIS**, on the ten rows with the numbers
of the table. -/
def UnforgeableContinuous : Prop := ∀ (ρ : Row) (h : ρ.T < prime) (tw : Twists) (shape : Shape) (C U : Finset (Fin ρ.N))
  (a : ℝ × ℝ) (some : 0 < ρ.active) (R Z t α α' : ℝ) (N : Budget) (L : ℕ), let K := rampOf ρ
  ρ ∈ rows → ρ.key = .ramp → C ⊆ U → #U = ρ.f → tw.Fit → 0 < a.1 → a.1 ≤ 7.2 → 0 < a.2 → a.2 ≤ 1.475 →
  ((K.deal ρ shape).toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 →
  let Γ := design ρ h tw Pair ((given (K.deal ρ shape) (AllPass ρ)).map Prod.swap)
  ∀ A : Adversary (scheme Γ) (Forgery (types Γ)), N.Holds A →
  2 ≤ α → α ≤ 2 ^ 12 → 2 ≤ α' → α' ≤ 2 ^ 28 → 0 < L → 1 ≤ Z → 0 ≤ t → Scores.Lacks Γ C Z → Scores.Tails Γ C t →
  let B := forger C (K.handed shape U C) some A N L
  forgery Γ C A ≤ N.bound ρ R Z t α α' L ((1 + 2⁻¹ ^ 14) * (mlweC a (normalForm (K.rounded U a (accepting B))) +
    World.rom.stmsis65 (solving ((K.deal ρ shape).map fun d => K.seen U d.1) B)))
end Pingo
