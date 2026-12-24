import MoulinCores.Statement.Rate
import MoulinCores.Proof.Plan

/-! # The rate of an honest attempt: the parts of the proof -/
noncomputable section
namespace MoulinCores.Rate
open Common Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {p : Profile}

/-! ## The matrix and the key -/
/-- Even cosets from a wide first part and a narrow second part on. -/
def Fine (A : Mat) : Prop := Smoothing.Even (1 / 2 ^ 100) 55000 250 A
def FineMatrices : Prop := Smoothing.Mostly 55000 250 100 100
/-- At each root some element of `s₁` is not zero. -/
def Spans (s₁ : Vec 5 ℤ) : Prop := ∀ x : Vec 6 Fq, ∃ B : Mat, B.app (modq s₁) = x
/-- Nearly all keys span, and the image of such a key under a uniform matrix is uniform. -/
def KeysSpan : Prop := mean Stock.key (fun s => ind ¬ Spans s.1) ≤ 1 / 2 ^ 23 ∧
  ∀ s : Pair, Spans s.1 → (unif Mat).map (image · s) = unif (Vec 6 Fq)

/-! ## Tilts on a coset -/
/-- A sum of three exponentials, and its mean under a normal distribution of deviation `w`. -/
structure Tilt where (c : Fin 3 → ℝ≥0∞) (θ : Fin 3 → ℝ)
def Tilt.at (f : Tilt) (y : ℝ) : ℝ≥0∞ := ∑ k, f.c k * .ofReal (Real.exp (f.θ k * y))
def Tilt.mass (f : Tilt) (w : ℝ) : ℝ≥0∞ := ∑ k, f.c k * .ofReal (Real.exp (f.θ k ^ 2 * w ^ 2 / 2))
/-- The deviation of the wide share of `y'`. -/
def wideShare (p : Profile) : ℝ := √(p.T * p.dev.2 ^ 2 - 250 ^ 2)
/-- The response on a coset. Write it as `(Δ x + o, b)` plus noise with the deviations `√T σ₁` and 250. A function that lies under a product of
tilts of this noise, which may read `x` and `b`, has a mean of at most the mean of the product of their masses. -/
def Tilted : Prop := ∀ (p : Profile) (π : Plan p) (u : Vec 5 ℝ) (A : Mat) (m : Vec 6 Fq) (F : Pair → ℝ≥0∞)
  (f : Vec 5 ℤ → Vec 6 ℤ → Vec 5 Tilt) (g : Vec 5 ℤ → Vec 6 ℤ → Vec 6 Tilt), p.Ok → #π.honest = p.T → Fine A →
  55000 ≤ √p.T * p.dev.1 →
  (∀ x b Z, F Z ≤ (∏ i, (f x b i).at (Z.1 i - (stepSize p.k * x i + π.offset u i))) * ∏ i, (g x b i).at (Z.2 i - b i)) →
  mean (given (π.response u) (image A · = m)) F ≤ .ofReal (1 + bits 90) * mean table fun x =>
    mean (each _ fun _ => gauss (wideShare p)) fun b => (∏ i, (f x b i).mass (√p.T * p.dev.1)) * ∏ i, (g x b i).mass 250

/-! ## The format -/
/-- The tests of the verifier that read the response. -/
def Formed (k : Public) (c : Chal) (w : High) (z : Vec 5 Fq) : Prop := let σ := signature k [] c w z
  size (centred z) < 524288 - 196 ∧ (fun i => useHint (σ.h i) ((k.1.2.app z - scale c (scaleUp (high k.2))) i)) = w ∧ weight σ.h ≤ 55
/-- The least deviations are in the range of `Priced`. -/
theorem least_priced (h : p.dev = deviation p.k p.sure) :
    p.dev.1 ≤ 1.0001 * (deviation p.k p.sure).1 ∧ p.dev.2 ≤ 1.011 * (deviation p.k p.sure).2 := by
  have a : 0 ≤ (deviation p.k p.sure).1 := Real.sqrt_nonneg _
  have b : 0 ≤ (deviation p.k p.sure).2 := Real.sqrt_nonneg _
  rw [h]; constructor <;> linarith
/-- The squares of the deviations of a priced profile. -/
theorem priced_sq (ok : p.Ok) (h : p.Priced) : (deviation p.k p.sure).1 ^ 2 ≤ p.dev.1 ^ 2 ∧
    p.dev.1 ^ 2 ≤ 1.0001 ^ 2 * (deviation p.k p.sure).1 ^ 2 ∧ p.dev.2 ^ 2 ≤ 1.011 ^ 2 * (deviation p.k p.sure).2 ^ 2 := by
  have a : 0 ≤ (deviation p.k p.sure).1 := Real.sqrt_nonneg _
  have b : 0 ≤ (deviation p.k p.sure).2 := Real.sqrt_nonneg _
  rw [← mul_pow, ← mul_pow]
  exact ⟨pow_le_pow_left₀ a ok.widths.1 2, pow_le_pow_left₀ (a.trans ok.widths.1) h.2.2.1.1 2,
    pow_le_pow_left₀ (b.trans ok.widths.2) h.2.2.1.2 2⟩
/-- The two rows. -/
def Rows (p : Profile) : Prop := p.Priced ∧ (p.T = 17 ∧ p.f = 8 ∧ p.k = 480 ∨ p.T = 13 ∧ p.f = 12 ∧ p.k = 320)
/-- The tilt `λ` of the count of hints, and the chance of a long response. -/
def hintTilt (p : Profile) : ℝ := if p.T = 17 then 0.16 else 0.14
def longTerm (p : Profile) : ℝ := if p.T = 17 then 0.0183 else 0.1058
/-- The exponent for one place, where `δ` is the error that stands before the noise `y'`. -/
def load (p : Profile) (δ : ℝ) : ℝ :=
  16 * hintTilt p * (356 + √(δ ^ 2 + p.T * p.dev.2 ^ 2 + 250 ^ 2)) / (q - 6784)
/-- A bound on the chance that the format fails, given that the low part lies in the window. -/
def failing (p : Profile) (δ : Vec 6 ℤ) : ℝ≥0∞ :=
  min 1 (.ofReal (longTerm p + (1 + bits 80) * Real.exp (∑ i, load p (δ i)) / (1 + hintTilt p) ^ 56))
/-- The share of the window. -/
def windowShare (p : Profile) : ℝ≥0∞ := mean (unif (Vec 6 Fq)) fun ψ => ind (∀ i, p.Inside i (ψ i))
/-- For a uniform low part and a response on its coset, the format fails inside the window with the chance `failing` at most. -/
def FormatFails : Prop := ∀ (p : Profile) (π : Plan p) (u : Vec 5 ℝ) (k : Public) (c : Chal) (w : High) (e : Vec 6 Fq), p.Ok → Rows p →
  #π.honest = p.T → (∀ i, |π.offset u i| ≤ 13) → Fine k.1.2 → Fit c → 2 * size (centred (e + 261888)) ≤ p.cellError →
  mean (unif (Vec 6 Fq)) (fun ψ => ind (∀ i, p.Inside i (ψ i)) *
    mean (given (π.response u) (image k.1.2 · = e + (fun i => (ψ i - (ditherOf w 0 ψ).modq i) * 16⁻¹) + scale c k.2))
      fun Z => ind ¬ Formed k c w (modq Z.1)) ≤
  windowShare p * failing p (centred (e + 261888) + scale c (low k.2))
def WindowShare : Prop := ∀ p : Profile, p.Priced → .ofReal 0.2882 ≤ windowShare p

/-! ## The mean over the key and the terms -/
/-- Finner's inequality: if each coordinate is read by at most `k` of the functions, the mean of their product is at most the product of their
norms of order `k`. -/
def Finner : Prop := ∀ (ι X : Type) [Fintype ι] [Fintype X] (n k : ℕ) (μ : Fin n → PMF X) (reads : ι → Finset (Fin n))
  (f : ι → (Fin n → X) → ℝ≥0∞), 0 < k → (∀ j, #{i | j ∈ reads i} ≤ k) → (∀ i x y, (∀ j ∈ reads i, x j = y j) → f i x = f i y) →
  mean (each n μ) (fun x => ∏ i, f i x) ≤ ∏ i, mean (each n μ) (fun x => f i x ^ (k : ℝ)) ^ (k : ℝ)⁻¹
/-- A residue other than `q - 1`. -/
def plainResidue : PMF Fq := (unif (Fin 8380416)).map fun x => (x.val : Fq)
/-- The error of the terms `d`. -/
def errorOf (p : Profile) (d : Fin p.T → Vec 6 Fq) : Vec 6 ℤ := centred ((List.ofFn d).sum - p.moved (p.total (List.ofFn d)) + 261888)
/-- One place: the moment of order 49 of its factor, for terms and a vector `t` with no coefficient `q - 1`. -/
def OnePlace : Prop := ∀ (p : Profile) (c : Chal) (i : Place), p.Ok → Rows p → Fit c →
  mean (each _ fun _ => plainResidue) (fun t : Vec 6 Fq => mean (each p.T fun _ => each _ fun _ => plainResidue) fun d =>
    .ofReal (Real.exp (49 * load p (errorOf p d i + scale c (low t) i)))) ≤ .ofReal (if p.T = 17 then 1.262 else 1.2347)
/-- The mean of `failing` over a uniform `t` and uniform terms. -/
def MeanFailing : Prop := ∀ (p : Profile) (c : Chal), p.Ok → Rows p → Fit c →
  mean (unif (Vec 6 Fq)) (fun t => mean (each p.T fun _ => unif (Vec 6 Fq)) fun d => failing p (errorOf p d + scale c (low t))) ≤
    .ofReal (if p.T = 17 then 0.39 else 0.6)

end MoulinCores.Rate
