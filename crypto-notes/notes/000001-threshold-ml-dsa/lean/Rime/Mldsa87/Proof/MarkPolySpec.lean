import Mathlib
/-! # Rare marks: the polynomial of a run, and its slope from a few rates

Each of finitely many cells holds a mark, and the marks are set independently with one chance z. The mean of a value v
is then a polynomial in z. A bound on its growth on the complex numbers ties the slope at z = 0 of a gap between two
values to the gaps at a few named rates. Rime.Mldsa87.Proof.MarkSpec gives the bound on growth for adversaries. The
stamped form uses these facts. No term of the masked form's bounds reads them. -/
noncomputable section
namespace Rime.Lemmas.OneRound.Mark
open Classical Finset Polynomial
open scoped ENNReal
variable {E ι : Type} [Fintype E]

/-- The mean of v when each mark is set with the chance X. -/
def poly (v : (E → Bool) → ℝ) : ℂ[X] := ∑ b, C (v b : ℂ) * ∏ x, if b x then X else 1 - X
/-- At each complex z the polynomial is at most exp(c |z|) in size. -/
def Grows (v : (E → Bool) → ℝ) (c : ℝ) : Prop := ∀ z : ℂ, ‖(poly v).eval z‖ ≤ Real.exp (c * ‖z‖)
/-- The same mean at a real chance z. -/
def rate (v : (E → Bool) → ℝ) (z : ℝ) : ℝ := ∑ b, v b * ∏ x, if b x then z else 1 - z
/-- The sum, over all cells, of what v gains when that cell alone is marked. -/
def slope (v : (E → Bool) → ℝ) : ℝ := ∑ x, (v (fun y => decide (y = x)) - v fun _ => false)
/-- rate is poly on the real line, and slope is its coefficient of X. A larger c keeps Grows. -/
def Ties : Prop := ∀ (E : Type) [Fintype E] (v : (E → Bool) → ℝ), (∀ z : ℝ, (poly v).eval (z : ℂ) = rate v z) ∧
  (poly v).coeff 0 = v (fun _ => false) ∧ (poly v).coeff 1 = slope v ∧ ∀ c c', c ≤ c' → Grows v c → Grows v c'
/-- A sum by weights of total at most 1, of values in [0, 1], keeps Grows, and its rate and slope are the sums of those of
the parts by the same weights. -/
def Mixes : Prop := ∀ (E Ω : Type) [Fintype E] (a : Ω → ℝ≥0∞) (v : Ω → (E → Bool) → ℝ), ∑' w, a w ≤ 1 →
  (∀ w b, v w b ∈ Set.Icc (0 : ℝ) 1) → let u := fun b => ∑' w, (a w).toReal * v w b
  (∀ c, (∀ w, a w ≠ 0 → Grows (v w) c) → Grows u c) ∧ (∀ z, rate u z = ∑' w, (a w).toReal * rate (v w) z) ∧
  slope u = ∑' w, (a w).toReal * slope (v w)
/-- If v grows at c, a small move h of the rate moves the mean by little. -/
def Moves : Prop := ∀ (E : Type) [Fintype E] (v : (E → Bool) → ℝ) (c z h : ℝ), Grows v c → 0 < c → 2 * c * |h| ≤ 1 →
  |rate v (z + h) - rate v z| ≤ 6 * c * |h| * Real.exp (c * |z|)

/-- What the sum of the gaps at the rates z j, with the factors u j, misses of the slope of the gap. -/
def miss (v₁ v₀ : (E → Bool) → ℝ) (J : Finset ι) (z u : ι → ℝ) : ℝ :=
  slope v₁ - slope v₀ - ∑ j ∈ J, u j * (rate v₁ (z j) - rate v₀ (z j))
/-- The sum misses by at most e, for any two values that grow at c and agree where no mark is set. -/
def Nodes (c : ℝ) (J : Finset ι) (z u : ι → ℝ) (e : ℝ) : Prop := ∀ (E : Type) [Fintype E] (v₁ v₀ : (E → Bool) → ℝ),
  Grows v₁ c → Grows v₀ c → v₁ (fun _ => false) = v₀ (fun _ => false) → |miss v₁ v₀ J z u| ≤ e
/-- The rates for j from 1 to 2 N - 1. They lie in (0, ρ], and j and 2 N - j have the same rate. -/
def node (N : ℕ) (ρ : ℝ) (j : ℕ) : ℝ := ρ * Real.sin (j * Real.pi / (2 * N)) ^ 2
/-- The factor of the gap at node j: 1 over the rate, with the sign + at odd j and - at even j. -/
def factor (N : ℕ) (ρ : ℝ) (j : ℕ) : ℝ := (-1) ^ (j + 1) / node N ρ j
/-- The bound on the miss at these rates and factors. -/
def error (c : ℝ) (N : ℕ) (ρ : ℝ) : ℝ := 2.69 * N * Real.exp (36 * c * ρ / 11) / (ρ * 11 ^ N)
/-- The sum at these rates and factors misses by at most error, once c ρ is at least 11/25. -/
def Slope : Prop := ∀ (c ρ : ℝ) (N : ℕ), 0 < N → 0 < ρ → 11 ≤ 25 * c * ρ →
  Nodes c (Ico 1 (2 * N)) (node N ρ) (factor N ρ) (error c N ρ)

/-- The logarithm of 1/A, plus 1, for the target A of the miss. -/
def level (A : ℝ) : ℝ := Real.log (1 / A) + 1
/-- The number N for the target A. There are 2 N - 1 places. -/
def half (A : ℝ) : ℕ := ⌈2 * level A / Real.log 11⌉₊
def places (A : ℝ) : Finset ℕ := Ico 1 (2 * half A)
/-- The largest named rate, for the growth c = 8 s². -/
def reach (s A : ℝ) : ℝ := 11 * (half A * Real.log 11 - level A) / (288 * s ^ 2)
/-- The named rates. -/
def named (s A : ℝ) : ℕ → ℝ := node (half A) (reach s A)
/-- The factors at the named rates. -/
def signs (s A : ℝ) : ℕ → ℝ := factor (half A) (reach s A)
/-- The sum of the sizes of the factors. -/
def total (s A : ℝ) : ℝ := ∑ j ∈ places A, |signs s A j|
/-- For A at most 2^-43 the named choice meets the conditions of Slope at c = 8 s², and gives the constants 24.33 and 21.7
of cap. -/
def Numbers : Prop := ∀ s A : ℝ, 0 < s → 0 < A → A ≤ 1 / 2 ^ 43 →
  0 < half A ∧ 0 < reach s A ∧ 11 ≤ 25 * (8 * s ^ 2) * reach s A ∧ 24 * s ^ 2 * reach s A ≤ level A + 3 ∧
  (∀ j ∈ places A, 0 < named s A j ∧ named s A j ≤ reach s A) ∧ 0 < total s A ∧ total s A ≤ 24.33 * level A * s ^ 2 ∧
  error (8 * s ^ 2) (half A) (reach s A) ≤ 21.7 * s ^ 2 * A
/-- If A is at most 2^-43 and level A + 3 is at most 24 s², each named rate lies within 1/M of a chance m / M. -/
def Grid : Prop := ∀ (s A : ℝ) (M : ℕ), 0 < s → 0 < A → A ≤ 1 / 2 ^ 43 → level A + 3 ≤ 24 * s ^ 2 → 0 < M →
  ∀ j ∈ places A, ⌊named s A j * M⌋₊ ≤ M ∧ |(⌊named s A j * M⌋₊ : ℝ) / M - named s A j| ≤ 1 / M
/-- The bound s² (24.33 level A · y + 21.7 A), where y is raised by the price of rates that lie η from the named ones. -/
def cap (s A η y : ℝ) : ℝ := s ^ 2 * (24.33 * level A * (y + 96 * s ^ 2 * η * Real.exp ((level A + 3) / 3)) + 21.7 * A)
/-- On a grid of 2^-1280 this price is at most 2^-640 and the last condition of Bound holds, while s² is at most 2^400 and
A is at least 2^-690. -/
def Cheap : Prop := ∀ s A η : ℝ, s ^ 2 ≤ 2 ^ 400 → 1 / 2 ^ 690 ≤ A → η ≤ 1 / 2 ^ 1280 →
  96 * s ^ 2 * η * Real.exp ((level A + 3) / 3) ≤ 1 / 2 ^ 640 ∧ 16 * s ^ 2 * η ≤ 1
/-- The form that theorems use. The rates r j lie within η of the named rates, and g j is the gap at r j. The slope of the
gap is at most cap at the size of the signed mean of the gaps by the weights |signs j| / total, at the mean of their
sizes, and at each bound on them. -/
def Bound : Prop := ∀ (c s A η : ℝ) (r : ℕ → ℝ), c ≤ 8 * s ^ 2 → 0 < s → 0 < A → A ≤ 1 / 2 ^ 43 →
  (∀ j ∈ places A, |r j - named s A j| ≤ η) → 16 * s ^ 2 * η ≤ 1 → Nodes c (places A) r (signs s A) (cap s A η 0) ∧
  ∀ (E : Type) [Fintype E] (v₁ v₀ : (E → Bool) → ℝ), Grows v₁ c → Grows v₀ c → v₁ (fun _ => false) = v₀ (fun _ => false) →
    let x := |slope v₁ - slope v₀|; let g := fun j => rate v₁ (r j) - rate v₀ (r j)
    x ≤ cap s A η |∑ j ∈ places A, signs s A j / total s A * g j| ∧
    x ≤ cap s A η (∑ j ∈ places A, |signs s A j| / total s A * |g j|) ∧ ∀ y, (∀ j ∈ places A, |g j| ≤ y) → x ≤ cap s A η y
end Rime.Lemmas.OneRound.Mark
