import ExactSeeds.Statement.Views
import Common.Regularity.Proof.WindowsTop
/-! # The plan of the proof for kept polynomials, with one proposition for each step

Fix the three kept polynomials. They add a vector `b` to the image of the two fresh ones. The mass of a view in the real
run, less its mass in the middle run, is a sum over nonzero frequencies. Frequencies that live in at most 128 slots are
bounded by their moduli. The others are bounded in the mean square over `b`, on views with at most 65 near places. A uniform
choice of the three kept columns makes `b` uniform among the vectors that vanish where all kept polynomials vanish. -/
noncomputable section
namespace ExactSeeds.Proof.Kept
open Classical Finset Common Common.Regularity Common.Regularity.Ring Common.Regularity.Windows
open scoped BigOperators

/-- What the view shows of one coefficient of `w`: its high bits, and its value if it is near. -/
abbrev Look := ZMod 16 × Option Fq
def look (w : Fq) : Look := (top w, if kindW w = .far then none else some w)
/-- The values that show `c`. -/
def piece (c : Look) : Finset Fq := {w | look w = c}
/-- Five ring elements from three and two. -/
def glue {α : Type} (k : Vec 3 α) (f : Vec 2 α) : Vec 5 α := fun i =>
  if h : i.val < 768 then k ⟨i, h⟩ else f ⟨i - 768, by have := i.2; omega⟩
/-- A coefficient of the nonce, counted from the low end of its range. -/
abbrev Digit := Fin (1048575 + 1)
/-- The coefficients modulo `q`. -/
def coeff {n : ℕ} (v : Vec n Digit) : Vec n Fq := fun i => ((-524287 + (v i).val : ℤ) : Fq)
/-- The mass of a view of a uniform `w`. -/
def flat (v : Vec 6 Look) : ℝ := ∏ k, (#(piece (v k)) / q : ℝ)
/-- The mass of a view of `b` plus the image of the two fresh polynomials. -/
def mass (A : Mat) (b : Vec 6 Fq) (v : Vec 6 Look) : ℝ :=
  𝔼 u : Vec 2 Digit, if lowView (b + A.app (glue 0 (coeff u))) = v then 1 else 0
/-- The distance between the two. -/
def gap (A : Mat) (b : Vec 6 Fq) : ℝ := ∑ v, max (flat v - mass A b v) 0
/-- The slots at which all elements of `y` vanish. -/
def zeros (y : Vec 5 Fq) : Finset (Fin 256) := {i | ∀ j, ev (rt i) (elt y j) = 0}
/-- The chance that a uniform value is near. -/
def chi : ℝ := 16385 / q
/-- A part of the Fourier sum on the two fresh columns. -/
def pair (a b : ℕ) (psiY psiW : Fq → ℝ) (A : Mat) : ℝ :=
  ∑ v ∈ freqs a b, (∏ k, psiW (v k)) * ∏ i, psiY (freshOf (adj A v) i)
/-- The sum of moduli over the frequencies that live in at most 128 slots. -/
def few (A : Mat) : ℝ := pair 1 128 (dir 1048576) (mix chi (dir 522752)) A
/-- The weighted sum of squares over the other frequencies. -/
def many (A : Mat) : ℝ := pair 129 256 (fun x => dir 1048576 x ^ 2) (mix (1 / 2 ^ 22) fun x => dir 522752 x ^ 2) A

/-! ## The steps -/

/-- The distance is at most the mean of the gap over the kept polynomials. -/
def Given : Prop := ∀ A, kept A ≤ 𝔼 y : Vec 3 Digit, gap A (A.app (glue (coeff y) 0))
/-- The far values of a cell form an interval, and a near value is alone in its piece. -/
def Cells : Prop := (∀ a, ∃ s : ℤ, piece (a, none) = span s 522752) ∧ ∀ a w, piece (a, some w) ⊆ {w}
/-- The Fourier bound for one matrix. -/
def Fourier : Prop := ∀ A, (∀ b, gap A b ≤ 1) ∧ ∃ F : Vec 6 Fq → ℝ, (∀ b, gap A b ≤ 1 / 2 ^ 205 + few A + F b) ∧
  𝔼 b, F b ^ 2 ≤ 8201 ^ 65 * many A
/-- For a uniform matrix, `B y` is uniform on a share `q^(-6 t)` of all vectors, if `y` vanishes at `t` slots. -/
def Reach : Prop := ∀ (y : Vec 5 Fq) (c : Vec 6 Fq) (Φ : Vec 6 Fq → ℝ), (∀ b, 0 ≤ Φ b) →
  𝔼 B : Mat, Φ (c + B.app y) ≤ q ^ (6 * #(zeros y)) * 𝔼 b, Φ b
/-- The three kept polynomials seldom vanish together at four slots. -/
def Vanish : Prop := (𝔼 y : Vec 3 Digit, if 4 ≤ #(zeros (glue (coeff y) 0)) then 1 else 0 : ℝ) ≤ 1 / 2 ^ 212
/-- The mean of a part from bounds for each set of slots. -/
def PairMean : Prop := ∀ (a b : ℕ) (psiY psiW : Fq → ℝ) (B : ℕ → ℝ), Shape psiY → Shape psiW →
  (∀ J : Finset (Fin 256), a ≤ #J → #J ≤ b → (total psiY J / q ^ #J) ^ 2 * (total psiW J ^ 6 - 1) ≤ B #J) →
  𝔼 A, pair a b psiY psiW A ≤ ∑ s ∈ Icc a b, Nat.choose 256 s * B s
def FewMean : Prop := 𝔼 A, few A ≤ 0.9 / 2 ^ 198
def ManyMean : Prop := (∀ A, 0 ≤ many A) ∧ 𝔼 A, many A ≤ 1 / 2 ^ 1674
/-- The mean of the distance over a uniform matrix. -/
def Sharp : Prop := 𝔼 A, kept A ≤ 1 / 2 ^ 198

theorem lowView_eq (w : Vec 6 Fq) : lowView w = fun k => look (w k) := rfl

end ExactSeeds.Proof.Kept
