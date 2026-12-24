import ExactSeeds.Statement.Views
import Common.Regularity.Proof.Windows
/-! # The plan of the bound on the finer view, with one proposition for each step

The distance between the real and the middle run is bounded by a Fourier sum in the matrix. Frequencies that live in at most
128 slots take sums of moduli, and the others take sums of squares, on views that show few places. -/
noncomputable section
namespace ExactSeeds.Proof.Wide
open Classical Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators

/-- The mean modulus at a coefficient of the nonce, which is near with chance `2^-10`. -/
abbrev envY : Fq → ℝ := mix (1 / 1024) (dir 1047552)
/-- The mean modulus at a coefficient of the low part, whose mask shows with chance at most `(2048 + 13299) / G`. -/
abbrev envW : Fq → ℝ := mix (15347 / 523776) (dir 1024)
/-- The sum of moduli over the frequencies that live in at most 128 slots. -/
def few (A : Mat) : ℝ := part 1 128 envY envW A
/-- The sum of squares over the other frequencies, with weights on the places that show. -/
def many (A : Mat) : ℝ := √(2 ^ 2786 * part 129 256 (lift (1 / 2 ^ 22) (dir 1047552)) (lift (1 / 2 ^ 10) (dir 1024)) A)
/-- The bound for one matrix. -/
def bound (A : Mat) : ℝ := few A + many A + 1 / 2 ^ 221
/-- The mean of the bound over a uniform matrix. -/
def MeanBound : Prop := 𝔼 A, bound A ≤ 1 / 2 ^ 220

/-- The sets of values at which a mask shows. -/
abbrev Sets := Tops → Vec 6 (Finset ℤ)
/-- Each set has at most `13 * 1023` values. -/
def Small (D : Sets) : Prop := ∀ a k, #(D a k) ≤ 13299
/-- The coins of a nonce. -/
abbrev Coins := Vec 5 (Fin 1048576)
def value (z : Coins) : Vec 5 ℤ := fun i => -524287 + (z i).val
/-- The mean of a test of the finer view in the real run. -/
def realMean (A : Mat) (D : Sets) (T : Finer → ℝ) : ℝ :=
  𝔼 z : Coins, 𝔼 m : Gate, T (finer D (value z, A.app (modq (value z))) m)
/-- The mean of a test of the finer view in the middle run. -/
def midMean (D : Sets) (T : Finer → ℝ) : ℝ := 𝔼 z : Coins, 𝔼 w : Vec 6 Fq, 𝔼 m : Gate, T (finer D (value z, w) m)
/-- The places of the nonce whose values show. -/
def shownY (v : Finer) : Finset (Fin (5 * 256)) := {i | v.1 i ≠ none}
/-- The places of the low part whose masks show. -/
def shownW (v : Finer) : Finset (Fin (6 * 256)) := {k | v.2.2.2 k ≠ none}
/-- The views that show few places. -/
def Kept (v : Finer) : Prop := #(shownY v) ≤ 56 ∧ #(shownW v) ≤ 200

/-- The chances of events are means of tests. -/
def Laws : Prop := ∀ (A : Mat) (D : Sets) (E : Set Finer),
  ((finerLaw D (realDraw A)).toOuterMeasure E).toReal = realMean A D (fun v => if v ∈ E then 1 else 0) ∧
  ((finerLaw D middleDraw).toOuterMeasure E).toReal = midMean D (fun v => if v ∈ E then 1 else 0)
/-- In the middle run places show seldom enough, and they are independent once the high bits are given. -/
def Mixes : Prop := ∀ D, Small D → ∀ (a b : Vec 5 ℝ) (c d : Vec 6 ℝ), (∀ i, 0 ≤ b i ∧ b i ≤ a i) →
  (∀ k, 0 ≤ d k ∧ d k ≤ c k) →
  midMean D (fun v => (∏ k, if k ∈ shownW v then c k else d k) * ∏ i, if i ∈ shownY v then a i else b i) ≤
    (∏ k, ((1 - 15347 / 523776) * d k + 15347 / 523776 * c k)) * ∏ i, ((1 - 1 / 1024) * b i + 1 / 1024 * a i)
/-- In the middle run a view seldom shows many places. -/
def Tail : Prop := ∀ D, Small D → midMean D (fun v => if Kept v then 0 else 1) ≤ 1 / 2 ^ 221
/-- On views that show few places, a test has nearly the same mean in both runs. -/
def Gap : Prop := ∀ (A : Mat) D, Small D → ∀ T : Finer → ℝ, (∀ v, |T v| ≤ 1) → (∀ v, T v ≠ 0 → Kept v) →
  |realMean A D T - midMean D T| ≤ few A + many A
/-- The distance is under the bound for each matrix. -/
def Near : Prop := ∀ B ≤ 13 * 1023, ∀ A, wide B A ≤ bound A
end ExactSeeds.Proof.Wide
