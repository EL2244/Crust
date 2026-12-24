import Refine.GraupelKeygen.Statement.Program
/-! # What the program computes on true values

These claims speak of the specification, not of the code. They take the true values of all places and true openings. -/
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Common _root_.Moulin _root_.MoulinUnaided Finset Refine.MoulinUnaided Layout

/-- τ holds the values of all places, where each product is true. V lists the true openings, and the tests pass. -/
structure Truly (τ V : ℕ → Fp) : Prop where
  one : τ one = 1
  products : ∀ a b, (a / 16384, b / 16384) ∈ pairs → a % 16384 = b % 16384 → τ (prod a b) = τ a * τ b
  openings : ∀ i f, (Layout.shown.map cell ++ forms V order)[i]? = some f → V i = f τ
  tests : Squares V ∧ ∀ n, test V n = .ok ()
/-- The rows carry the secrets under true MACs. The keys are small, the products are those at the points, and each bit says
whether its value modulo P keeps the cap. -/
def Means : Prop := ∀ τ V, Truly τ V → let x (k : ℕ) := secret V k τ; let y := kept V τ
  (∀ k : Fin 256974, y.1.mask 0 k + y.1.tie 0 k = if k.val < 222786 then x k else τ (longMask k)) ∧
  (∀ r k, y.1.mac r k = el (y.1.mask r k) * y.1.key r) ∧ (∀ r k, y.2.mac r k = el (y.2.mask r k) * y.2.key r) ∧
  (∀ k, k < 61440 ∨ 122880 ≤ k ∧ k < 143040 → |(x k).valMinAbs| ≤ 1) ∧ (∀ i < 2816, |(signing V i τ).valMinAbs| ≤ 4) ∧
  (∀ i < 61440, skSquare V i τ = fromMain (fun n => mainPoints (sk V 3) n * mainPoints (sk V 3) n) i τ) ∧
  (∀ j < 5, ∀ i < 15360, lockOk V j i τ = fromSmall (fun n => smallPoints (spread V j) n * smallPoints (okey V) n) i τ) ∧
  (∀ k < 128, gram V k τ = intt (fun n => ∑ b ∈ range 11, (if b < 5 then 1 else 36 : Fp) •
    (ntt (signing V) (256 * b + n) * ntt (signing V) (256 * b + (255 - n)))) k τ) ∧
  x 222784 = (if (∑ i ∈ range 61440, skSquare V i τ ^ 2).val ≤ 225000000 then 1 else 0) ∧
  x 222785 = if (171500 * gram V 0 τ + ∑ i ∈ range 127, gram V (i + 1) τ ^ 2).val ≤ 82261899999 then 1 else 0
/-- The secrets are small integers. -/
def Sizes : Prop := ∀ τ V, Truly τ V →
  ∑ k ∈ range 222784, |(secret V k τ).valMinAbs| ≤ 2 ^ 38 ∧ ∀ k < 128, |(gram V k τ).valMinAbs| ≤ 2 ^ 20
/-- Let the shares of N parties, one of them the least, sum to true values at all places but the opened products. Then the
rows that they keep sum to rows under true MACs, as Binds asks. -/
def Sums : Prop := ∀ N (σ : Fin N → ℕ → Fp) (least : Fin N → Bool) τ V, Truly τ V → (∀ w ∉ Layout.shown, ∑ j, σ j w = τ w) →
  ∑ j, (if least j then 1 else 0 : Fp) = 1 → let y := kept V τ
  ∑ j, (kept V (σ j)).1.held (least j) 0 = Held.whole (y.1.key 0) (fun k => el (y.1.mask 0 k + y.1.tie 0 k)) ∧
  ∀ r, ∑ j, (kept V (σ j)).2.held (least j) r = Held.whole (y.2.key r) fun k => el (y.2.mask r k)
/-- True values with true openings that pass the tests exist. -/
def Possible : Prop := ∃ τ V, Truly τ V
end Refine.GraupelKeygen.Program
