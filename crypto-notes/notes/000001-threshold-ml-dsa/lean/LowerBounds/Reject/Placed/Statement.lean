import LowerBounds.Reject.Discrete.Statement
/-! # Rime's test lies in the class of the bound on local nonces

Rime is a threshold signer in which each of `T` signers tests its own response. Its rows for ML-DSA-65 give each signer
a discrete Gaussian nonce piece, of variance `32 V` on the five polynomials that mask `c s₁` and `V` on the six that mask
`c s₂`. When all `N = T` parties sign, each holds one key part, drawn like an ML-DSA-65 key in the stock rows and from
discrete Gaussians in a variant, so the summed key is wider than a stock key. A signer keeps its response with the ratio of the centred mass of the response to its
true mass, over a constant `m` and cut at 1. A public filter admits only challenges of small autocorrelation.

This is the model of `LowerBounds.Reject.Discrete`, and both sides are shown at six rows. The row for 7 signers is priced in
Rime's parameter search, and no suite specifies it.

* `TestInClass`: for any distribution of admitted challenges, Rime's test is key-free with error `2^-64` under free
  inputs. It passes once in 2.55, 5.33, 34.1 and 320 attempts at the stock rows for `T = 2, 3, 5, 7`, and once in 3.34 and
  12.7 at the rows with Gaussian key parts for `T = 3, 5`.
* `NoTestBelow`: at the same total widths, however they are split, no test with such a proof passes more often than once
  in 1.58, 2.24, 5.2 and 13.7 attempts, and once in 2.4 and 6.29.

What lies outside. The challenge is independent of the states, while Rime picks one of eight by a rule that reads the
commitment and the public key. A simulation of that rule reads the public key, so it lies outside
`LowerBounds.Reject.Many.Gauss` too. Keys are not screened, while Rime checks them at generation. The test is exact, while
Rime rounds its coin. Gaussians are exact, while Rime's sampler is only close to them, and each `m` is rounded to four decimals. The model has no verifier and
shows no rejected attempt. Pieces that signers share, as they do at
`T < N`, are in `LowerBounds.Reject.Placed.Shared`. -/
noncomputable section
namespace LowerBounds.Reject.Placed
open MeasureTheory Real Common LowerBounds.Reject.Discrete
open Gauss (negacyclic)
open scoped ENNReal

variable {T : ℕ} {D : Type}

/-- Stock key parts: each coefficient is uniform on `[-4, 4]`. -/
def stock (_ : Fin 11) : PMF ℤ := interval (-4) 8

/-- Gaussian key parts: discrete Gaussians of squared widths `v₁` and `v₂` on the two blocks. -/
def gaussian (v₁ v₂ : ℝ) (r : Fin 11) : PMF ℤ := gauss (if r.val < 5 then √v₁ else √v₂)

/-- The total widths of a row are those of `T` pieces of variances `32 V` and `V`. The coefficients of each key part on
polynomial `r` are drawn from `keys r`, and challenges have 49 coefficients `±1`. -/
def Row (V : ℝ) (keys : Fin 11 → PMF ℤ) (M : Model T 11 256 D) : Prop :=
  (M.width = fun r => if r.val < 5 then √(32 * V * T) else √(V * T)) ∧ (∀ j, M.key j = keys) ∧
    ∀ d, ∃ c, IsChallenge c ∧ ∀ a b, (M.chal d a b : ℝ) = negacyclic c a b

/-- Rime's filter. The product of row `k` of the challenge's matrix with row 0 is coefficient `k` of `c c*`. Coefficients `k` and
`256 - k` are opposite, so this says that the squares of coefficients 1 to 127 sum to at most 2,048. -/
def Filtered (M : Model T 11 256 D) : Prop :=
  ∀ d, ∑ k ∈ Finset.univ.erase 0, (∑ b, M.chal d k b * M.chal d 0 b) ^ 2 ≤ 2 * 2048

/-- Rime's test: all pieces have the variances `32 V` and `V`, and signer `j` keeps its state `(u, y)` with chance
`min(1, φ(y + c u) / (m φ(y)))`, for the mass `φ` of its nonce piece. The attempt passes if all keep theirs. -/
def RimeTest (V m : ℝ) (M : Model T 11 256 D) : Prop :=
  (∀ j, M.piece j = fun r => if r.val < 5 then √(32 * V) else √V) ∧
    ∀ d x, M.acc d x = ∏ j, min 1 (1 / m *
      ((gaussVec 256 (M.piece j)).real {(x j).2 + M.mul d (x j).1} / (gaussVec 256 (M.piece j)).real {(x j).2}))

/-- At the row `(T, V, keys, m)`, Rime's test meets the premises of the bound and passes at least once in `n` attempts. -/
def InClass (T : ℕ) (V : ℝ) (keys : Fin 11 → PMF ℤ) (m n : ℝ) : Prop :=
  ∀ (D : Type) (M : Model T 11 256 D), Row V keys M → Filtered M → RimeTest V m M →
    M.TestOk ∧ M.PiecesOk ∧ M.KeyFree (1 / 2 ^ 64) ∧ ENNReal.ofReal (1 / n) ≤ M.passHonest

/-- At the widths and key parts of a row, every test with a key-free proof passes at most once in `n` attempts. -/
def AtLeast (T : ℕ) (V : ℝ) (keys : Fin 11 → PMF ℤ) (n : ℝ) : Prop :=
  ∀ (D : Type) (M : Model T 11 256 D), Row V keys M → M.TestOk → M.PiecesOk → M.KeyFree (1 / 2 ^ 64) →
    M.passHonest ≤ ENNReal.ofReal (1 / n)

/-- **Rime's test lies in the class**, at its stock rows for 2 of 2, 3 of 3, 5 of 5 and 7 of 7, and at its rows with
Gaussian key parts for 3 of 3 and 5 of 5. -/
def TestInClass : Prop :=
  (InClass 2 222800000 stock 1.5944 2.55 ∧ InClass 3 161200000 stock 1.7459 5.33 ∧
    InClass 5 107200000 stock 2.0245 34.1 ∧ InClass 7 82800000 stock 2.2794 320) ∧
  InClass 3 151400000 (gaussian (14270 / 256) (557 / 256)) 1.4946 3.34 ∧
    InClass 5 101200000 (gaussian (14306 / 256) (581 / 256)) 1.6617 12.7

/-- **What the bound asks at these rows.** -/
def NoTestBelow : Prop :=
  (AtLeast 2 222800000 stock 1.58 ∧ AtLeast 3 161200000 stock 2.24 ∧ AtLeast 5 107200000 stock 5.2 ∧
    AtLeast 7 82800000 stock 13.7) ∧
  AtLeast 3 151400000 (gaussian (14270 / 256) (557 / 256)) 2.4 ∧
    AtLeast 5 101200000 (gaussian (14306 / 256) (581 / 256)) 6.29

end LowerBounds.Reject.Placed
