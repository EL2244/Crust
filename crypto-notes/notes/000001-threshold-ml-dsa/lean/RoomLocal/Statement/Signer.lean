import Pingo.Room.Statement.Format
import AllLive.Statement.Rule
/-! # What reads the format

The two tests, the cells, the eight inputs and the responses, with the claims on them. A share or a rest is an integer pair on the scale `D`, the
covariance `Σ` of a nonce has the diagonal `(5 V, 4 V)`, and `B = bnd / 10⁴`. The filter at 1,250, the shift `c x`, the error `2⁻¹¹⁰` and
its factor `e_s` are those of the all-live signer. The hint rule and the packing of `w₁` are those of `Pingo/Room/Statement/Format`. -/
noncomputable section
namespace RoomLocal
open Classical Common Finset Real
open scoped ENNReal
open AllLive (Filter shift es)
open MomentMatching (γ1)
open Pingo.Room (pack)
open Rime (B Challenge times conj le)

/-! ## Widths and the two tests -/
def V₀ : ℕ := 3050000
/-- The numbers that the tests read: the variance `V`, `bnd`, the cells `m` in a unit and the table. -/
structure Test where (V bnd m : ℕ) (tab : List ℕ)
/-- `wt(a, b)` weighs first parts by 4 and second parts by 5. -/
def wt (a b : Pair) : ℤ := 4 * ∑ j, a.1 j * b.1 j + 5 * ∑ j, a.2 j * b.2 j
/-- `⟨a, b⟩_Σ`. -/
def inner (V : ℕ) (a b : Pair) : ℝ := ∑ j, (a.1 j * b.1 j : ℝ) / (5 * V) + ∑ j, (a.2 j * b.2 j : ℝ) / (4 * V)
/-- The deviation `ς` of a pad of four draws. -/
def ς : ℝ := √(2 ^ 31 + 2 ^ 59 + 2 ^ 87 + 2 ^ 115)
namespace Test
variable (t : Test) (D : ℕ)
def B : ℝ := t.bnd / 10 ^ 4
def γ : ℝ := 1 - V₀ / t.V
/-- `W = 2⁻⁶³ tab` on the cells: the entry at the number of edges `j/m - 10` that `θ` reaches. -/
def W (θ : ℝ) : ℝ := min 1 (t.tab.getD (card ((range (20 * t.m + 1)).filter fun j : ℕ => (j : ℝ) / t.m - 10 ≤ θ)) 0 / 2 ^ 63)
/-- Lines 2 to 4 of KeyCheck in `specs/rime-wider.md`, at the weights 4 and 5 and with 20 for 32 in line 3. Line 1, the range of a coefficient, only refuses more. -/
def KeyCheck (x : Pair) : Prop :=
  let a (d : Fin 256) : ℤ := 4 * ∑ l, times (part x.1 l) (conj (part x.1 l)) d + 5 * ∑ l, times (part x.2 l) (conj (part x.2 l)) d
  let room : ℤ := 20 * t.bnd ^ 2 * (t.V - V₀) * D ^ 2 - 49 * 10 ^ 8 * a 0
  0 ≤ room ∧ 4 * 1250 * 10 ^ 16 * ∑ d : Fin 256 with 1 ≤ d.val ∧ d.val ≤ 127, a d ^ 2 ≤ room ^ 2
/-- Accept, for the nonce `y`, the shift `v = c r̂`, the pad and a coin of 64 bits. -/
def accept (y v : Pair) (pad : ℤ) (coin : Rime.B 8) : Bool :=
  let Z : ℤ := 20 * t.V
  let left := pad * |pad| * t.m ^ 2 * Z * (t.bnd ^ 2 * D ^ 2 * Z - 10 ^ 8 * wt v v)
  let gap (j : ℕ) : ℤ := ((j : ℤ) - 10 * t.m) * t.bnd * D * Z - t.m * 10 ^ 4 * wt y v
  let cell := card {j ∈ range (20 * t.m + 1) | (2 ^ 31 + 2 ^ 59 + 2 ^ 87 + 2 ^ 115) * (gap j * |gap j|) ≤ left}
  decide (le coin / 2 < t.tab.getD cell 0)
/-- The score of the nonce `y` on the shift `v / D`, with the value `ξ` of a pad of deviation 1. -/
def score (y v : Pair) (ξ : ℝ) : ℝ := (inner t.V y v / D + √(t.B ^ 2 - inner t.V v v / D ^ 2) * ξ) / t.B
/-- The exact distribution of a nonce. -/
def nonce : PMF Pair := gauss₂ √(5 * t.V) √(4 * t.V)
end Test

/-- `A` is good: over the nonzero vectors `ξ` of the dual of the kernel of `[A | I]`, the weights `exp(-2 π² ξᵀ Σ' ξ)` sum to at most `2⁻¹¹⁰`, where `Σ'` has
the diagonal `(5 V₀/2, 2 V₀)`. -/
def Good (A : Mat) : Prop :=
  ∑' ξ : {ξ : Vec 5 ℝ × Vec 6 ℝ // ξ ≠ 0 ∧ ∀ z : Pair, Common.image A z = 0 → ∃ n : ℤ, ∑ j, z.1 j * ξ.1 j + ∑ j, z.2 j * ξ.2 j = n},
    ENNReal.ofReal (exp (-2 * π ^ 2 * (5 * V₀ / 2 * ∑ j, ξ.1.1 j ^ 2 + 2 * V₀ * ∑ j, ξ.1.2 j ^ 2))) ≤ 1 / 2 ^ 110
/-- **Good matrices.** A uniform matrix is good but for `2⁻²¹⁹`. Under a good matrix the image of a nonce has masses at most `e_s q⁻¹⁵³⁶`, which
is the premise of the bound in `Inputs`. -/
def GoodMatrices : Prop := (unif Mat).toOuterMeasure {A | ¬ Good A} ≤ 1 / 2 ^ 219 ∧
  ∀ (t : Test) A, V₀ < t.V → Good A → RatioLe (.ofReal es) (t.nonce.map (Common.image A)) (unif _)
/-- **A short shift.** `‖c r̂ / D‖²_Σ ≤ γ B²` if `r̂` passes KeyCheck and `c` passes the filter. -/
def ShortShift : Prop := ∀ (t : Test) (D : ℕ) x o, 0 < t.V → 0 < D → t.KeyCheck D x → Filter (sampleInBall o) →
  let v := shift (sampleInBall o) x
  inner t.V v v / D ^ 2 ≤ t.γ * t.B ^ 2
/-- **The rule on integers.** On a uniform coin, Accept returns 1 with the chance `W(θ')`, for the score `θ'` at `pad / ς`. -/
def RuleOnIntegers : Prop := ∀ (t : Test) (D : ℕ) y v (pad : ℤ), 0 < t.V → 0 < t.bnd → 0 < t.m → 0 < D →
  inner t.V v v / D ^ 2 ≤ t.B ^ 2 → (unif _).map (t.accept D y v pad) true = .ofReal (t.W (t.score D y v (pad / ς)))
/-- The normal variable of deviation `ς`, rounded to an integer. -/
def rounded : PMF ℤ :=
  let w := fun x : ℤ => γ1 {ξ | round (ς * ξ) = x}
  if h : HasSum w 1 then ⟨w, h⟩ else pure 0
/-- **The pad.** Four exact draws of variance `2³¹` give at most `1 + 2⁻¹¹⁸` times the masses of the rounded normal variable, and
rounding moves a score by at most `2⁻⁵⁷`. -/
def PadNear : Prop :=
  RatioLe (1 + 1 / 2 ^ 118) ((each 4 fun _ => gauss √(2 ^ 31)).map fun g => g 0 + 2 ^ 14 * g 1 + 2 ^ 28 * g 2 + 2 ^ 42 * g 3) rounded ∧
  ∀ (t : Test) (D : ℕ) y v (ξ : ℝ), 0 < t.bnd → |t.score D y v (round (ς * ξ) / ς) - t.score D y v ξ| ≤ 1 / 2 ^ 57

/-! ## Cells and the eight inputs -/
/-- Cell, for `n` signers and `m' = 2^bits`. -/
def cell (bits n : ℕ) (w : Fq) : ZMod (2 ^ bits) := ((2 * n * 2 ^ bits * w.val + (n - 1) * q) / (2 * n * q) : ℕ)
/-- Open. -/
def opened (bits : ℕ) (x : ZMod (2 ^ bits)) : Fq := ((2 * x.val + 1) * q / (2 * 2 ^ bits) : ℕ)
/-- The challenge input `μ ‖ w₁` of number `i`: the hint holds bit `b` of `i` at place `b`, for `b < 3`, and zeros elsewhere. -/
def input (mu : Bytes) (v : Vec 6 Fq) (i : Fin 8) : Bytes :=
  mu ++ pack fun j => Pingo.Room.useHint (if j.val < 3 ∧ i.val.testBit j then 1 else 0) (v j)
/-- **The inputs.** The eight inputs are distinct. If the masses of an image are at most `e q⁻¹⁵³⁶`, a given string is one of them with chance at
most `e 2⁻⁹²⁰⁰`, whatever shift modulo `m'`, fixed apart from the image, is added to its cells. -/
def Inputs : Prop := (∀ mu v, Function.Injective (input mu v)) ∧
  ∀ bits ∈ [7, 8, 9], ∀ n, 1 ≤ n → ∀ (e : ℝ≥0∞) (p : PMF (Vec 6 Fq)) (off : Pad bits) (mu s : Bytes), RatioLe e p (unif _) →
    p.toOuterMeasure {w | ∃ i, s = input mu (fun j => opened bits (cell bits n (w j) + off j)) i} ≤ e / 2 ^ 9200

/-! ## Responses modulo `p = 2²⁰ - 3` -/
abbrev Fp := ZMod 1048573
def modp (v : Vec 5 ℤ) : Vec 5 Fp := fun j => v j
/-- The first part of `ȳ + c x̂ D⁻¹` modulo `p`, for the integer share `x̂`. -/
def bare (D : ℕ) (c : Challenge) (y x : Pair) : Vec 5 Fp := modp y.1 + scale c fun j => modp x.1 j * (D : Fp)⁻¹
/-- The response of honest signer `i` among `g`. The value `v i` holds its bare response and its masks with corrupt signers, and `u i j` for `i < j` is
the mask of an honest pair under the label. -/
def response {g : ℕ} (v : Fin g → Vec 5 Fp) (u : Fin g → Fin g → Vec 5 Fp) (i : Fin g) : Vec 5 Fp :=
  v i + ∑ j with i < j, u i j - ∑ j with j < i, u j i
/-- **The masks.** Let the signers of `J` have responded. While some other honest signer `l` has not, the response of `i` is uniform and
independent of theirs, for all nonces and shares. In the sum of all responses the masks cancel, so the last one shows the sum of the values. -/
def Masks : Prop := ∀ (g : ℕ) (v : Fin g → Vec 5 Fp),
  (∀ (J : Finset (Fin g)) i l, i ∉ J → l ∉ J → l ≠ i →
    (unif _).map (fun u => (fun j : J => response v u j, response v u i)) =
      ((unif _).map fun u (j : J) => response v u j).bind fun seen => (unif _).map (seen, ·)) ∧
  ∀ u, ∑ i, response v u i = ∑ i, v i
/-- The scales: `2¹⁰ L₀` for `L₀ = lcm(1, .., k)` with `k ≤ 64` on the ramp, `2¹⁰` on correlated parts (`k = 0`) and 1 on stock pieces. -/
def Scale (D : ℕ) : Prop := D = 1 ∨ ∃ k ≤ 64, D = 2 ^ 10 * (Icc 1 k).lcm id
/-- **The sum.** If the shares sum to `D s + ô`, the bare responses sum to the first part of `Z + c ô D⁻¹` for `Z = ∑ ȳ + c s`. So the
sum over honest signers is a function of `Z` and of `ô`. Less the term of `ô` and centred, the sum is `Z` itself where `Z` fits the format. Over all
signers `ô` is `L` times the fraction in steps of `2⁻¹⁰`, for `D = 2¹⁰ L`, and its term is the one that the coordinator subtracts. -/
def Sums : Prop := Nat.Prime 1048573 ∧ ∀ (g D : ℕ) (c : Challenge) (y x : Fin g → Pair) (s o : Pair), Scale D → ∑ i, x i = D • s + o →
  let Z := ∑ i, y i + shift c s
  ∑ i, bare D c (y i) (x i) = modp Z.1 + bare D c 0 o ∧
    (size Z.1 ≤ 524091 → (fun j => ((∑ i, bare D c (y i) (x i) - bare D c 0 o) j).valMinAbs) = Z.1) ∧
    ∀ L (φ : Pair), D = 2 ^ 10 * L → o = L • φ → bare D c 0 o = bare (2 ^ 10) c 0 φ
/-- **One value of a mask.** For ten uniform bytes modulo `p`, the logarithm of the Rényi divergence from uniform at the order `2¹⁴` is at most `2^(-105.1)`. -/
def MaskValue : Prop :=
  renyi 16384 ((unif (B 10)).map fun b => ((le b : ℕ) : Fp)) (unif _) ≤ .ofReal (exp (16383 * 2 ^ (-105.1 : ℝ)))
end RoomLocal
