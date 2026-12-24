import MoulinTracked.Signer.Statement.Kit
import Moulin.Statement.Pick
/-! # Three parameter sets, and the pick with a centred row

A key for blocks belongs to one of three key sets, the low digits 4, 5 and 6 of `proofs/block-sessions.md`. Key set 4 meets two parameter sets, and
each of its blocks picks with a centred row on a public file. Key sets 5 and 6 meet one parameter set each and keep the plain pick of
`Moulin.Statement.Pick`. The nonce and the noise are those of lines in 18 directions. -/
noncomputable section
namespace BlockSigner
open Common Moulin Finset Classical Function
open MoulinTracked.Signer (lines18)

/-! ## Parameter sets -/
/-- The three rows of Table 1 of `proofs/block-sessions.md`. -/
inductive Params | first | second | third
  deriving DecidableEq
namespace Params
/-- Scales, window, the bound `B` and the dithers. -/
def row : Params → Row
  | first => ⟨4, 16, 1080660820728, 11192940545858, 0.041594, (20, 715 * 2 ^ 44), (19, 1091 * 2 ^ 41)⟩
  | second => ⟨5, 20, 1348691429588, 10692616742653, 0.051993, (20, 715 * 2 ^ 44), (19, 925 * 2 ^ 41)⟩
  | third => ⟨6, 24, 1616696263796, 10192341052131, 0.062391, (20, 658 * 2 ^ 44), (19, 754 * 2 ^ 41)⟩
/-- The lifts `Λ_j = (P - 1)/(2 g_j q)`. -/
def lift₁ : Params → ℕ | first => 245760 | second => 196608 | third => 163840
def lift₂ : Params → ℕ | first => 61440 | second => 49152 | third => 40960
end Params
/-- The noise `E`, at the thresholds of lines. -/
def noise : Coin → ℕ := @MoulinTracked.Signer.noise lines18
/-- `p₀(v)`, the public probability of acceptance at a parameter set. It reads no key. -/
def publicChance (k : Params) (v : Fp) : ℝ := @MoulinTracked.Signer.density lines18 *
  ∑ y : Fp with Accepts k.row v (v - y), Real.exp (-(y.val : ℝ) / (6 * MoulinTracked.Rejection.source18.variance))
/-- The low digit of the byte that names the key set. -/
inductive KeySet | four | five | six
  deriving DecidableEq
/-- The parameter sets that a key meets. -/
def KeySet.sets : KeySet → Finset Params | four => {.first, .second} | five => {.second} | six => {.third}

/-! ## The pick -/
/-- A rule of centring: `Centre` reads the file, the matrix and row 0 of the rounded commitment, and `v₀, v₁` read the file. These are
any functions, with no draw and no call of an oracle. A file is any string of bytes, and a polynomial is read modulo `q`. -/
structure Rule where
  centre : Bytes → Mat → (Fin 256 → ZMod (2 ^ 14)) → Poly
  (v₀ v₁ : Bytes → Poly)
/-- Row 0 of the rounded commitment. -/
def rowZero (w : Digits) (i : Fin 256) : ZMod (2 ^ 14) := w (i.castLE (by decide))
variable (D : KeySet) (R : Rule) (file : Bytes) (A : Mat) (w : Digits)
/-- Step 1 with the centred row: `w + rd(u a₀) + rd(X^e v₀ a₀) + rd(X^e' (v₁ a₀ + a₁))` for `k = e + 512 e'`. -/
def Rule.moved (k : Fin 8192) : Digits :=
  w + phase (scale (R.centre file A (rowZero w)) (column A 0)) + phase (rot (k.val : ZMod 512) (scale (R.v₀ file) (column A 0))) +
    phase (rot (k.val / 512 : ℕ) (scale (R.v₁ file) (column A 0) + column A 1))
/-- Step 1 at a key set. Only key set 4 reads the rule and the file. -/
def moved : Fin 8192 → Digits := if D = .four then R.moved file A w else offsetBy A w
variable (p : Fin 8192 → Digits)
/-- Step 2, on the values `p k` of step 1: the offset of rank `j`, by rising score and then by number. -/
def ranked (j : Fin 16) : Fin 8192 :=
  ((List.finRange 8192).mergeSort fun k k' => score (p k) < score (p k') ∨ score (p k) = score (p k') ∧ k ≤ k').getD j 0
/-- The input `μ ‖ w₁` of `H` for the offset of rank `j`. These 16 inputs are the points of an opening. -/
def point (mu : Bytes) (j : Fin 16) : Bytes := mu ++ w1Encode (bucket (p (ranked p j)))
/-- At key set 4, two of the 16 values `w₁` are equal. -/
def Repeats : Prop := D = .four ∧ ¬ Injective fun j => bucket (p (ranked p j))
/-- Step 3. An opening that repeats has no pick and calls no hash. -/
def pick {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (mu : Bytes) : M (Option Pick) :=
  if Repeats D p then pure none else do
    let ct ← each 16 fun j => take 48 <$> hash (point p mu j); let c ← each 16 fun j => sampleInBall <$> hash (ct j)
    pure ((firstPassing c).map fun j => ⟨ranked p j, ct j, c j⟩)
end BlockSigner
