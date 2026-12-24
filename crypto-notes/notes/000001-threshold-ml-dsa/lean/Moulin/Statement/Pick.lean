import Moulin.Statement.Test
import Moulin.Statement.Lift
/-! # The public offset and the pick

Once the rounded commitment `w~` is open, everyone tries 8,192 public offsets `o` of the nonce. Each moves `w~` by `A o`,
and a score prefers offsets that leave few coefficients near an edge of HighBits, since these cost hints. The 16 best
offsets are hashed in order, and the first whose challenge passes the filter is the pick. All of this is public.
`Moulin.IdealSigner` runs the pick at each commitment. -/
noncomputable section
namespace Moulin
open Common Finset Classical

/-- Column `j` of `A`. -/
def column (A : Mat) (j : Fin 5) : Vec 6 Fq := fun c => A c.divNat j c.modNat
/-- The rounded commitment under offset number `k`, which is `o = (X^k, X^⌊k/512⌋, 0, 0, 0)`. -/
def offsetBy (A : Mat) (w : Digits) (k : Fin 8192) : Digits :=
  w + phase (rot (k.val : ZMod 512) (column A 0)) + phase (rot (k.val / 512 : ℕ) (column A 1))
/-- The score sums the squared depths of the coefficients that lie within 122 steps of an edge of their bucket. -/
def score (w : Digits) : ℤ := ∑ i, max 0 ((122 : ℤ) - 512 + |(((w i).val + 512) % 1024 : ℕ) - (512 : ℤ)|) ^ 2
/-- The offset of rank `j`, by rising score and then by number. -/
def ranked (A : Mat) (w : Digits) (j : Fin 16) : Fin 8192 :=
  let f k := score (offsetBy A w k)
  ((List.finRange 8192).mergeSort fun k k' => f k < f k' ∨ f k = f k' ∧ k ≤ k').getD j 0
/-- The input `μ ‖ w₁` of `H` for the offset of rank `j`. -/
def hashPoint (A : Mat) (mu : Bytes) (w : Digits) (j : Fin 16) : Bytes := mu ++ w1Encode (bucket (offsetBy A w (ranked A w j)))
/-- The first of 16 challenges that passes the filter. -/
def firstPassing (c : Fin 16 → Poly) : Option (Fin 16) := (List.finRange 16).find? fun j => decide (Filter (c j))
/-- The pick: the number of the offset, the commitment hash `c~` and the challenge `c`. -/
structure Pick where (offset : Fin 8192) (ct : Bytes) (c : Poly)
/-- The pick for `μ` and the rounded commitment `w`, with 32 calls of `H`, or none if no challenge passes. -/
def pick {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (A : Mat) (mu : Bytes) (w : Digits) : M (Option Pick) := do
  let ct ← each 16 fun j => take 48 <$> hash (hashPoint A mu w j); let c ← each 16 fun j => sampleInBall <$> hash (ct j)
  pure ((firstPassing c).map fun j => ⟨ranked A w j, ct j, c j⟩)
end Moulin
