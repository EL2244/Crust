import Rust.Seed.Funs
import Rust.Std.Bytes
import Seed.Statement.Values

/-!
# Varve's arithmetic and packing refine the model

Values of the field F = Z/3329 travel as 16-bit words below 3329. The claims say that each public function of the
module field but through and equal returns, under the premises that its claim names, with no panic and no overflow, the value that F's arithmetic, the weights of the model's Lagrange
interpolation (Seed.through) and its Hankel product (Seed.hankel) define, and that packing at 12 bits and its
inverse are exact. In f x ⦃ r => P r ⦄ the call f x returns some r for which P r holds.
-/

namespace Refine.Seed

open Aeneas Aeneas.Std Aeneas.Std.WP Finset varve

/-! ## Words as values -/

/-- The field of Varve. -/
abbrev F := ZMod 3329
instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩
/-- A word read as a value of F. -/
def fv {ty : UScalarTy} (x : UScalar ty) : F := (x.val : F)
/-- Words read as values of F. -/
def fvs {ty : UScalarTy} (l : List (UScalar ty)) : List F := l.map fv
/-- Each word is a residue below 3329. -/
def Reduced {ty : UScalarTy} (l : List (UScalar ty)) : Prop := ∀ x ∈ l, x.val < 3329
/-- Words read as a vector of values, indexed by place. -/
def vecOf {ty : UScalarTy} (l : List (UScalar ty)) : Fin l.length → F := fun i => fv l[i]

/-! ## Packing at 12 bits -/

/-- The bytes of values below 4096, two values in three bytes with low bits first; an odd count ends in two bytes. -/
def pack12 : List ℕ → List ℕ
  | a :: b :: l => a % 256 :: (a / 256 % 16 + b % 16 * 16) :: b / 16 % 256 :: pack12 l
  | [a] => [a % 256, a / 256 % 256]
  | [] => []

/-- The number of bytes of n packed values. -/
def packedLen (n : ℕ) : ℕ := n + (n + 1) / 2

/-- The n candidates of 12 bits (16 for a last odd one) that the bytes hold, read as pack12 writes them. -/
def cands (b : List ℕ) (n : ℕ) : List ℕ :=
  (List.range (n / 2)).flatMap (fun i => [b.getD (3 * i) 0 + b.getD (3 * i + 1) 0 % 16 * 256,
      b.getD (3 * i + 1) 0 / 16 + b.getD (3 * i + 2) 0 * 16]) ++
    if n % 2 = 1 then [b.getD (b.length - 2) 0 + b.getD (b.length - 1) 0 * 256] else []

/-- The n values of a packing: none for another length or a value from 3329 on. -/
def unpack12 (b : List ℕ) (n : ℕ) : Option (List ℕ) :=
  if b.length = packedLen n ∧ ∀ v ∈ cands b n, v < 3329 then some (cands b n) else none

/-! ## Interpolation -/

/-- Lagrange's weights that carry values at the points xs to the point x. -/
def lagrange (xs : List F) (x : F) : List F :=
  List.ofFn fun i : Fin xs.length =>
    (∏ l : Fin xs.length with l ≠ i, (x - xs[l])) * (∏ l : Fin xs.length with l ≠ i, (xs[i] - xs[l]))⁻¹

/-! ## The claims -/

/-- Arithmetic of single values: reduction of any 32-bit word, sum, difference, product and inverse. -/
def Arithmetic : Prop :=
  (∀ x, field.reduce x ⦃ r => r.val = x.val % 3329 ⦄) ∧
  (∀ a b, field.add a b ⦃ r => r.val < 3329 ∧ fv r = fv a + fv b ⦄) ∧
  (∀ a b, b.val ≤ a.val + 3329 → field.sub a b ⦃ r => r.val < 3329 ∧ fv r = fv a - fv b ⦄) ∧
  (∀ a b, field.mul a b ⦃ r => r.val < 3329 ∧ fv r = fv a * fv b ⦄) ∧
  ∀ a, field.inverse a ⦃ r => r.val < 3329 ∧ fv r = (fv a)⁻¹ ⦄

/-- Vectors: place by place sums and differences, weighted sums of rows, the Hankel product and Lagrange's weights. -/
def Vectors : Prop :=
  (∀ a b : Slice U16, a.length ≤ b.length →
    field.add_assign a b ⦃ r => Reduced r.val ∧ fvs r.val = List.zipWith (· + ·) (fvs a.val) (fvs b.val) ⦄) ∧
  (∀ a b : Slice U16, a.length ≤ b.length → Reduced b.val →
    field.sub_assign a b ⦃ r => Reduced r.val ∧ fvs r.val = List.zipWith (· - ·) (fvs a.val) (fvs b.val) ⦄) ∧
  (∀ (w : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (which : Slice Usize) (s n : Usize),
    which.length ≤ 387 → which.length ≤ w.length → Reduced w.val → s.val + n.val ≤ Usize.max →
    (∀ k : Fin which.length, which.val[k].val < rows.length ∧
      s.val + n.val ≤ (rows.val[which.val[k].val]!).length ∧
      ∀ i < n.val, (rows.val[which.val[k].val]!).val[s.val + i]!.val < 3329) →
    field.combine w rows which s n ⦃ r => r.length = n.val ∧ Reduced r.val ∧ ∀ i : Fin r.length,
      fv r.val[i] = ∑ k : Fin which.length, fv w.val[k]! * fv (rows.val[which.val[k].val]!).val[s.val + i]! ⦄) ∧
  (∀ (R : Usize) (g x : Slice U16), R.val + x.length ≤ g.length + 1 → Reduced g.val → Reduced x.val →
    field.hankel (R := R) g x ⦃ r => Reduced r.val ∧
      ∀ i : Fin R.val, fv r.val[i]! = _root_.Seed.hankel R.val (vecOf g.val) (vecOf x.val) i ⦄) ∧
  ∀ (xs : Slice U16) (x : U16), Reduced xs.val →
    field.weights xs x ⦃ r => Reduced r.val ∧ fvs r.val = lagrange (fvs xs.val) (fv x) ⦄

/-- Packing: the length, the bytes of values below 4096, and the inverse on values below 3329, which refuses all other bytes. -/
def Packing : Prop :=
  (∀ n : Usize, packedLen n.val ≤ Usize.max → field.packed_len n ⦃ r => r.val = packedLen n.val ⦄) ∧
  (∀ n : Usize, n.val ≤ 2 ^ 40 → field.first n ⦃ r => r.val.map (·.val) = List.range n.val ⦄) ∧
  (∀ (v : Slice U16) (out : alloc.vec.Vec U8), (∀ x ∈ v.val, x.val < 4096) →
    out.length + packedLen v.length ≤ Usize.max →
    field.pack v out ⦃ r => Rust.nats r.val = Rust.nats out.val ++ pack12 (Rust.nats v.val) ⦄) ∧
  ∀ (b : Slice U8) (n : Usize), packedLen n.val ≤ Usize.max →
    field.unpack b n ⦃ r => r.map (fun v => Rust.nats v.val) = unpack12 (Rust.nats b.val) n.val ⦄

/-- The seed that T signers of finalize votes name: the first in the list that t entries or more name, where 32 zero
bytes are no seed. -/
def Named : Prop := ∀ (st : setup.Setup) (signed : Slice (Array U8 32#usize)),
  named st signed ⦃ r => r.map (fun y => Rust.nats y.val) = ((signed.val.map fun y => Rust.nats y.val).find?
    fun y => st.t.val ≤ (signed.val.map fun y => Rust.nats y.val).count y ∧ y ≠ List.replicate 32 0) ⦄

/-- The test of equality, on vectors of any lengths. -/
def Equal : Prop := ∀ a b : Slice U16, field.equal a b ⦃ r => (r = true ↔ a.val = b.val) ⦄

end Refine.Seed
