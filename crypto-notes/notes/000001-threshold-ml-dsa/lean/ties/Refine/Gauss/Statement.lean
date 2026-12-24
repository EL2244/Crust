import Rust.Gauss.Funs
import Rust.Std.Bytes
import Rime.Model.Rows
/-! # The crate gauss computes the model's sampler

The model of Rime fixes a vector of 5 and 6 polynomials, read in 44 lanes. The crate takes l and k polynomials, in
4 (l + k) lanes, so its specification is the same rule at L lanes, on the model's tables. Agrees ties the rule to the model
at 5 and 6. At other sizes the claims here tie the rule to no model, and the tie of Rime at ML-DSA-87 joins it to its model at 7 and 8. How near the values are to Gaussian is a question on
Rime's model, and no claim here. A variance is σ², as a fraction. Each claim on a call says that the call returns, so it
neither panics nor overflows. All files but ext.rs are translated, and Rust.Gauss.Models reads num-bigint as the integers. -/
namespace Refine.Gauss
open Aeneas Aeneas.Std Result gauss Rime.Lemmas.Sampler

abbrev Block := Array U8 136#usize
abbrev Poly := Array I32 256#usize
/-- Coefficient c of polynomial j. -/
def coeff (v : List Poly) (j c : ℕ) : ℤ := ((v[j]!).val[c]!).val
/-- The first n polynomials as one flat vector. -/
def flat (n : ℕ) (v : List Poly) : Common.Vec n ℤ := fun i => coeff v (i.val / 256) (i.val % 256)
/-- The 320 blocks that the model reads. -/
def strings (blocks : List Block) : Rime.Strings := fun i => Rust.fixed 136 (blocks[i.val]!).val

/-! ## The sampler at L lanes -/
/-- Bit p of string i, where each of the 64 strings is per blocks in a row. -/
def bit (per : ℕ) (blocks : List Block) (i p : ℕ) : Bool :=
  decide (i < 64 ∧ p < 1088 * per) && ((blocks[per * i + p / 1088]!).val[p / 8 % 136]!).val.testBit (p % 8)
section
variable (L : ℕ) (X : ℕ → Bool)
/-- The cell of the table that lane g reads, and the high 36 and low 60 bits that it compares with the threshold. -/
def index (g : ℕ) : ℕ := bitsNat X (fun t => L * t + g) 8
def high (g : ℕ) : ℕ := bitsNat X (fun t => L * (9 + t) + g) 36
def low (g : ℕ) : ℕ :=
  bitsNat (fun t => (X (45 * L + t) ^^ X (45 * L + 60 + g + t)) ^^ X (46 * L + 119 + 2 * g + t)) id 60
/-- The value of lane g: a signed size from the table, and the ladder on the bits rung. -/
def lane (B : Blk) (g : ℕ) (rung : ℕ → Bool) : ℤ :=
  2 ^ B.m.length * (magOf B (index L X g) (high L X g) (low L X g) : ℤ) * (1 - 2 * (if X (8 * L + g) then 1 else 0))
    + ladSum B.m rung - half B.m
/-- The high bits of lane g equal those of its threshold. -/
def tied (B : Blk) (g : ℕ) : Bool := decide ((high L X g : ℤ) = Int.fdiv (B.thr.getD (index L X g) 0) (2 ^ 60))
end
section
variable (l k : ℕ) (X : ℕ → ℕ → Bool) (B₁ B₂ : Blk)
/-- Coefficient c of polynomial j of the first part, and of the second. It comes from string c mod 64. -/
def first (j c : ℕ) : ℤ :=
  lane (4 * (l + k)) (X (c % 64)) B₁ (4 * j + c / 64) fun r =>
    X (c % 64) (48 * (4 * (l + k)) + 177 + 4 * l * r + (4 * j + c / 64))
def second (j c : ℕ) : ℤ :=
  lane (4 * (l + k)) (X (c % 64)) B₂ (4 * l + (4 * j + c / 64)) fun r =>
    X (c % 64) (48 * (4 * (l + k)) + 177 + 4 * l * B₁.m.sum + 4 * k * r + (4 * j + c / 64))
/-- A draw fails if four lanes of one string tie. -/
def fails : Bool := (List.range 64).any fun i => decide (4 ≤
  ((List.range (4 * (l + k))).filter fun g => tied (4 * (l + k)) (X i) (if g < 4 * l then B₁ else B₂) g).length)
end

/-! ## The claims -/
/-- A variance (num, den) from 1/4 to 496 * 4^12. -/
def Allowed (v : ℕ × ℕ) : Prop := 0 < v.2 ∧ v.2 ≤ 4 * v.1 ∧ v.1 ≤ 496 * 4 ^ 12 * v.2
/-- What Shape::new asks of its arguments. -/
def Fits (v₁ v₂ : ℕ × ℕ) (l k : ℕ) : Prop := Allowed v₁ ∧ Allowed v₂ ∧ 11 ≤ l + k ∧ l + k ≤ 15 ∧
  (ladder v₂.1 v₂.2).length ≤ 10 ∧
  48 * (4 * (l + k)) + 177 + 4 * (l * (ladder v₁.1 v₁.2).sum + k * (ladder v₂.1 v₂.2).sum) ≤ 1088 * ((l + k) / 2)
instance (v : ℕ × ℕ) : Decidable (Allowed v) := by unfold Allowed; infer_instance
instance (v₁ v₂ : ℕ × ℕ) (l k : ℕ) : Decidable (Fits v₁ v₂ l k) := by unfold Fits; infer_instance
/-- The flag and both parts are those of the sampler on the blocks, and each value is within the bound of its variance,
which is below 2^21. -/
structure Drawn (v₁ v₂ : ℕ × ℕ) (l k : ℕ) (blocks : List Block) (good : Bool) (one two : List Poly) : Prop where
  lengths : one.length = l ∧ two.length = k
  flag : good = !fails l k (bit ((l + k) / 2) blocks) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2)
  one_eq : ∀ j < l, ∀ c < 256, coeff one j c = first l k (bit ((l + k) / 2) blocks) (blk v₁.1 v₁.2) j c
  two_eq : ∀ j < k, ∀ c < 256, coeff two j c = second l k (bit ((l + k) / 2) blocks) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) j c
  one_le : bound v₁.1 v₁.2 < 2 ^ 21 ∧ ∀ j < l, ∀ c < 256, |coeff one j c| ≤ bound v₁.1 v₁.2
  two_le : bound v₂.1 v₂.2 < 2 ^ 21 ∧ ∀ j < k, ∀ c < 256, |coeff two j c| ≤ bound v₂.1 v₂.2
/-- Shape::new makes a shape for all arguments that fit, and a shape draws on all blocks of its length. -/
def Samples : Prop := ∃ IsShape : Shape → ℕ × ℕ → ℕ × ℕ → ℕ → ℕ → Prop,
  (∀ (one two : U64 × U64) (l k : Usize), Fits (one.1.val, one.2.val) (two.1.val, two.2.val) l.val k.val →
    Shape.new one two l k ⦃ s => IsShape s (one.1.val, one.2.val) (two.1.val, two.2.val) l.val k.val ⦄) ∧
  ∀ s v₁ v₂ l k, IsShape s v₁ v₂ l k → Shape.blocks s ⦃ n => n.val = 64 * ((l + k) / 2) ⦄ ∧
    ∀ (blocks : Slice Block) (one two : Slice Poly), blocks.val.length = 64 * ((l + k) / 2) → one.val.length = l →
      two.val.length = k → Shape.sample s blocks one two ⦃ r => Drawn v₁ v₂ l k blocks.val r.1 r.2.1.val r.2.2.val ⦄
/-- What Planes::new asks of its arguments, and the number of words that a draw reads. -/
def words (v : ℕ × ℕ) (l : ℕ) : ℕ := 48 * (4 * l) + 177 + 4 * l * (ladder v.1 v.2).sum
def FitsPlanes (v : ℕ × ℕ) (l : ℕ) : Prop := Allowed v ∧ 1 ≤ l ∧ l ≤ 15 ∧ words v l ≤ 7616
instance (v : ℕ × ℕ) (l : ℕ) : Decidable (FitsPlanes v l) := by unfold FitsPlanes; infer_instance
/-- Bit p of string i is bit i of word p, among the first n words. -/
def column (n : ℕ) (w : List U64) (i p : ℕ) : Bool := decide (p < n) && (w[p]!).val.testBit i
/-- Planes draws one part by the same rule, from words that hold one bit of each string. -/
def SamplesPlanes : Prop := ∃ IsPlanes : gauss.Planes → ℕ × ℕ → ℕ → Prop,
  (∀ (v : U64 × U64) (l : Usize), FitsPlanes (v.1.val, v.2.val) l.val →
    Planes.new v l ⦃ s => IsPlanes s (v.1.val, v.2.val) l.val ⦄) ∧
  ∀ s v l, IsPlanes s v l → Planes.words s ⦃ n => n.val = words v l ⦄ ∧
    ∀ (w : Slice U64) (out : Slice Poly), words v l ≤ w.val.length → out.val.length = l → Planes.sample s w out ⦃ r =>
      r.2.val.length = l ∧ r.1 = (!fails l 0 (column (words v l) w.val) (blk v.1 v.2) (blk v.1 v.2)) ∧ ∀ j < l, ∀ c < 256,
        coeff r.2.val j c = first l 0 (column (words v l) w.val) (blk v.1 v.2) j c ∧ |coeff r.2.val j c| ≤ bound v.1 v.2 ⦄
/-- At 5 and 6 polynomials a draw is the model's. -/
def Agrees : Prop := ∀ v₁ v₂ blocks good one two, Drawn v₁ v₂ 5 6 blocks good one two →
  Rime.gaussianSample v₁ v₂ (strings blocks) = if good then some (flat 5 one, flat 6 two) else none
/-- The variances of a piece's shape. Rows of stock pieces make a shape at 1/4, which they do not read. -/
def pieceWidths : Rime.PieceDist → (ℕ × ℕ) × (ℕ × ℕ)
  | .gauss v₁ v₂ => ((v₁, 256), (v₂, 256)) | .uniform => ((64, 256), (64, 256))
/-- The shapes of nonces and pieces fit at all rows of the model, and so does the open form's blur. -/
def Rows : Prop :=
  (∀ ρ ∈ Rime.rows, Fits (32 * ρ.V, 1) (ρ.V, 1) 5 6 ∧ Fits (pieceWidths ρ.dist).1 (pieceWidths ρ.dist).2 5 6) ∧
  (∀ ℓ ∈ Rime.lines, Fits (pieceWidths ℓ.dist).1 (pieceWidths ℓ.dist).2 5 6 ∧ ∀ P ∈ ℓ.places, Fits (32 * P.V, 1) (P.V, 1) 5 6) ∧
  Fits (2 ^ 32 - 16, 1) (2 ^ 28, 1) 5 6
def Claim : Prop := Samples ∧ SamplesPlanes ∧ Agrees ∧ Rows
end Refine.Gauss
