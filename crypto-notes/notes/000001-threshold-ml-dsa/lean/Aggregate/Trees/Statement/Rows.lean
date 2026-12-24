import Aggregate.Circuit.Statement.Fidelity.Runs
import Aggregate.Descent.Statement.Tuples
import Aggregate.Trees.Statement.Gadgets

/-!
# What the rules of the tree's circuits force

A statement is read as numbers below 2^64, one for each word. The claims say that words which meet the rows of a wrap,
of a join or of the outer circuit have the relations on tuples of section 3 of proofs/aggregate-tree.md, and for the last two those
on levels and public values. The level and the ties of a wrap are part of `MiddleFidelity`.
-/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Tree.Rec Aggregate.Descent
open Aggregate.Iop.Fields (K)

/-! ## Reading a statement -/

/-- A digest sum has 64 integers in each of 172 columns. -/
abbrev DigestSum := Fin 172 → Fin 64 → ℕ
/-- The number with the bits `f 0`, `f 1` and so on, up to `f (n - 1)`. -/
def number (n : ℕ) (f : ℕ → Bool) : ℕ := ∑ e ∈ range n, (f e).toNat * 2 ^ e

variable (c : Size) (w : ℕ → ℕ)
/-- The set with the bitmap in the `n` words from place `a` on. -/
def setAt (a n : ℕ) : Finset ℕ := {i ∈ range (64 * n) | (w (a + i / 64)).testBit (i % 64)}
/-- Tuple `r` of a middle statement. -/
def tupleAt (r : Bool) : Written ℕ DigestSum :=
  ⟨setAt w (c.bitmap r) c.words, w (c.signers r), w (c.proofs r),
    fun j l => number (height j) fun e => (w (c.sum r + spot j e)).testBit l⟩
/-- The key of the middle system, which stands at place `key`, the root of the key list, the salt and the message. -/
def publicAt (key : ℕ) : List ℕ :=
  (List.range' key 7 ++ List.range' 9 14 ++ List.range' c.message 27).map w
/-- The levels of middle proofs. -/
def IsLevel (v : ℕ) : Prop := v % 2 = 1 ∧ 65 ≤ v ∧ v ≤ 127

/-- The digest sum of one digest with the words `d`. A block of 16 words holds four planes of 256 coefficients. -/
def sumOf (d : ℕ → ℕ) : DigestSum := fun ⟨j, _⟩ ⟨l, _⟩ =>
  let plane (start e : ℕ) := (d (start + 16 * (e / 4) + 4 * (j % 4) + l % 4)).testBit (4 * (l / 4) + e % 4)
  if j < 64 then number 11 (plane (128 * (j / 4))) + 2046 * (plane (128 * (j / 4)) 11).toNat
  else if j < 128 then
    number 19 (fun e => plane (128 * (j / 4 - 16)) (12 + e)) + 523895 * (plane (128 * (j / 4 - 16)) 31).toNat
  else number 19 (plane (2048 + 80 * (j / 4 - 32))) + 523895 * (plane (2048 + 80 * (j / 4 - 32)) 19).toNat

/-! ## The relations -/

/-- A wrap of an inner proof in shard `u`, with the bitmap words `b`, the digest words `d` and the count `s`, which includes
16 spare slots. -/
def Wraps (u : ℕ) (b d : ℕ → ℕ) (s : ℕ) : Prop :=
  tupleAt c w false = ⟨(setAt b 0 (2 ^ c.ln / 64)).image (u * 2 ^ c.ln + ·), s - 16, 1, sumOf d⟩ ∧ 17 ≤ s ∧
    tupleAt c w true = ⟨∅, 0, 0, 0⟩
/-- A join of the statements `x` and `y`, straight or crossed. -/
def Joins (x y : ℕ → ℕ) (crossed : Bool) : Prop :=
  IsLevel (w 1) ∧ (∀ k ∈ [x, y], IsLevel (k 1) ∧ k 1 < w 1 ∧ publicAt c k 2 = publicAt c w 2) ∧ ∀ r,
    let t₁ := tupleAt c x r; let t₂ := tupleAt c y (r ^^ crossed)
    tupleAt c w r = ⟨t₁.set ∪ t₂.set, t₁.cs + t₂.cs, t₁.ci + t₂.ci, t₁.digest + t₂.digest⟩ ∧ Disjoint t₁.set t₂.set ∧
      t₁.cs + t₂.cs ≤ 6048 ∧ t₁.ci + t₂.ci ≤ 64
/-- The outer statement over the statements `xs`. Its signers are those of all their tuples. -/
def Unites (xs : List (ℕ → ℕ)) : Prop :=
  (∀ x ∈ xs, IsLevel (x 1) ∧ x 1 ≤ w c.bound ∧ publicAt c x 2 = publicAt c w c.lowerKey) ∧
    ∀ i, i ∈ setAt w 216 c.words ↔ ∃ x ∈ xs, ∃ r, i ∈ (tupleAt c x r).set

/-! ## The claims -/

variable {R : Type} [Field R] [Algebra K R] (X : Model K R) (σ : ℕ → K)
/-- The numbers that the own statement and a list of forms hold. -/
def stated (i : ℕ) : ℕ := Ran.num (σ (stmt i))
@[inherit_doc stated] def held (l : List (Lc R)) (i : ℕ) : ℕ := Ran.num (vk σ (l.getD i []))
/-- The three classes. -/
def classes : List Size := [⟨8, 8⟩, ⟨10, 10⟩, ⟨14, 10⟩]

/-- **The rules force the relations,** in each model whose words are those of the field. The digits of the shard's
number are bits, lowest first. -/
def Rules : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (lb : R → ℕ → R) (σ : ℕ → K), Laws X lb →
    (∀ n < 2 ^ 64, X.wd n = Fields.word n) → ∀ c ∈ classes,
    (∀ digits bits clear count, Spec X σ (wrapRules X.O c digits bits clear count) fun _ =>
      (∀ d ∈ digits ++ bits, ∃ v, d = var X.O v) → (∀ d ∈ digits, ev σ d * ev σ d = ev σ d) →
      digits.length = c.height → bits.length = 2 ^ c.ln / 64 →
      Wraps c (stated σ) (number c.height fun e => held σ digits e = 1) (held σ bits) (held σ clear) (held σ [count] 0)) ∧
    (∀ x y, Spec X σ (joinRules X.O c x y) fun sw => Joins c (stated σ) (held σ x) (held σ y) (held σ [sw] 0 = 1)) ∧
    ∀ x ys, Spec X σ (outerRules X.O c x ys) fun _ => (∀ k ∈ x :: ys, ∀ a ∈ k, InK σ a) →
      Unites c (stated σ) ((x :: ys).map (held σ))

end Aggregate.Tree
