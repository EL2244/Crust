import Refine.MoulinMajorityFull.Proof.PlanBits
/-! # What identification needs of a scalar type, and its steps in one field

identify.rs is generic in the trait Scalar. Arith states the laws that the proofs use of an instance, and the other
definitions state fitting and decoding in one field. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Plan
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Polynomial moulin_majority_full

/-- The calls of the instance I of Scalar compute in the field K. On good values each arithmetic call returns a good value
with the right element, inv for an element other than 0 and small for 0 to 255. Good values with one element are
equal, the tests of equality and clone are exact on all values, and the numbers 0 to 255 differ in K. -/
structure Arith {F : Type} (I : field.Scalar F) (K : Type) [_root_.Field K] where
  /-- The element of K that a value stands for. -/
  val : F → K
  /-- The values on which the laws hold. -/
  good : F → Prop
  inj : ∀ {a b}, good a → good b → val a = val b → a = b
  zero : I.ZERO ⦃ r => good r ∧ val r = 0 ⦄
  one : I.ONE ⦃ r => good r ∧ val r = 1 ⦄
  add : ∀ a b, good a → good b → I.coreopsarithAddInst.add a b ⦃ r => good r ∧ val r = val a + val b ⦄
  sub : ∀ a b, good a → good b → I.coreopsarithSubInst.sub a b ⦃ r => good r ∧ val r = val a - val b ⦄
  mul : ∀ a b, good a → good b → I.coreopsarithMulInst.mul a b ⦃ r => good r ∧ val r = val a * val b ⦄
  neg : ∀ a, good a → I.coreopsarithNegInst.neg a ⦃ r => good r ∧ val r = - val a ⦄
  inv : ∀ a, good a → val a ≠ 0 → I.inv a ⦃ r => good r ∧ val r = (val a)⁻¹ ⦄
  small : ∀ x : I64, 0 ≤ x.val → x.val ≤ 255 → I.small x ⦃ r => good r ∧ val r = (x.val : K) ⦄
  eq : ∀ a b, I.corecmpPartialEqInst.eq a b = ok (decide (a = b))
  ne : ∀ a b, I.corecmpPartialEqInst.ne a b = ok (decide (a ≠ b))
  clone : ∀ a, I.coremarkerCopyInst.cloneInst.clone a = ok a
  apart : Set.InjOn (Nat.cast : ℕ → K) (Set.Iic 255)
variable {F K : Type} {I : field.Scalar F} [_root_.Field K] (A : Arith I K)
/-- Each entry of the list is good. -/
def Arith.Good (l : List F) : Prop := ∀ a ∈ l, A.good a
/-- The polynomial over K with these coefficients, from the constant up. -/
def Arith.poly (l : List F) : K[X] := ∑ k ∈ range l.length, C ((l.map A.val).getD k 0) * X ^ k
/-- The points (xs i, ys i) over K, as many as the shorter list holds. -/
def Arith.pts (xs ys : List F) : List (K × K) := (xs.map A.val).zip (ys.map A.val)
def Arith.col (listed : List U8) (points : List F) (s : ℕ) : K := (points.map A.val).getD ((nums listed).idxOf s) 0

def placed (listed : List U8) (places : List Usize) : List ℕ := places.map fun p => (nums listed).getD p.val 0
/-- The parties rise strictly, from 1 or above. -/
def Rising (listed : List U8) : Prop := (0 :: nums listed).Pairwise (· < ·)
def Within (count : ℕ) (places : List Usize) : Prop := places.Nodup ∧ ∀ p ∈ places, p.val < count
def Fits (f : ℕ) (Y : List ℕ) (v : ℕ → K) : Prop := ∃ a : K[X], a.natDegree ≤ f ∧ ∀ s ∈ Y, a.eval (s : K) = v s
def offK (a : K[X]) (v : ℕ → K) (S : List ℕ) : List ℕ := S.filter fun s => a.eval (s : K) ≠ v s
def decodeK (f : ℕ) (v : ℕ → K) (Y : List ℕ) : Option K[X] :=
  if h : f < Y.length ∧ ∃ a : K[X], a.natDegree ≤ f ∧ (offK a v Y).length ≤ (Y.length - f - 1) / 2 then some h.2.choose else none
def offOf (f need : ℕ) (v : ℕ → K) (S Y : List ℕ) : List ℕ :=
  (decodeK f v Y).elim [] fun a => if Y.length - (offK a v Y).length < need then [] else offK a v S
end Refine.MoulinMajorityFull.Plan
