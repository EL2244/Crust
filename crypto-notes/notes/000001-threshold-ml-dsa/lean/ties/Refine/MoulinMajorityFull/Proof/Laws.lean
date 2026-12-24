import Rust.MoulinMajorityFull.Types.Field
import Rust.Std.SpecFuns
/-! # The laws of the traits Scalar and Element

The trait Scalar of field.rs holds what the deal, the tests of degree and the wire format need of a prime field. Laws
I m says that the calls of the instance I compute in ZMod m on good values. A function that is generic over Scalar is
proved once under Laws, and then read in either field (Proof.FieldFp and Proof.FieldFq). ElemLaws does the same for
the extension fields. Main.BaseField states both for the code's types: degrees 8 and 16 mod P, and 16 and 32 mod q.

*Limits.* dot is exact for fewer than 2^32 places. residue returns on each word, and the laws say nothing of its value
at or above m. The laws of arithmetic say nothing of values that are not good. -/
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_majority_full

/-- The sum in ZMod m of the products of two lists, place by place, over the places of the shorter. -/
def dotOf {F : Type} {m : ℕ} (val : F → ZMod m) (a b : List F) : ZMod m :=
  ∑ i ∈ range (min a.length b.length), (a.map val).getD i 0 * (b.map val).getD i 0

/-- The calls of an instance of Scalar compute in ZMod m on good values, and give good values. The inverse of zero is
zero. -/
structure Laws {F : Type} (I : field.Scalar F) (m : ℕ) where
  /-- The element of ZMod m for which a value stands. -/
  val : F → ZMod m
  /-- The values on which the laws hold. No two of them stand for one element. -/
  good : F → Prop
  inj : ∀ {a b}, good a → good b → val a = val b → a = b
  modulus : I.MODULUS ⦃ r => r.val = m ⦄
  bits : I.BITS ⦃ r => 2 ^ (r.val - 1) < m ∧ m < 2 ^ r.val ⦄
  zero : I.ZERO ⦃ r => good r ∧ val r = 0 ⦄
  one : I.ONE ⦃ r => good r ∧ val r = 1 ⦄
  default : I.coredefaultDefaultInst.default ⦃ r => good r ∧ val r = 0 ⦄
  add : ∀ a b, good a → good b → I.coreopsarithAddInst.add a b ⦃ r => good r ∧ val r = val a + val b ⦄
  sub : ∀ a b, good a → good b → I.coreopsarithSubInst.sub a b ⦃ r => good r ∧ val r = val a - val b ⦄
  mul : ∀ a b, good a → good b → I.coreopsarithMulInst.mul a b ⦃ r => good r ∧ val r = val a * val b ⦄
  neg : ∀ a, good a → I.coreopsarithNegInst.neg a ⦃ r => good r ∧ val r = - val a ⦄
  inv : ∀ a, good a → I.inv a ⦃ r => good r ∧ val r = (val a)⁻¹ ⦄
  reduce : ∀ x : U64, I.reduce x ⦃ r => good r ∧ val r = (x.val : ZMod m) ⦄
  residue : ∀ x : U64, x.val < m → I.residue x ⦃ r => good r ∧ val r = (x.val : ZMod m) ⦄
  residue_any : ∀ x : U64, I.residue x ⦃ _ => True ⦄
  dot : ∀ a b : Slice F, (∀ x ∈ a.val, good x) → (∀ x ∈ b.val, good x) → min a.val.length b.val.length < 2 ^ 32 →
    I.dot a b ⦃ r => good r ∧ val r = dotOf val a.val b.val ⦄
  value : ∀ a, good a → I.value a ⦃ r => r.val = (val a).val ⦄
  small : ∀ x : I64, I.small x ⦃ r => good r ∧ val r = (x.val : ZMod m) ⦄
  eq : ∀ a b, I.corecmpPartialEqInst.eq a b ⦃ r => (r = true ↔ a = b) ⦄
  ne : ∀ a b, I.corecmpPartialEqInst.ne a b ⦃ r => (r = true ↔ a ≠ b) ⦄
  clone : ∀ a, I.coremarkerCopyInst.cloneInst.clone a = ok a

/-- The calls of an instance of Element compute on good values in a field K of degree d over ZMod m. value gives one
coefficient, and read forms element i from the d values that start at place d i. -/
structure ElemLaws {F W : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (E : field.Element W F)
    (K : Type) [_root_.Field K] [Algebra (ZMod m) K] (d : ℕ) where
  /-- The element of K for which a value stands. -/
  val : W → K
  /-- The values on which the laws hold. No two of them stand for one element. -/
  good : W → Prop
  /-- The d coefficients of an element of K, as a linear bijection. -/
  coords : K ≃ₗ[ZMod m] (Fin d → ZMod m)
  inj : ∀ {a b}, good a → good b → val a = val b → a = b
  degree : E.DEGREE ⦃ r => r.val = d ⦄
  zero : E.zero ⦃ r => good r ∧ val r = 0 ⦄
  one : E.one ⦃ r => good r ∧ val r = 1 ⦄
  add : ∀ a b, good a → good b → E.coreopsarithAddInst.add a b ⦃ r => good r ∧ val r = val a + val b ⦄
  sub : ∀ a b, good a → good b → E.coreopsarithSubInst.sub a b ⦃ r => good r ∧ val r = val a - val b ⦄
  mul : ∀ a b, good a → good b → E.coreopsarithMulInst.mul a b ⦃ r => good r ∧ val r = val a * val b ⦄
  read : ∀ (values : Slice F) (i : Usize) (h : d * i.val + d ≤ values.val.length), (∀ x ∈ values.val, L.good x) →
    E.read values i ⦃ r => good r ∧
      ∀ c : Fin d, coords (val r) c = L.val (values.val[d * i.val + c.val]'(by have := c.isLt; omega)) ⦄
  value : ∀ w (c : Usize) (h : c.val < d), good w →
    E.value w c ⦃ r => L.good r ∧ L.val r = coords (val w) ⟨c.val, h⟩ ⦄
  values : ∀ w, good w → E.values w ⦃ s => ∃ h : s.val.length = d,
    ∀ c : Fin d, L.good (s.val[c.val]'(by omega)) ∧ L.val (s.val[c.val]'(by omega)) = coords (val w) c ⦄
  eq : ∀ a b, E.corecmpPartialEqInst.eq a b ⦃ r => (r = true ↔ a = b) ⦄
  clone : ∀ a, E.coremarkerCopyInst.cloneInst.clone a = ok a
end Refine.MoulinMajorityFull
