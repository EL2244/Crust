import Rust.MoulinCore.Funs
import MoulinHelped.Model.Program
import MoulinHelped.Proof.Game.Field
open Common Moulin.Proof.Nonce
/-! # Words read as values of the fields -/
noncomputable section
namespace Refine.Helped
section
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_core
/-- A word read as a value mod P, and the test that it is the least residue. -/
def fpOf (x : U64) : Moulin.Fp := (x.val : Moulin.Fp)
def FpOk (x : U64) : Prop := x.val < Moulin.P
/-- The same mod q. -/
def fqOf (x : U32) : Fq := (x.val : Fq)
def FqOk (x : U32) : Prop := x.val < q
/-- The sum of the products of two lists, place by place, over the shorter one. -/
def dotOf {F : Type} {m : ℕ} (val : F → ZMod m) (a b : List F) : ZMod m :=
  ∑ i ∈ range (min a.length b.length), (a.map val).getD i 0 * (b.map val).getD i 0
/-- The calls of an instance of Scalar compute in ZMod m on the good values.
A function that is generic over Scalar is proved once under these laws. dot is exact below 2^32 places. -/
structure Laws {F : Type} (I : field.Scalar F) (m : ℕ) where
  val : F → ZMod m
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
/-- The calls of an instance of Element compute in a field K over ZMod m, whose elements have d values by coords. -/
structure ElemLaws {F W : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (E : field.Element W F)
    (K : Type) [_root_.Field K] [Algebra (ZMod m) K] (d : ℕ) where
  val : W → K
  good : W → Prop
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
end
namespace Extension
open Polynomial
variable {F : Type} [Field F] (a : F) (d : ℕ) [NeZero d]
/-- The ring F[Z]/(Z^d - a). -/
abbrev Root := AdjoinRoot (X ^ d - C a : F[X])
/-- The basis 1, Z, ..., Z^(d - 1), and the d values of an element. -/
def basis : Module.Basis (Fin d) F (Root a d) :=
  (AdjoinRoot.powerBasis' (monic_X_pow_sub_C a (NeZero.ne d))).basis.reindex (finCongr natDegree_X_pow_sub_C)
def vals : Root a d ≃ₗ[F] (Fin d → F) := (basis a d).equivFun
end Extension
section
open Polynomial MoulinMajority.Check
namespace Small
instance : Fact (Irreducible (X ^ 4 - C 7 : Moulin.Fp[X])) := ⟨two_pow_irreducible no_root 1⟩
instance : Fact (Irreducible (X ^ 8 - C 5 : Fq[X])) := ⟨two_pow_irreducible MoulinMajority.no_root5 2⟩
/-- The fields of the shared crate's types F4 and F8: F_P[Z]/(Z^4 - 7) and F_q[Z]/(Z^8 - 5). -/
abbrev F4 := Extension.Root (7 : Moulin.Fp) 4
abbrev F8 := Extension.Root (5 : Fq) 8
abbrev vals4 : F4 ≃ₗ[Moulin.Fp] (Fin 4 → Moulin.Fp) := Extension.vals 7 4
abbrev elem4 : (Fin 4 → Moulin.Fp) ≃ₗ[Moulin.Fp] F4 := vals4.symm
abbrev vals8 : F8 ≃ₗ[Fq] (Fin 8 → Fq) := Extension.vals 5 8
end Small
end
section
open Aeneas Aeneas.Std
open Refine.Helped.Small (elem4 vals4)
/-- An array of four or eight words read as an element, with the test that each word is a least residue. -/
def f4Of (x : Array U64 4#usize) : Small.F4 :=
  elem4 fun i => fpOf (x.val.get ⟨i.val, by simp [x.property]⟩)
def F4Ok (x : Array U64 4#usize) : Prop := ∀ i : Fin 4, FpOk (x.val.get ⟨i.val, by simp [x.property]⟩)
def f8Of (x : Array U32 8#usize) : Small.F8 :=
  Small.vals8.symm fun i => fqOf (x.val.get ⟨i.val, by simp [x.property]⟩)
def F8Ok (x : Array U32 8#usize) : Prop := ∀ i : Fin 8, FqOk (x.val.get ⟨i.val, by simp [x.property]⟩)
end
section
open Finset
variable {B K : Type} [CommRing B] [CommRing K] [Algebra B K]
/-- The sum of the values, where value number k, from 1, weighs r^k. -/
def weighed (r : K) (v : List B) : K := ∑ k ∈ range v.length, v.getD k 0 • r ^ (k + 1)
end
section
open Aeneas Aeneas.Std Finset Moulin.Proof
/-- A word holds a value mod P as its least residue, and a list of words holds n such values. -/
def Fp1 (x : U64) (a : Moulin.Fp) : Prop := x.val < Moulin.P ∧ (x.val : Moulin.Fp) = a
def Fps (l : List U64) (n : ℕ) (f : ℕ → Moulin.Fp) : Prop := l.length = n ∧ ∀ i < n, Fp1 l[i]! (f i)
end
section
open Finset Moulin.Proof
/-- The maps that act on each whole block of a vector: the transform and its inverse on polynomials, the Hadamard matrix on
blocks of 11,264 values, and the one-hot map on groups of 128 values. -/
inductive Mapping | slots | coefficients | mixer | oneHot
def Mapping.size : Mapping → ℕ | .slots | .coefficients => 256 | .mixer => 11264 | .oneHot => 128
noncomputable def Mapping.whole (m : Mapping) : (ℕ → Moulin.Fp) → ℕ → Moulin.Fp
  | x, g => let n := m.size; let o := n * (g / n); let j := g % n
    match m with
    | .slots => MoulinHelped.slot (fun i => x (o + i)) 0 j
    | .coefficients => intt (fun k : Fin 256 => x (o + k)) (.ofNat 256 j)
    | .mixer => ∑ h : Fin 11264, (Hd (.ofNat _ j) h : Moulin.Fp) * x (o + h)
    | .oneHot => ∑ s ∈ range 128 with s &&& j = j, (-1 : Moulin.Fp) ^ pop (s ^^^ j) 7 * x (o + s)
/-- A tail shorter than a block stays as it is. -/
noncomputable def Mapping.apply (m : Mapping) (len : ℕ) (x : ℕ → Moulin.Fp) (g : ℕ) : Moulin.Fp :=
  if g < len - len % m.size then m.whole x g else x g
end
namespace Steer
open Shared.Games
/-- The phase of a value mod q: its place on a circle of 2^14 steps. -/
def ph (x : Fq) : ZMod (2 ^ 14) := ((2 ^ 15 * x.val + q) / (2 * q) : ℕ)
/-- A polynomial laid out on 768 places: its negative, itself and its negative again, and the phases of these values. -/
def laid {S : Type} [Neg S] (a : Fin 256 → S) (n : ℕ) : S :=
  if n / 256 = 1 then a (.ofNat 256 n) else -a (.ofNat 256 n)
def row (a : Fin 256 → Fq) (n : ℕ) : ZMod (2 ^ 14) := ph (laid a n)
end Steer
end Refine.Helped
