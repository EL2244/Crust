import Refine.Pingo.Statement.Steps
import Rust.PingoHelpedDealt.Funs
/-! # The four fields on dealt masks

Section 2 of specs/glaze-helped-dealt.md. -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Polynomial AdjoinRoot
open Glaze (Runs firstKept)
open Finset (range)
open dealt

def p : ℕ := 2 ^ 80 - 93
abbrev Fp := ZMod p
abbrev K := AdjoinRoot (X ^ 3 - 3 : Fp[X])
abbrev B := AdjoinRoot (X ^ 5 + X ^ 2 + 1 : (ZMod 2)[X])
abbrev L := AdjoinRoot (X ^ 51 + X ^ 6 + X ^ 3 + X + 1 : B[X])

/-- Elements from their coefficients. Bit c of a number is the coefficient of y^c, and bit 51 c + z that of y^c Z^z. -/
def ofK (a b c : Fp) : K := of _ a + of _ b * root _ + of _ c * root _ ^ 2
def ofB (n : ℕ) : B := ∑ c ∈ range 5 with n.testBit c, root _ ^ c
def ofL (n : ℕ) : L := ∑ z ∈ range 51, of _ (∑ c ∈ range 5 with n.testBit (51 * c + z), root _ ^ c) * root _ ^ z
/-- Three residues in a row, and 51 elements of B. -/
def kAt (v : List Fp) (i : ℕ) : K := ofK v[i]! v[i + 1]! v[i + 2]!
def lOf (v : List ℕ) : L := ∑ z ∈ range 51, of _ (ofB v[z]!) * root _ ^ z

/-! ## Bytes and streams -/

def putFp (x : Fp) : Bytes := le 10 x.val
def putK (x : K) : Bytes := let v := epsilon fun v : Fp × Fp × Fp => ofK v.1 v.2.1 v.2.2 = x; putFp v.1 ++ putFp v.2.1 ++ putFp v.2.2
def putL (x : L) : Bytes := le 32 (epsilon fun n => n < 2 ^ 255 ∧ ofL n = x)
def getFp (b : Bytes) : Option Fp := if number b < p then some (number b) else none
def getAll (n : ℕ) (b : Bytes) : Option (List Fp) := (List.range n).mapM fun i => getFp ((b.drop (10 * i)).take 10)
def getK (b : Bytes) : Option K := (getAll 3 b).map (kAt · 0)
def getL (b : Bytes) : Option L := if number b < 2 ^ 255 then some (ofL (number b)) else none
/-- A draw reads a stream from a place on, and gives the next place. It may not end. -/
abbrev Dr := StateT ℕ Option
def drawFp (f : Flow) : Dr Fp := firstKept 10 getFp f
def drawK (f : Flow) : Dr K := do pure (ofK (← drawFp f) (← drawFp f) (← drawFp f))
def drawL (f : Flow) : Dr L := fun i => some (ofL (number (read f i 32)), i + 32)
/-- The weight of the point xs j in interpolation at x. The power n of a value is its inverse. -/
def weight {R : Type} [CommRing R] [Inhabited R] (n : ℕ) (xs : List R) (x : R) (j : ℕ) : R :=
  (∏ l ∈ (range xs.length).erase j, (x - xs[l]!)) * (∏ l ∈ (range xs.length).erase j, (xs[j]! - xs[l]!)) ^ n
/-- L_j among t places, in both fields. -/
def lagrangeP (t j : ℕ) : Fp := weight (p - 2) ((List.range t).map fun l => (l + 1 : ℕ)) 0 j
def lagrangeB (t j : ℕ) : B := weight 30 ((List.range t).map fun l => ofB (l + 1)) 0 j

/-! ## The code holds these values -/

def fpOf (x : fp.Fp) : Fp := (show U128 from x).val
def IsFp (x : fp.Fp) (v : Fp) : Prop := (show U128 from x).val < p ∧ fpOf x = v
def AreFp (l : List fp.Fp) (v : List Fp) : Prop := List.Forall₂ IsFp l v
def IsK (x : fp.Ext) (v : K) : Prop := ∃ w, AreFp (show Std.Array fp.Fp 3#usize from x).val w ∧ kAt w 0 = v
def AreK (l : List fp.Ext) (v : List K) : Prop := List.Forall₂ IsK l v
def IsB (x : U8) (v : B) : Prop := x.val < 32 ∧ ofB x.val = v
def IsL (x : gf.Big) (v : L) : Prop := let w := nats (show Std.Array U64 5#usize from x).val
  (∀ a ∈ w, a < 2 ^ 51) ∧ ofL (Nat.ofDigits (2 ^ 51) w) = v
/-- A draw of the code gave the value and left the stream at the next place. -/
def Drew {α β : Type} (R : α → β → Prop) (f : Flow) (x : α × mldsa.keccak.Stream) (y : β × ℕ) : Prop := R x.1 y.1 ∧ Gives x.2 f y.2

/-! ## Claims -/

/-- p is prime, the powers are inverses, and each residue and each element of K and L has one form as bytes. -/
def Forms : Prop := p.Prime ∧ (∀ x : B, x ≠ 0 → x * x ^ 30 = 1) ∧ (∀ b x, b.length = 10 → (getFp b = some x ↔ b = putFp x)) ∧
  (∀ b x, b.length = 30 → (getK b = some x ↔ b = putK x)) ∧ ∀ b x, b.length = 32 → (getL b = some x ↔ b = putL x)

/-- The calls on residues. -/
def Residues : Prop := Words64 → (∀ a b x y, IsFp a x → IsFp b y →
    fp.Fp.Insts.CoreOpsArithAddFpFp.add a b ⦃ (IsFp · (x + y)) ⦄ ∧ fp.Fp.Insts.CoreOpsArithSubFpFp.sub a b ⦃ (IsFp · (x - y)) ⦄ ∧
    fp.Fp.Insts.CoreOpsArithMulFpFp.mul a b ⦃ (IsFp · (x * y)) ⦄ ∧ fp.Fp.Insts.CoreOpsArithNegFp.neg a ⦃ (IsFp · (-x)) ⦄ ∧
    fp.Fp.inverse a ⦃ (IsFp · (x ^ (p - 2))) ⦄ ∧
    ∀ out, out.length < 2 ^ 62 → fp.Fp.encode a out ⦃ r => bytes r.val = bytes out.val ++ putFp x ⦄) ∧
  (∀ n, fp.Fp.small n ⦃ (IsFp · n.val) ⦄) ∧ (∀ n : I128, |n.val| < 2 ^ 120 → fp.Fp.signed n ⦃ (IsFp · n.val) ⦄) ∧
  (∀ b, fp.Fp.decode b ⦃ r => Option.Rel IsFp r (getFp (bytes b.val)) ⦄) ∧
  (∀ s f i, Gives s f i → Runs (fp.Fp.draw s) (drawFp f i) (Drew IsFp f)) ∧
  ∀ t j : Usize, j.val < t.val → t.val < 2 ^ 32 → fp.lagrange t j ⦃ (IsFp · (lagrangeP t.val j.val)) ⦄

/-- The calls on elements of K. -/
def Elements : Prop := Words64 → (∀ a b x y, IsK a x → IsK b y →
    fp.Ext.Insts.CoreOpsArithAddExtExt.add a b ⦃ (IsK · (x + y)) ⦄ ∧ fp.Ext.Insts.CoreOpsArithSubExtExt.sub a b ⦃ (IsK · (x - y)) ⦄ ∧
    fp.Ext.Insts.CoreOpsArithMulExtExt.mul a b ⦃ (IsK · (x * y)) ⦄ ∧ fp.Ext.Insts.CoreOpsArithNegExt.neg a ⦃ (IsK · (-x)) ⦄ ∧
    (∀ c z, IsFp c z → fp.Ext.scale a c ⦃ (IsK · (x * of _ z)) ⦄) ∧
    ∀ out, out.length < 2 ^ 62 → fp.Ext.encode a out ⦃ r => bytes r.val = bytes out.val ++ putK x ⦄) ∧
  (∀ c z, IsFp c z → fp.Ext.of c ⦃ (IsK · (of _ z)) ⦄) ∧
  (∀ (v : Slice fp.Fp) w (i : Usize), AreFp v.val w → i.val + 2 < v.length → fp.Ext.at v i ⦃ (IsK · (kAt w i.val)) ⦄) ∧
  (∀ b, fp.Ext.decode b ⦃ r => Option.Rel IsK r (getK (bytes b.val)) ⦄) ∧
  ∀ s f i, Gives s f i → Runs (fp.Ext.draw s) (drawK f i) (Drew IsK f)

/-- The calls in B and L. -/
def Binary : Prop := Words64 → (∀ a b x y, IsB a x → IsB b y → gf.mul a b ⦃ (IsB · (x * y)) ⦄ ∧ gf.inverse a ⦃ (IsB · (x ^ 30)) ⦄) ∧
  (∀ t j : Usize, j.val < t.val → t.val < 32 → gf.lagrange t j ⦃ (IsB · (lagrangeB t.val j.val)) ⦄) ∧
  (∀ a b x y, IsL a x → IsL b y → gf.Big.plus a b ⦃ (IsL · (x + y)) ⦄ ∧ gf.Big.times a b ⦃ (IsL · (x * y)) ⦄ ∧
    (∀ c z, IsB c z → gf.Big.scale a c ⦃ (IsL · (x * of _ z)) ⦄ ∧ gf.Big.times_small a c ⦃ (IsL · (x * of _ z)) ⦄) ∧
    ∀ out, out.length < 2 ^ 62 → gf.Big.encode a out ⦃ r => bytes r.val = bytes out.val ++ putL x ⦄) ∧
  (∀ v : Slice U8, 51 ≤ v.length → gf.Big.of v ⦃ (IsL · (lOf (nats v.val))) ⦄) ∧
  (∀ b, gf.Big.decode b ⦃ r => Option.Rel IsL r (getL (bytes b.val)) ⦄) ∧
  ∀ s f i, Gives s f i → Runs (gf.Big.draw s) (drawL f i) (Drew IsL f)

end Refine.PingoHelped.Dealt
