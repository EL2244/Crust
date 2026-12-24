import FaestRefine.Proof.Env
import Faest.Proof.CSByte
import Faest.Proof.CSConv
/-! The byte gadgets of the Spec on bits of degree 1, in the verifier's algebra. -/
namespace FaestRefine.Wires
open Faest
variable {Δ : K} {f g : Nat → K}

abbrev Z := K × Nat
abbrev B := Faest.Byte Z
abbrev vz (Δ : K) : ZK 128 Z := mkZK (verifierAlg Δ)

/-- The byte whose bits are `f 0 … f 7`, each of degree 1. -/
def U (f : Nat → K) : B := .ofFn fun i => (f i, 1)

theorem U_congr (h : ∀ i < 8, f i = g i) : U f = U g := by simp [U, Faest.Byte.ofFn, h]

theorem add_same (a b : K) (d : Nat) : (vz Δ).A.add (a, d) (b, d) = (a + b, d) := by
  simp only [mkZK, verifierAlg, Nat.max_self, Nat.sub_self, GF.pow_zero, GF.one_mul]
theorem add_21 (a b : K) : (vz Δ).A.add (a, 2) (b, 1) = (a + b * Δ, 2) := by
  simp only [mkZK, verifierAlg]; congr 1; simp; grind
theorem add_71 (a b : K) : (vz Δ).A.add (a, 7) (b, 1) = (a + b * Δ ^ 6, 7) := by
  simp only [mkZK, verifierAlg]; congr 1; simp; grind
theorem mul_def (a b : K) (d e : Nat) : (vz Δ).A.mul (a, d) (b, e) = (a * b, d + e) := rfl
theorem smul_def (c a : K) (d : Nat) : (vz Δ).A.smul c (a, d) = (c * a, d) := rfl
theorem addc_def (a c : K) (d : Nat) : (vz Δ).A.addc (a, d) c = (a + Δ ^ d * c, d) := rfl
theorem cbit_def (b : Bool) : (vz Δ).cbit b = (if b then Δ else 0, 1) := congrArg (·, 1) (GF.ofBool_mul ..)

theorem addByte_U : (vz Δ).addByte (U f) (U g) = U fun i => f i + g i := by
  simp only [ZK.addByte, U, Faest.Byte.ofFn, Faest.Byte.zipWith, add_same]
theorem cbyte_U (c : B8) : (vz Δ).cbyte c = U fun i => if c.val.getLsbD i then Δ else 0 := by
  simp only [ZK.cbyte, U, cbit_def]
theorem addc_U (c : B8) : Faest.Byte.zipWith (vz Δ).A.addc (U f) (.ofFn fun i => .ofBool (c.val.getLsbD i)) =
    (vz Δ).addByte (U f) ((vz Δ).cbyte c) := by
  have (a : K) (b : Bool) : a + Δ ^ 1 * .ofBool b = a + if b then Δ else 0 := by cases b <;> simp <;> grind
  simp only [cbyte_U, addByte_U]
  simp only [U, Faest.Byte.ofFn, Faest.Byte.zipWith, addc_def, this]
theorem add_zero_U : (vz Δ).addByte (U f) ((vz Δ).cbyte 0) = U f := by
  rw [cbyte_U, addByte_U]; exact U_congr fun i _ => by simp [GF.add_zero]
theorem inverseAffine_U : (vz Δ).inverseAffine (U f) =
    U fun i => f ((i + 7) % 8) + f ((i + 5) % 8) + f ((i + 2) % 8) + if i = 0 ∨ i = 2 then Δ else 0 := by
  simp [ZK.inverseAffine, U, Faest.Byte.ofFn, cbit_def, add_same]

/-- The sum of `β ^ i * f i`. -/
def comb (β : K) (f : Nat → K) : K :=
  β ^ 0 * f 0 + β ^ 1 * f 1 + β ^ 2 * f 2 + β ^ 3 * f 3 + β ^ 4 * f 4 + β ^ 5 * f 5 + β ^ 6 * f 6 + β ^ 7 * f 7
/-- `(alpha8 128) ^ 2 ^ j` -/
def root : Nat → K
  | 0 => (alpha8 128)
  | j + 1 => root j * root j
def sq (f : Nat → K) (i : Nat) : K :=
  [f 0 + f 4 + f 6, f 4 + f 6 + f 7, f 1 + f 5, f 4 + f 5 + f 6 + f 7, f 2 + f 4 + f 7, f 5 + f 6, f 3 + f 5,
    f 6 + f 7].getD i 0

theorem root_eq (j : Nat) : root j ^ 8 + root j ^ 4 + root j ^ 3 + root j + 1 = 0 := by
  induction j with
  | zero => exact alpha8_root (.inl rfl)
  | succ j ih => rw [root]; grind
theorem comb_sq (j : Nat) : comb (root j) (sq f) = comb (root (j + 1)) f := by
  have := root_eq j
  simp only [comb, sq, root, List.getD_cons_succ, List.getD_cons_zero]
  generalize root j = β at *
  grind
theorem byteCombine_U : (vz Δ).byteCombine (U f) = (comb (root 0) f, 1) := by
  simp only [ZK.byteCombine, U, Faest.Byte.ofFn, smul_def, add_same]; rfl
theorem squareBits_U : (vz Δ).squareBits (U f) = U (sq f) := by
  simp only [ZK.squareBits, U, Faest.Byte.ofFn, add_same]; rfl
theorem squareAndCombine_U : (vz Δ).squareAndCombine (U f) = (comb (root 1) f, 1) := by
  rw [ZK.squareAndCombine, squareBits_U, byteCombine_U, comb_sq]
theorem conjugates_U : (vz Δ).conjugates (U f) = U fun j => comb (root j) f := by
  simp only [ZK.conjugates, squareBits_U, byteCombine_U, comb_sq]; rfl

theorem lift8_eq (c : B8) : (vz Δ).lift8 c = comb (alpha8 128) fun i => if c.val.getLsbD i then 1 else 0 := by
  have (b : Bool) (a : K) : (a * if b then 1 else 0) = if b then a else 0 := by cases b <;> simp <;> grind
  simp only [comb, this]; rfl

/-- The two constraints on an inversion of the key schedule. -/
def invCons (Δ : K) (x y : B) : List Z :=
  let z := vz Δ
  [z.A.add (z.A.mul (z.squareAndCombine x) (z.byteCombine y)) (z.byteCombine x),
   z.A.add (z.A.mul (z.byteCombine x) (z.squareAndCombine y)) (z.byteCombine y)]
/-- Their values of degree 7, from `x, x², y, y²`. -/
def invVals (Δ x x2 y y2 : K) : List K := [(x2 * y + x * Δ) * Δ ^ 5, (y2 * x + y * Δ) * Δ ^ 5]
/-- The value of a constraint of degree 2, lifted to degree 7. -/
abbrev lifted (Δ : K) (c : Z) : K := ((vz Δ).A.lift c 5).1

theorem invCons_U : (invCons Δ (U f) (U g)).map (lifted Δ) =
    invVals Δ (comb (root 0) f) (comb (root 1) f) (comb (root 0) g) (comb (root 1) g) := by
  simp only [invCons, squareAndCombine_U, byteCombine_U, mul_def, Nat.reduceAdd, add_21,
    GF.mul_comm (comb (root 0) f) (comb ..)]
  rfl

def join (a b : K × K) : K × K := (a.1 * b.1, a.2 * b.1 + b.2 * a.1)
/-- The S-box without its constant, from the conjugates `c`. -/
def linear (c ζ : Nat → K) : K :=
  (join (join (join (c 0, ζ 0) (c 1, ζ 1)) (join (c 2, ζ 2) (c 3, ζ 3)))
    (join (join (c 4, ζ 4) (c 5, ζ 5)) (join (c 6, ζ 6) (c 7, ζ 7)))).2
def zeta (Δ : K) (i : Nat) : K := (vz Δ).lift8 (byte ([0x05, 0x09, 0xf9, 0x25, 0xf4, 0x01, 0xb5, 0x8f, 0x63].getD i 0))

theorem sBoxEval_eq {x : B} (h : (vz Δ).conjugates x = U f) :
    (vz Δ).sBoxEval x = (linear f (zeta Δ) + zeta Δ 8 * Δ ^ 7, 7) := by
  simp only [ZK.sBoxEval, h, U, Faest.Byte.ofFn, mul_def, smul_def, add_same, addc_def, GF.mul_comm (Δ ^ _)]
  rfl
theorem inverseSBoxEval_eq {x : B} (h : (vz Δ).conjugates ((vz Δ).inverseAffine x) = U f) :
    (vz Δ).inverseSBoxEval x = (f 1 * (f 2 * f 3) * (f 4 * f 5 * (f 6 * f 7)), 7) := by
  simp only [ZK.inverseSBoxEval, h, U, Faest.Byte.ofFn, mul_def, GF.mul_assoc]

/-- The place `r` rows further round the column of place `i`. -/
def below (i r : Nat) : Nat := i - i % 4 + (i + r) % 4

/-- A byte of `bitwiseMixColumns`, from the four bytes of its column. -/
def mixByte (Δ : K) (a b c d : B) : B :=
  let z := vz Δ
  z.addByte (z.addByte (z.addByte (z.addByte (z.xtimeBits a) d) c) (z.xtimeBits b)) b
theorem mixByte_U (a b c d : Nat → K) : mixByte Δ (U a) (U b) (U c) (U d) =
    (vz Δ).addByte ((vz Δ).addByte ((vz Δ).xtimeBits ((vz Δ).addByte (U a) (U b))) (U b)) ((vz Δ).addByte (U c) (U d)) := by
  simp only [mixByte, ZK.addByte, ZK.xtimeBits, U, Faest.Byte.ofFn, Faest.Byte.zipWith, add_same,
    Faest.Byte.mk.injEq, Prod.mk.injEq, and_true]
  grind

def mixElem (f : Nat → K) (i : Nat) : K :=
  (f i + f (below i 1)) * (alpha8 128) + f (below i 1) + f (below i 2) + f (below i 3)
theorem mixColumnsBytes_tab : (vz Δ).mixColumnsBytes 4 (tab 16 fun i => (f i, 7)) = tab 16 fun i => (mixElem f i, 7) := by
  have h1 : (vz Δ).lift8 (byte 1) = 1 := emb_one
  have h2 : (vz Δ).lift8 (byte 2) = (alpha8 128) := by simp [lift8_eq, comb, byte]; grind
  have h3 : (vz Δ).lift8 (byte 3) = (alpha8 128) + 1 := by simp [lift8_eq, comb, byte]; grind
  simp [ZK.mixColumnsBytes, h1, h2, h3, tab, List.range_succ, smul_def, add_same, mixElem, below]
  and_intros <;> grind

end FaestRefine.Wires
