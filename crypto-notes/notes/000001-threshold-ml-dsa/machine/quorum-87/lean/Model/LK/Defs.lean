import Model.Bridge
import Model.LK.Base
import Model.Layer
/-! What key generation computes, on bits. -/
namespace LK
open Lean.Grind MM MM.Pg Fields E2E Classical
open Sig (iv sumTo)
open Sig.Circ (numN bit drop)
attribute [local instance] Semiring.natCast Ring.intCast

/-- The values of the key test, as in Ideal. -/
def pairSq (s : Nat → Int) (m : Nat) : Int := (rowL.Gam s).coeff m ^ 2 + if m < 64 then (rowL.Gam s).coeff (128 - m) ^ 2 else 0
def testVal (s : Nat → Int) (n : Nat) : Int :=
  if n = 0 then (rowL.Gam s).coeff 0 else if n ≤ 64 then pairSq s n
  else if n < 70 then Sig.sumTo (if n = 69 then 4 else 15) fun j => pairSq s (15 * (n - 65) + 1 + j)
  else if n = 70 then Sig.sumTo 64 fun j => pairSq s (j + 1)
  else if n = 71 then (rowL.Gam1 s).coeff 0 else Sig.sum127 (rowL.Gam1 s) (rowL.Gam1 s)
def testCap (n : Nat) : Int := if n = 0 then 58701 else if n ≤ 70 then 219442995 else if n = 71 then 3822 else 1434000
def testSum (s : Nat → Int) (h : Nat) : FP :=
  if h = 0 then Sig.sumTo 37 (fun n => (Sig.iv (testVal s n % 16291530649 ≤ testCap n) : FP)) - 36
  else Sig.sumTo 36 (fun n => (Sig.iv (testVal s (37 + n) % 16291530649 ≤ testCap (37 + n)) : FP)) - 35

/-- The tests on what key generation opens, on the row of openings. -/
structure KT (zp : Nat → FP) : Prop where
  sq : ∀ n, n < 22628 → NzSquare (zp n)
  zb : ∀ j, j < 6500 → zp (22628 + j) = 0 ∨ zp (22628 + j) = 1 ∨ zp (22628 + j) = 2
  many : 3840 ≤ ((List.range 6500).filter fun j => zp (22628 + j) = 0).length
  bits : ∀ c, c < 92 → zp (38099 + c) = 0 ∨ zp (38099 + c) = 1
  enough : 73 ≤ ((List.range 92).filter fun c => zp (38099 + c) = 1).length

noncomputable def srcOf (zp : Nat → FP) (bits : Nat → Bool) : Pl → FP
  | .src n => if bits n then lowRoot (zp n) else - lowRoot (zp n)
  | _ => 0
noncomputable def bitOf (zp : Nat → FP) (s : Pl → FP) (n : Nat) : Bool := decide (s (.src n) = lowRoot (zp n))
/-- The triple of coefficient n, the candidate of test m, and the bits of candidate c. -/
noncomputable def jOf (zp : Nat → FP) (n : Nat) : Nat := pairNo (fun j => zp (22628 + j)) n
noncomputable def cOf (zp : Nat → FP) (m : Nat) : Nat := pick (fun c => zp (38099 + c)) m
def candB {α : Type} (b : Nat → α) (c : Nat) : Nat → α := drop (19500 + 34 * c) b
/-- Coefficient n plus 2. -/
def five (b0 b1 b2 : Bool) : Fin 5 := if b2 then 4 else if b1 then (if b0 then 3 else 2) else if b0 then 1 else 0
noncomputable def trOf (zp : Nat → FP) (b : Nat → Bool) (n : Nat) : Fin 5 :=
  five (b (3 * jOf zp n)) (b (3 * jOf zp n + 1)) (b (3 * jOf zp n + 2))
def keyI (tr : Nat → Fin 5) (n : Nat) : Int := if n < 3840 then ((tr n).val : Int) - 2 else 0
/-- Bit r of a value below 5. -/
def bit5 (x : Fin 5) (r : Nat) : Bool := x.val.testBit r
/-- The openings fit the bits. -/
structure FitsK (zp : Nat → FP) (b : Nat → Bool) : Prop where
  z : ∀ j, j < 6500 → zp (22628 + j) = bit (b (3 * j + 2)) * (bit (b (3 * j)) + bit (b (3 * j + 1)))
  good : ∀ c, c < 92 → zp (38099 + c) = iv (numN (candB b c) 34 < 16291530649)
  o : ∀ m, m < 73 → zp (38191 + m) = ((testVal (keyI (trOf zp b)) m : Int) : FP) + ((numN (candB b (cOf zp m)) 34 : Nat) : FP)
structure Vals (zp : Nat → FP) (s : Pl → FP) (o : KeyOut FP) : Prop where
  src : ∀ n, n < 22628 → s (.src n) = srcOf zp (bitOf zp s) (.src n)
  fits : FitsK zp (bitOf zp s)
  key : ∀ n, n < 3840 → (o.s n).eval s = ((keyI (trOf zp (bitOf zp s)) n : Int) : FP)
  gam : ∀ j, j < 128 → (gam realC o.γ j).eval s = (((rowL.Gam (keyI (trOf zp (bitOf zp s)))).coeff j : Int) : FP)
  bit : ∀ h, h < 2 → (o.bit h).eval s = testSum (keyI (trOf zp (bitOf zp s))) h
/-- The bits b with the values tr planted in the triples that are used, and the candidates that are used moved to fit. -/
noncomputable def newBits (zp : Nat → FP) (b : Nat → Bool) (tr : Nat → Fin 5) (n : Nat) : Bool :=
  if n < 19500 then
    (if h : ∃ i, i < 3840 ∧ jOf zp i = n / 3 then bit5 (tr (choose h)) (n % 3) else b n)
  else if h : ∃ m, m < 73 ∧ cOf zp m = (n - 19500) / 34 then
    (zp (38191 + choose h) - ((testVal (keyI tr) (choose h) : Int) : FP)).val.testBit ((n - 19500) % 34)
  else b n
/-- A bit that no coefficient and no test reads. -/
def Spare (zp : Nat → FP) (n : Nat) : Prop :=
  if n < 19500 then ∀ i, i < 3840 → jOf zp i ≠ n / 3 else ∀ m, m < 73 → cOf zp m ≠ (n - 19500) / 34
end LK
