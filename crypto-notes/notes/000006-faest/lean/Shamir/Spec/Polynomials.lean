import Shamir.Spec.Scheme
/-!
# Shamir's scheme over a small binary field (paragraph "Sharings")

All choices are those of the crate tf-shamir, and `Shamir/Test/Tables.lean` compares the tables with its output. β is the first element
of the self-dual basis. Reveals and dealt batches read ν bits as the coefficients of 1, x, x², ….
The proofs are in `Shamir/Scheme`.
-/
namespace Faest.Shamir
open List (finRange range range')

/-- An element of F_{2^ν}, for ν from 2 to 6. Bit i is the coefficient of xⁱ. -/
structure Small (ν : Nat) where
  val : BitVec ν
  deriving DecidableEq

namespace Small
variable {ν n : Nat} {ι : Type}

def modulus (ν : Nat) : Nat := [0b111, 0b1011, 0b10011, 0b100101, 0b1000011].getD (ν - 2) 0
def ofNat (a : Nat) : Small ν := ⟨BitVec.ofNat ν a⟩
def add (a b : Small ν) : Small ν := ⟨a.val ^^^ b.val⟩
def mul (a b : Small ν) : Small ν := ofNat (pmod (clmul a.val.toNat b.val.toNat) (modulus ν))
def sumOf (l : List ι) (f : ι → Small ν) : Small ν := l.foldr (fun i acc => add (f i) acc) (ofNat 0)
def productOf (l : List ι) (f : ι → Small ν) : Small ν := l.foldr (fun i acc => mul (f i) acc) (ofNat 1)

/-- a^(2^k) -/
def conjugate (a : Small ν) (k : Nat) : Small ν := Nat.repeat (fun x => mul x x) k a
def inverse (a : Small ν) : Small ν := productOf (range' 1 (ν - 1)) a.conjugate
def root (a : Small ν) : Small ν := a.conjugate (ν - 1)
def trace (a : Small ν) : Bool := sumOf (range ν) a.conjugate = ofNat 1

/-- A self-dual basis. -/
def basis (ν p : Nat) : Small ν :=
  ofNat (([[2, 3], [3, 5, 7], [8, 11, 13, 15], [3, 5, 12, 17, 26], [32, 35, 49, 55, 59, 63]].getD (ν - 2) []).getD p 0)

/-- The value at x of the polynomial of lowest degree that is 1 at node and 0 at the other nodes. -/
def lagrange (nodes : List (Small ν)) (node x : Small ν) : Small ν :=
  productOf nodes fun o => if o = node then ofNat 1 else mul (add x o) (inverse (add node o))

def point (i : Fin n) : Small ν := ofNat (i.val + 1)
def points (Q : Members n) : List (Small ν) := ((finRange n).filter Q).map point

/-- √(β lᵢ) -/
def scale (i : Fin n) : Small ν := root (mul (basis ν 0) (lagrange (points fun _ : Fin n => true) (point i) (ofNat 0)))

/-- The planes of member i, if its share is a. -/
def planes (i : Fin n) (a : Small ν) (p : Fin ν) : Bool := trace (mul (mul (basis ν p) (scale i)) a)

/-- The form Tr(Σⱼ cⱼ X(pⱼ)), on planes. -/
def form (c : Fin n → Small ν) : Table n ν := fun j q => trace (mul (c j) (mul (basis ν q) (inverse (scale j))))

def power (k : Nat) : Small ν := ofNat (2 ^ k)

/-- Bit p of Σⱼ cⱼ aⱼ, on the bits of the aⱼ. -/
def bitForm (p : Nat) (c : Fin n → Small ν) : Table n ν := fun j q => (mul (c j) (power q)).val.getLsbD p

/-- The coefficients of w X(x), for the polynomial X that has the shares of Q and is zero at the other nodes. -/
def through (nodes : List (Small ν)) (Q : Members n) (w x : Small ν) (j : Fin n) : Small ν :=
  if Q j then mul w (lagrange nodes (point j) x) else ofNat 0

end Small
open Small

/-- Polynomials of degree at most d over F_{2^ν}, for n members. -/
def polynomials (ν d n : Nat) : Scheme n :=
  let first : Members n := fun j => j.val ≤ d
  let fromFirst (w x : Small ν) := through (points first) first w x
  let outside (Q : Members n) : Members n := fun j => !Q j
  -- share i plus the value at its point of the polynomial through the first d + 1 shares
  let gap (w : Small ν) (i j : Fin n) := add (if j = i then w else ofNat 0) (fromFirst w (point i) j)
  let degree := (finRange n).flatMap fun i => (range ν).map fun p => bitForm p (gap (ofNat 1) i)
  -- a systematic generator matrix of the Reed–Solomon code
  let generator (m : Nat) (j : Fin n) : Small ν := lagrange (points first) (ofNat (m + 1)) (point j)
  { ν, d, degree
    -- the value at 0 is a bit if all its coordinates are equal
    checks := ((finRange n).flatMap fun i => (range ν).map fun p => form (gap (basis ν p) i)) ++
      (range ν).map fun p => form (fromFirst (add (basis ν p) (basis ν 0)) (ofNat 0))
    unit i := planes i (ofNat 1)
    one Q i := planes i (lagrange (points (outside Q)) (ofNat 0) (point i))
    fill Q i p := form (through (ofNat 0 :: points (outside Q)) (outside Q) (mul (basis ν p) (scale i)) (point i))
    recover H i p := form (through (points H) H (mul (basis ν p) (scale i)) (point i))
    pack i q k p := (mul (mul (basis ν p) (inverse (scale i))) (power k)).val.getLsbD q
    unpack k := bitForm k (fromFirst (ofNat 1) (ofNat 0))
    mix a := bitForm (a % ν) (generator (a / ν))
    extend j q := bitForm q fun m => generator m j
    parity := degree
    decode m k j q := j.val = m.val ∧ q = k }

/-- The scheme of the paper: ν = ⌈log₂(n + 1)⌉ and d = ⌊(n - 1)/2⌋. -/
def shamir (n : Nat) : Scheme n := polynomials (n.log2 + 1) ((n - 1) / 2) n

def PolynomialLaws : Prop := ∀ ν d n, 2 ≤ ν → ν ≤ 6 → n < 2 ^ ν → 2 * d < n → (polynomials ν d n).Laws

def ShamirLaws : Prop := ∀ n, 3 ≤ n → n ≤ 63 → (shamir n).Laws

/-- The laws have teeth: a change to the shares of at most d members is never valid, and a scheme without checks has no laws. -/
def LawsDetect : Prop := ∀ n (S : Scheme n), S.Laws →
  (∀ (C : Members n) x y, C.size ≤ S.d → S.valid x → S.valid y → (∀ i, C i = false → x i = y i) → x = y) ∧
  (0 < S.d → S.checks ≠ [] ∧ S.degree ≠ [] ∧ S.parity ≠ [])

/-- With 2d ≥ n the product rule fails: two of four members. -/
def MajorityNeeded : Prop := ∃ x y, (polynomials 3 2 4).valid x ∧ (polynomials 3 2 4).valid y ∧
  (sum fun i => dot (x i) (y i)) ≠ value x * value y

end Faest.Shamir
