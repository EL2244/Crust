import Faest.Spec.Alg
/-!
# SDitH 3.0 at level 1: parameter sets and constraints

The solution has 56 chunks of 185 bits with one nonzero bit each. The position in a chunk has four digits, of arities
4, 4, 4 and 3, and a digit of arity `μ` takes `μ - 1` bits of the witness.
-/
namespace Selection.Sdith
open Faest

inductive Params where
  | fast | fastCipher | short | shortCipher

namespace Params
/-- a repetition has `2 ^ kappa` leaves -/
def kappa : Params → Nat | fast | fastCipher => 7 | _ => 11
/-- repetitions -/
def tau : Params → Nat | fast => 18 | fastCipher => 17 | _ => 11
/-- the greatest number of opened nodes -/
def tOpen : Params → Nat | fast => 107 | fastCipher => 101 | _ => 109
/-- bits of grinding -/
def wPow : Params → Nat | fast => 4 | fastCipher => 11 | _ => 9
/-- grinding by the cipher -/
def cipher : Params → Bool | fastCipher | shortCipher => true | _ => false
def N (P : Params) : Nat := 2 ^ P.kappa
def leaves (P : Params) : Nat := P.tau * P.N
end Params

abbrev K := GF 128

/-- Bit strings, with exclusive or as addition. -/
abbrev Word (n : Nat) := GF n

def Word.bit {n : Nat} (x : Word n) (i : Nat) : Bool := x.val.getLsbD i
def Word.part {n : Nat} (x : Word n) (start len : Nat) : Word len := ⟨x.val.extractLsb' start len⟩

/-- `f 0 + … + f (n - 1)` -/
def total {R : Type} [Zero R] [Add R] : (n : Nat) → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => total n f + f n

/-- `ξ ^ j` for `j < 128` -/
def xi (j : Nat) : K := ⟨.twoPow 128 j⟩

/-- `a ^ (2 ^ (n + 1) - 2)` -/
def inverseStep (a : K) : (n : Nat) → K
  | 0 => 1
  | n + 1 => let b := inverseStep a n * a; b * b

def inverse (a : K) : K := inverseStep a 127

/-- Polynomials over `K`, the constant term first. -/
structure Poly where
  coeffs : List K

instance : Zero Poly := ⟨⟨[]⟩⟩
instance : Add Poly := ⟨fun p q => ⟨addCoeffs p.coeffs q.coeffs⟩⟩
instance : Mul Poly := ⟨fun p q => ⟨mulCoeffs p.coeffs q.coeffs⟩⟩
def Poly.const (c : K) : Poly := ⟨[c]⟩
def Poly.coeff (p : Poly) (k : Nat) : K := p.coeffs.getD k 0

/-! ## The instance -/

/-- Column `j` of `[I | H']`. -/
def column (H : Array (Word 432)) (j : Nat) : Word 432 := if j < 432 then ⟨.twoPow 432 j⟩ else H.getD (j - 432) 0

def syndrome (H : Array (Word 432)) (pos : Nat → Nat) : Word 432 := total 56 fun c => column H (185 * c + pos c)

/-- Digit 0 is all zero, and digit `p` sets bit `p - 1`. -/
def encodeWitness (pos : Nat → Nat) : Word 616 :=
  ⟨bvOfFn 616 fun l => pos (l / 11) / 4 ^ (l % 11 / 3) % 4 == l % 11 % 3 + 1⟩

/-! ## The batched constraints `F`, over `K` or over polynomials -/

structure Constraints where
  H : Array (Word 432)
  y : Word 432
  /-- four elements of `K` for the parity checks and 56 for the chunks -/
  γ : Word 7680

section
variable {R : Type} [Zero R] [Add R] [Mul R] (const : K → R)

def weighted (step n : Nat) (x : Nat → R) : R := total n fun k => const (xi (step * k)) * x k

/-- Zero if at most one bit of the digit is set. -/
def atMostOne (μ : Nat) (d : Nat → R) : R :=
  weighted const 1 (μ - 1) d * weighted const (μ - 1) (μ - 2) d + weighted const μ (μ - 2) d

def arity (level : Nat) : Nat := if level = 3 then 3 else 4

/-- The number of inputs of a level of multiplexers. -/
def inputs : (level : Nat) → Nat | 0 => 185 | 1 => 47 | 2 => 12 | _ => 3

/-- Output `g` of the first `j` levels. The last gate of a level may have fewer inputs. -/
def mux (col : Nat → R) (x : Nat → R) : (j g : Nat) → R
  | 0, g => col g
  | j + 1, g =>
    let first := mux col x j (arity j * g)
    first + total (arity j - 1) fun k =>
      if arity j * g + k + 1 < inputs j then (mux col x j (arity j * g + k + 1) + first) * x (3 * j + k) else 0

def Constraints.gamma (F : Constraints) (j : Nat) : K := F.γ.part (128 * j) 128

def Constraints.batch (F : Constraints) (col : Word 432) : K := total 4 fun j => F.gamma j * col.part (128 * j) 128

def Constraints.eval (F : Constraints) (x : Nat → R) : R :=
  total 56 (fun c =>
    mux (fun g => const (F.batch (column F.H (185 * c + g)))) (fun l => x (11 * c + l)) 4 0 +
    weighted const 32 4 (fun j => atMostOne const (arity j) fun k => x (11 * c + 3 * j + k)) * const (F.gamma (4 + c)))
  + const (F.batch F.y)

end
end Selection.Sdith
