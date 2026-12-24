import Rep3.Spec.Fields
/-!
# Sharings for n members (paragraph "Sharings" of the appendix on larger committees)

A share is a vector of ν planes. Every map that the protocol applies to shares is linear over F₂, so it is a table of bits.
`Scheme` holds these tables and `Scheme.Laws` the facts that the protocol needs. `Polynomials.lean` gives the tables of Shamir's scheme.
-/
namespace Faest.Shamir
open Rep3 (K total)
open List (finRange range)
variable {n ν : Nat}

abbrev Members (n : Nat) := Fin n → Bool
def Members.size (Q : Members n) : Nat := (finRange n).countP Q

abbrev Share (ν : Nat) := Fin ν → K
abbrev Sharing (n ν : Nat) := Fin n → Share ν
/-- One bit for each plane of each member: a linear form, or a sharing of a bit. -/
abbrev Table (n ν : Nat) := Fin n → Fin ν → Bool

def sum (f : Fin n → K) : K := total (finRange n) f
def times (b : Bool) (v : K) : K := if b then v else 0
def Table.eval (c : Table n ν) (x : Sharing n ν) : K := sum fun i => sum fun p => times (c i p) (x i p)
/-- v times a sharing of a bit -/
def Table.scale (c : Table n ν) (v : K) : Sharing n ν := fun i p => times (c i p) v
def dot (x y : Share ν) : K := sum fun p => x p * y p
/-- Σᵢ |xᵢ| -/
def value (x : Sharing n ν) : K := sum fun i => sum (x i)

structure Scheme (n : Nat) where
  (ν d : Nat)
  /-- the forms that vanish on valid sharings -/
  checks : List (Table n ν)
  /-- the constant polynomial 1 -/
  unit : Table n ν
  /-- 1^Q -/
  one : Members n → Table n ν
  /-- each plane of the valid sharing of 0 that has given shares outside Q -/
  fill : Members n → Fin n → Fin ν → Table n ν
  /-- each plane of a valid sharing, from the shares of H -/
  recover : Members n → Fin n → Fin ν → Table n ν
  /-- each plane of a member's share of the element that combines ν values, from its ν shares -/
  pack : Fin n → Fin ν → Table ν ν
  /-- the forms that vanish on n shares of degree at most d -/
  degree : List (Table n ν)
  /-- each of the ν values, from such shares -/
  unpack : Fin ν → Table n ν
  /-- the map from the ν bits of each dealer to ν(d + 1) bits -/
  mix : Nat → Table n ν
  /-- each plane of a member's share of entry j of the codeword, from its shares of d + 1 elements -/
  extend : Fin n → Fin ν → Table (d + 1) ν
  /-- the forms that vanish on codewords -/
  parity : List (Table n ν)
  /-- the ν values in each of the d + 1 elements, from the codeword -/
  decode : Fin (d + 1) → Fin ν → Table n ν

namespace Scheme
variable (S : Scheme n)

def valid (x : Sharing n S.ν) : Bool := S.checks.all (·.eval x = 0)
def lowDegree (y : Sharing n S.ν) : Bool := S.degree.all (·.eval y = 0)
def filled (Q : Members n) (s : Sharing n S.ν) : Sharing n S.ν := fun i p => (S.fill Q i p).eval s
def recovered (H : Members n) (x : Sharing n S.ν) : Sharing n S.ν := fun i p => (S.recover H i p).eval x
def packed (x : Fin S.ν → Sharing n S.ν) : Sharing n S.ν := fun i q => (S.pack i q).eval (x · i)
def codeword (y : Sharing n S.ν) : Bool := S.parity.all (·.eval y = 0)
def extended (y : Fin (S.d + 1) → Sharing n S.ν) (j : Fin n) : Sharing n S.ν := fun i q => (S.extend j q).eval (y · i)
def unpacked (y : Sharing n S.ν) : Share S.ν := fun k => (S.unpack k).eval y
/-- The number of double sharings in a dealt batch, and of values in a codeword. -/
def batch : Nat := S.ν * (S.d + 1)
/-- The court of member j. -/
def court (j : Fin n) : Members n := fun i => (i.val + n - j.val) % n < n - S.d

/-- What holds for each set Q of n - d members. -/
structure LawsFor (Q : Members n) : Prop where
  one : ∀ v, S.valid ((S.one Q).scale v) ∧ value ((S.one Q).scale v) = v
  oneOutside : ∀ i p, Q i = false → S.one Q i p = false
  fill : ∀ s, S.valid (S.filled Q s) ∧ value (S.filled Q s) = 0 ∧ ∀ i, Q i = false → S.filled Q s i = s i
  fillReads : ∀ i p j q, Q j → S.fill Q i p j q = false
  /-- the value and the shares outside Q fix a valid sharing -/
  unique : ∀ x, S.valid x → value x = 0 → (∀ i, Q i = false → x i = fun _ => 0) → x = fun _ _ => 0
  recover : ∀ x, S.valid x → S.recovered Q x = x
  recoverReads : ∀ i p j q, Q j = false → S.recover Q i p j q = false
  /-- the shares of Q fix a vector of low degree -/
  degree : ∀ y, S.lowDegree y → (∀ i, Q i → y i = fun _ => 0) → y = fun _ _ => 0
  codeword : ∀ y, S.codeword y → (∀ i, Q i → y i = fun _ => 0) → y = fun _ _ => 0
  /-- the bits of the dealers in Q reach every output -/
  onto : ∀ a, a < S.batch → ∃ b : Table n S.ν, (∀ j k, Q j = false → b j k = false) ∧
    ∀ a', a' < S.batch → ∀ v, (S.mix a').eval (b.scale v) = if a' = a then v else 0

structure Laws : Prop where
  minority : 2 * S.d < n
  planes : 0 < S.ν
  /-- equation eq:shamir-prod -/
  product : ∀ x y, S.valid x → S.valid y → (sum fun i => dot (x i) (y i)) = value x * value y
  unit : ∀ v, S.valid (S.unit.scale v) ∧ value (S.unit.scale v) = v
  pack : ∀ x, (∀ k, S.valid (x k)) → S.lowDegree (S.packed x) ∧ ∀ k, (S.unpack k).eval (S.packed x) = value (x k)
  extend : ∀ y, (∀ m, S.lowDegree (y m)) → (∀ j, S.lowDegree (S.extended y j)) ∧ S.codeword (fun j => S.unpacked (S.extended y j)) ∧
    ∀ m k, (S.decode m k).eval (fun j => S.unpacked (S.extended y j)) = S.unpacked (y m) k
  sets : ∀ Q : Members n, Q.size = n - S.d → S.LawsFor Q

end Scheme
end Faest.Shamir
