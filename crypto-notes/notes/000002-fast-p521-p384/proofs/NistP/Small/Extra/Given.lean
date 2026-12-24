import NistP.Small.Extra.BatchRuns
import NistP.Small.Check.BatchGroup
import NistP.Small.ApiReal
/-! # A group of claims: its inputs -/
namespace NistP.Small.Batch
open Classical NistP.SmallBase Expect Expect.Batch Finset
open NistP.SmallBase.Trace (real RTree)
variable [Routines] {C : Curve} {R : C.S} {K : Consts} {ι : ℕ → List ℕ} {c : Case} {x : ℕ → ℕ} {z : ℕ → Bytes}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R
set_option exponentiation.threshold 600

/-- Input h is a string with the number a. -/
def Num (C : Curve) (ι : ℕ → List ℕ) (h a : ℕ) : Prop := ∃ b : Bytes, ι h = values b ∧ b.length = C.bytes ∧ beNat b = a
/-- The numbers x h and x (h + 1) name P. -/
def At (x : ℕ → ℕ) (h : ℕ) (P : C.Point) : Prop := x h < C.p ∧ x (h + 1) < C.p ∧ IsAff P (x h : C.F) (x (h + 1))

/-- x has the numbers of the inputs and z the random bytes.  Keys with different numbers differ.
Spare claim 0 has R = G and an h that begins with 16 zeros, the others are true with h = 0, and the start is 2G. -/
structure Given (C : Curve) (ι : ℕ → List ℕ) (c : Case) (x : ℕ → ℕ) (z : ℕ → Bytes) : Prop where
  curve : C.bits = 384 ∧ C.bytes = 48 ∨ C.bits = 521 ∧ C.bytes = 66
  keys : (∀ i < c.count, 0 < c.keyOf i) ∧ ∀ j < c.keys, j ≠ 0 → j ∈ c.key
  claims : ∀ i < c.count, ∀ q < 6, Num C ι (c.source i q) (x (c.source i q))
  random : ∀ i < c.count, ι (3000 + i) = values (z i) ∧ (z i).length = 16
  apart : ∀ i < c.count, ∀ j < c.keyOf i, j ≠ 0 → ¬ ∀ q < 2, x (c.source (c.key.idxOf j) q) = x (c.source i q)
  spares : ∀ v < 8, ∀ q < 6, 6 * v + q ≠ 5 → Num C ι (4000 + 6 * v + q) (x (4000 + 6 * v + q))
  base : At x 4002 C.G
  blank : ∃ b : Bytes, ι 4005 = values b ∧ 16 ≤ b.length ∧ beNat (b.take 16) = 0
  spare : ∀ v < 8, v ≠ 0 → x (4004 + 6 * v) < C.n ∧ x (4005 + 6 * v) = 0 ∧ At x (4002 + 6 * v) ((x (4004 + 6 * v) : C.S) • C.G)
  start : ∃ q, Paired ι 30 q ∧ Over 1 (2 • C.G) q

def Ranged (C : Curve) (c : Case) (x : ℕ → ℕ) (i : ℕ) : Prop := (∀ q < 4, x (c.source i q) < C.p) ∧ x (c.source i 4) < C.n ∧ x (c.source i 5) < C.n
/-- The random number of claim i, zero for spare claims, and its weight -/
def drawn (c : Case) (z : ℕ → Bytes) (i : ℕ) : ℕ := if i < c.count then beNat (z i) else 0
def weightOf (K : Consts) (c : Case) (z : ℕ → Bytes) (i : ℕ) : ℤ := weightAt 0 (2 * strip K) (drawn c z i)
/-- The number whose bits are the signs of tooth q -/
def bitsOf (K : Consts) (c : Case) (z : ℕ → Bytes) (half : ℕ → ℕ) (q : ℕ) : ℕ := if q < 7 * c.rows then half q + shift K else drawn c z (q - 7 * c.rows)
def Fine (C : Curve) (R : C.S) (N : Needs (List ℕ)) : Prop := ∀ y ∈ N, (ideal C R).pre y.1 y.2

/-- What Says gives for the results of a run, whose conditions hold -/
theorem ran (k : K.Of C R) (i) {Q : List (List ℕ) → Prop} (use : ∀ r, Says C K ι i r → Q r) (ne : ¬ Q []) : Q (vals (tree (S) K i)) ∧ Fine C R (needs (tree (S) K i)) := by
  obtain ⟨v, t, s⟩ := promised k i (fun _ _ => rfl) [] fun s => ne (use _ s)
  obtain ⟨a, b⟩ := vals_of t (by unfold tree; dsimp only; split <;> exact ⟨_, _, rfl⟩)
  exact ⟨a ▸ use _ s, b⟩
theorem call_real (i l a p q) : call (S) K i l a p q = tree (real C.p (D) (laid l fun h => if h < 1000 then a (h - 100) else if h < 2000 then p (h - 1000) else q (h - 2000))) K i := rfl

end NistP.Small.Batch
