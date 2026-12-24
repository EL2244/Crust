import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Nat

open Finset

namespace MoulinTracked.Proof.Lines35.Sign

abbrev Tr := ℕ × ℕ × ℕ

def s3 (t : ℕ) (v : Tr) : ℕ := if t = 0 then v.1 else if t = 1 then v.2.1 else v.2.2

def cls : List (ℕ × Tr) :=
  [(4, 65, 65, 65), (1, 49, 121, 121), (5, 49, 100, 100), (3, 64, 100, 100), (65, 64, 64, 64), (11, 81, 64, 64), (1, 81, 49, 49), (3, 121, 49, 49)]

def ps (v : Tr) : ℕ := 21 * v.1 + 13 * v.2.2 + max v.1 (max v.2.1 v.2.2) - min v.1 v.2.2

def pt (k : ℕ) (L w : Tr) : ℕ := ps (w.1 ^ k * L.1, w.2.1 ^ k * L.2.1, w.2.2 ^ k * L.2.2)

def ln (k : ℕ) (P : Tr → ℕ) : Tr := ((cls.map fun c => c.1 * (c.2.1 ^ k * P c.2)).sum,
  (cls.map fun c => c.1 * (c.2.2.1 ^ k * P c.2)).sum, (cls.map fun c => c.1 * (c.2.2.2 ^ k * P c.2)).sum)

def le3 (a b : Tr) : Prop := a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2
instance (a b : Tr) : Decidable (le3 a b) := by unfold le3; infer_instance

def dot3 (a b : Tr) : ℕ := 407345 * (a.1 * b.1) + 0 * (a.2.1 * b.2.1) + 268495 * (a.2.2 * b.2.2)

def tp (tl : ℕ → Tr) (k : ℕ) (w : Tr) : ℕ := if k = 0 then 1 else pt 1 (tl (k - 1)) w

structure ParOK (Lm : ℕ) (tl : ℕ → Tr) (μt μf : List ℕ) (q1 q0 : Tr) (T z : ℕ → ℕ) : Prop where
  tl0 : le3 (1, 1, 1) (tl 0)
  step : ∀ k < 2 * Lm - 4, le3 (ln 1 (tp tl k)) (tl (k + 1))
  muT : ∀ g < 2 * Lm - 4, 121 ^ 3 * max (tl (g + 1)).1 (max (tl (g + 1)).2.1 (tl (g + 1)).2.2) ≤ μt.getD g 0
  muF : ∀ g < 2 * Lm - 4, ∀ c ∈ cls, 121 ^ 3 * tp tl (g + 1) c.2 ≤ μf.getD g 0
  sq1 : le3 (ln 2 (pt 2 (ln 2 (pt 1 (1, 1, 1))))) q1
  sq0 : le3 (ln 1 (pt 2 (ln 2 (pt 2 (ln 1 fun _ => 1))))) q0
  closed : ∀ l ≤ Lm, 4 ≤ l → dot3 (tl (2 * l - 7)) q1 + dot3 (tl (2 * l - 8)) q0 ≤ 2 * T l
  z0 : 1 ≤ z 0
  zs : ∀ n ≤ Lm, n = 4 ∨ ∑ l ∈ Icc 4 n, T l * z (n - l) ≤ 2 * n * z n

end MoulinTracked.Proof.Lines35.Sign
