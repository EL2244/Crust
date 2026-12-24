import MoulinTracked.Proof.Signs.PSrc
import Shared.Gauss.Lemmas.MaskShamir
import Moulin.Model.Window.Defs

open MeasureTheory Finset
open scoped ENNReal Classical

namespace MoulinTracked.Proof.Lines35

open Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs

instance primeH : Fact (Nat.Prime 675839) := ⟨by norm_num⟩
abbrev H : ℕ := 675840
def ALPHA : ℕ := 435109509120

abbrev Point := Fin 93 × Fin 139 × Fin 139
abbrev Signs := Fin H → Fin 93 → Bool
abbrev Secret := Sec (Fin H) Point

def number (a b c : ℕ) : ℕ := 139 ^ 2 * a + (139 * b + c) - if 22 ≤ a then 395 else 0

def typeOf (a b c : ℕ) : ℕ :=
  if a < 21 then 0 else if 22 ≤ a then 2 else
    if 139 ^ 2 * (a - 21) + (139 * b + c) < 1604 then 0
    else if 139 ^ 2 * (a - 21) + (139 * b + c) < 1604 + 0 then 1
    else if 139 ^ 2 * (a - 21) + (139 * b + c) < 1604 + 0 + 17322 then 2 else 3

def lineOf (l : ℕ) : ℕ × ℕ × ℕ :=
  let m := if l < 22 * 139 ^ 2 - 395 then l else l + 395
  (m / 139 ^ 2, m % 139 ^ 2 / 139, m % 139 ^ 2 % 139)

def point (l : Fin H) (k : Fin 93) : Point :=
  (k, ⟨((lineOf l).2.1 + (lineOf l).1 * k) % 139, Nat.mod_lt _ (by norm_num)⟩,
    ⟨((lineOf l).2.2 + (lineOf l).1 ^ 2 * k) % 139, Nat.mod_lt _ (by norm_num)⟩)

def runs : ℕ → List (ℤ × ℕ)
  | 0 => [(7, 6), (8, 68), (9, 12), (11, 3)]
  | 1 => [(11, 1), (10, 8), (8, 76), (7, 4)]
  | _ => [(11, 1), (10, 8), (8, 76), (7, 4)]

def weight (t k : ℕ) : ℤ := (((runs t).map fun r => List.replicate r.2 r.1).flatten).getD (k - 4) 0

def lineType (l : Fin H) : ℕ := typeOf (lineOf l).1 (lineOf l).2.1 (lineOf l).2.2

def U (i j : Fin H) : ℤ :=
  if i = j ∨ i.val = 0 then 1 else if j.val = 0 then -1
  else quadraticChar (ZMod 675839) ((j.val : ZMod 675839) - (i.val : ZMod 675839))

section field
variable (K : Type) [Field K]

def sg (b : Bool) : K := if b then 1 else -1

def F1 (A : Signs) (ξ : Secret) (l : Fin H) : K :=
  (40 * sg K (ξ.2.1 l) + ∑ k : Fin 93, if k.val < 4 then sg K (A l k) * sg K (ξ.1 (point l k)) else 0) / 4

def F2 (A : Signs) (ξ : Secret) (l : Fin H) : K :=
  21 * sg K (ξ.2.2.1 l) +
    ∑ k : Fin 93, if k.val < 4 then 0 else (weight (lineType l) k : K) * sg K (A l k) * sg K (ξ.1 (point l k))

def phi (A : Signs) (ξ : Secret) (l : Fin H) : K := F1 K A ξ l * F2 K A ξ l

def x (A : Signs) (ξ : Secret) (v : Fin H) : K := sg K (ξ.2.2.2 v) * ∑ l, (U v l : K) * phi K A ξ l

end field

noncomputable def rho : ℝ := √(24 / 25)
noncomputable def sc : ℝ := (√(ALPHA * (1 + 1 / 24)))⁻¹

noncomputable def source (A : Signs) : Src Secret (Fin H) where
  w _ := 1 / (Fintype.card Secret : ℝ)
  x ξ v := sc * x ℝ A ξ v
  w_nonneg _ := by positivity
  sum_w := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    have : (Fintype.card Secret : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

noncomputable def law : PSrc Signs Secret (Fin H) where
  u _ := 1 / (Fintype.card Signs : ℝ)
  u_nonneg _ := by positivity
  sum_u := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    have : (Fintype.card Signs : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  S := source

end MoulinTracked.Proof.Lines35
