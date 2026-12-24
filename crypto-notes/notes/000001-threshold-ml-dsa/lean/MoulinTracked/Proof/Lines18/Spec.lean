import MoulinTracked.Proof.Signs.PSrc
import Shared.Gauss.Lemmas.MaskShamir
import Moulin.Model.Window.Defs

open MeasureTheory Finset
open scoped ENNReal Classical

namespace MoulinTracked.Proof.Lines18

open Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs

instance primeH : Fact (Nat.Prime 670399) := ⟨by norm_num⟩
abbrev H : ℕ := 670400
def ALPHA : ℕ := 477308375200

abbrev Point := Fin 97 × Fin 193 × Fin 193
abbrev Signs := Fin H → Fin 97 → Bool
abbrev Secret := Sec (Fin H) Point

def number (a b c : ℕ) : ℕ := 193 ^ 2 * a + (193 * b + c) - if 12 ≤ a then 82 else 0

def typeOf (a b c : ℕ) : ℕ :=
  if a < 11 then 0 else if 12 ≤ a then 2 else
    if 193 ^ 2 * (a - 11) + (193 * b + c) < 12773 then 0
    else if 193 ^ 2 * (a - 11) + (193 * b + c) < 12773 + 23385 then 1
    else if 193 ^ 2 * (a - 11) + (193 * b + c) < 12773 + 23385 + 1009 then 2 else 3

def lineOf (l : ℕ) : ℕ × ℕ × ℕ :=
  let m := if l < 12 * 193 ^ 2 - 82 then l else l + 82
  (m / 193 ^ 2, m % 193 ^ 2 / 193, m % 193 ^ 2 % 193)

def point (l : Fin H) (k : Fin 97) : Point :=
  (k, ⟨((lineOf l).2.1 + (lineOf l).1 * k) % 193, Nat.mod_lt _ (by norm_num)⟩,
    ⟨((lineOf l).2.2 + (lineOf l).1 ^ 2 * k) % 193, Nat.mod_lt _ (by norm_num)⟩)

def runs : ℕ → List (ℤ × ℕ)
  | 0 => [(8, 80), (12, 2), (11, 8), (12, 1), (7, 2)]
  | 1 => [(8, 11), (6, 5), (4, 4), (0, 1), (9, 70), (0, 2)]
  | _ => [(8, 60), (7, 2), (4, 3), (10, 26), (4, 2)]

def weight (t k : ℕ) : ℤ := (((runs t).map fun r => List.replicate r.2 r.1).flatten).getD (k - 4) 0

def lineType (l : Fin H) : ℕ := typeOf (lineOf l).1 (lineOf l).2.1 (lineOf l).2.2

def U (i j : Fin H) : ℤ :=
  if i = j ∨ i.val = 0 then 1 else if j.val = 0 then -1
  else quadraticChar (ZMod 670399) ((j.val : ZMod 670399) - (i.val : ZMod 670399))

section field
variable (K : Type) [Field K]

def sg (b : Bool) : K := if b then 1 else -1

def F1 (A : Signs) (ξ : Secret) (l : Fin H) : K :=
  (40 * sg K (ξ.2.1 l) + ∑ k : Fin 97, if k.val < 4 then sg K (A l k) * sg K (ξ.1 (point l k)) else 0) / 4

def F2 (A : Signs) (ξ : Secret) (l : Fin H) : K :=
  22 * sg K (ξ.2.2.1 l) +
    ∑ k : Fin 97, if k.val < 4 then 0 else (weight (lineType l) k : K) * sg K (A l k) * sg K (ξ.1 (point l k))

def phi (A : Signs) (ξ : Secret) (l : Fin H) : K := F1 K A ξ l * F2 K A ξ l

def x (A : Signs) (ξ : Secret) (v : Fin H) : K := sg K (ξ.2.2.2 v) * ∑ l, (U v l : K) * phi K A ξ l

end field

noncomputable def rho : ℝ := √(165 / 166)
noncomputable def sc : ℝ := (√(ALPHA * (1 + 1 / 165)))⁻¹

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

end MoulinTracked.Proof.Lines18
