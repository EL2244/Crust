import Refine.MoulinLines.Proof.Terms
import Refine.MoulinLines.Proof.Skew
/-! # The adjoints of the sums along lines and of the mixer -/
noncomputable section
namespace Refine.MoulinBlock.Maps
open Finset MoulinTracked.Lines Refine.MoulinLines Refine.MoulinLines.Factor
open _root_.Moulin (P Fp sign)
variable {M : Profile} {first : Fin 3 → M.Line}

/-! ## The mixer -/
theorem skew_neg {H : ℕ} (h : 4 ≤ H) (h4 : H % 4 = 0) (i j : ℕ) : skewAt H j i = -skewAt H i j := by
  have e : chi (H - 1) ((i : ℤ) - j) = -chi (H - 1) ((j : ℤ) - i) := by
    rw [chi, chi, ← neg_sub (j : ℤ) i, jacobiSym.neg _ (Nat.odd_iff.2 (by omega)), ZMod.χ₄_nat_three_mod_four (by omega)]
    simp
  unfold skewAt
  split_ifs <;> simp_all
theorem mixer_adjoint (h : 4 ≤ M.lines) (h4 : M.lines % 4 = 0) (x e : M.Line → Fp) :
    ∑ l, (x l + x l - ∑ j, M.mixer l j * x j) * e l = ∑ j, x j * ∑ l, M.mixer j l * e l := by
  have one (l : M.Line) : x l + x l - ∑ j, M.mixer l j * x j = ∑ j, M.mixer j l * x j := by
    simp only [mixer_eq h, add_mul, sum_add_distrib, skew_neg h h4 l.val, neg_mul, sum_neg_distrib]
    simp
    ring
  simp only [one, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

/-! ## The sums -/
/-- The number of the line at place m of the list of all lines, if it is in use. -/
def lineOf (M : Profile) (m : ℕ) : ℕ := if m < M.skip.1 then m else m - M.skip.2
theorem lineOf_listed (l : M.Line) : lineOf M (listed M l) = l := by
  unfold lineOf listed; split_ifs <;> omega
variable (first) (y : Common.Bytes) (w e : ℕ → Fp)
/-- What the line (a; b, c) adds to the weighted sum of the values e on points, under the weights w of the outputs. -/
def part (a b c : ℕ) : Fp :=
  let m := M.q ^ 2 * a + (M.q * b + c)
  4⁻¹ * w (lineOf M m) * ∑ k ∈ Ico 0 4, term M first y e (classAt M first m) a b c k +
    w (M.lines + lineOf M m) * ∑ k ∈ Ico 4 M.length, term M first y e (classAt M first m) a b c k
def partAt (m : ℕ) : Fp := part first y w e (m / M.q ^ 2) (m % M.q ^ 2 / M.q) (m % M.q ^ 2 % M.q)
variable {first}
theorem term_three (a b c k : ℕ) : term M first y e 3 a b c k = 0 := by simp [term, levelWeight]
theorem partAt_eq {ab c : ℕ} (hc : c < M.q) : partAt first y w e (M.q * ab + c) = part first y w e (ab / M.q) (ab % M.q) c := by
  have hb := Nat.mod_lt ab (Nat.pos_of_ne_zero M.q_ne)
  obtain ⟨e1, e2, e3⟩ := place_parts (a := ab / M.q) hb hc
  have e0 : M.q * ab + c = M.q ^ 2 * (ab / M.q) + (M.q * (ab % M.q) + c) := by
    conv_lhs => rw [← Nat.div_add_mod ab M.q]
    ring
  rw [partAt, e0, e1, e2, e3]
theorem parts_lines (G : Good M first) :
    ∑ m ∈ range (directions M * M.q ^ 2), partAt first y w e m = ∑ l : M.Line, partAt first y w e (listed M l) := by
  rw [← sum_image (s := univ) (g := listed M) (f := partAt first y w e) fun a _ b _ h => listed_injective h]
  refine (sum_subset (fun m hm => ?_) fun m hm out => ?_).symm
  · obtain ⟨l, -, rfl⟩ := mem_image.1 hm
    exact mem_range.2 (G.listed_lt l)
  · have three : classAt M first m = 3 := le_antisymm (classAt_le m) (not_lt.1 fun c => out (by
      obtain ⟨l, hl⟩ := (G.kept (mem_range.1 hm)).1 c
      exact mem_image.2 ⟨l, mem_univ _, hl⟩))
    simp only [partAt, part, ← add_assoc, Digit.join, three, term_three, sum_const_zero, mul_zero, add_zero]
theorem part_listed (G : Good M first) (l : M.Line) : partAt first y w e (listed M l) +
    4⁻¹ * 40 * w l * e (pointCount M + l) + M.own * w (M.lines + l) * e (pointCount M + (M.lines + l)) =
    w l * short M (publicOf M y) e l + w (M.lines + l) * long M (publicOf M y) e l := by
  have hb := Digit.middle_lt M.q_ne (listed M l)
  have hc := Nat.mod_lt (listed M l % M.q ^ 2) (Nat.pos_of_ne_zero M.q_ne)
  have hl := ((add_assoc ..).symm.trans (Digit.join M.q (listed M l))).symm
  rw [short_eq G hb hc hl, long_eq G hb hc hl, partAt, part, ← hl, lineOf_listed, add_assoc (pointCount M)]
  ring
/-- The parts of all lines and the terms of the own signs add up to the weighted sum of the outputs. -/
theorem parts_sum (G : Good M first) : ∑ m ∈ range (directions M * M.q ^ 2), partAt first y w e m +
    ∑ i ∈ range (2 * M.lines), (if i < M.lines then 4⁻¹ * 40 else M.own : Fp) * w i * e (pointCount M + i) =
    ∑ l : M.Line, w l * short M (publicOf M y) e l + ∑ l : M.Line, w (M.lines + l) * long M (publicOf M y) e l := by
  rw [parts_lines y w e G, two_mul, sum_range_add, sum_range, sum_range, ← add_assoc, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [if_pos l.isLt, if_neg (by omega)]
  exact part_listed y w e G l
end Refine.MoulinBlock.Maps
