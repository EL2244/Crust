import Refine.MoulinUnaided.Proof.Program.NoisePure
import Refine.MoulinBlock.Proof.Program.NoiseDefs
/-! # The numbers, pairs and comparisons of an attempt, by their places -/
noncomputable section
namespace Refine.MoulinBlock.Prog
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout
open _root_.Block.Joined (Tn Coord)

variable {k : Kind} {a u : ℕ} {V : View}

theorem numOf_lt (hu : u < 12) : numOf a u = .U (tn a) (.ofNat _ u) := if_pos hu
theorem numOf_cand (c : Fin 2) : numOf a (12 + c) = .cand (.try (tn a) c) := by
  rw [numOf, if_neg (by omega), Nat.add_sub_cancel_left, ofNat_fin]
theorem numOf_g (a u : ℕ) : (numOf a u).g = gOf u := by unfold numOf gOf; split_ifs <;> rfl
theorem numOf_uses (hb : k = .block) (u : ℕ) : (numOf a u).Uses k := by unfold numOf; split_ifs <;> exact hb
/-- The source of bit t of a number, and the blind of its pair t. -/
def bitSign (n : NumId) (t : ℕ) : Sign := .bit n (.ofNat _ (t / 2)) (.ofNat _ t)
def pairBlind (a i : ℕ) : Blind := .pair (numOf a (uOf i)) (.ofNat _ (i - offOf (uOf i)))
theorem pair_ties (a : ℕ) : each 14 (fun u => pairTies (numOf a u)) = ties 320 fun i => .blind (pairBlind a i) := by
  have e (u) : pairTies (numOf a u) = (List.range (gOf u)).map fun t => Lab.tie (.blind (.pair (numOf a u) (.ofNat _ t))) := by
    rw [← numOf_g a u]; rfl
  simp only [each, e]
  exact each_pairs _
theorem bitSign_no (hu : u < 14) {t : ℕ} (ht : t < 2 * gOf u) : k.fixed (.sign (bitSign (numOf a u) t)) = none ∧
    signNo (bitSign (numOf a u) t) = tryAt (tn a) + (if u < 12 then 46 * u else 676 + 44 * (u - 12)) + t := by
  unfold gOf at ht
  by_cases h : u < 12
  · rw [numOf_lt h]
    simp only [if_pos h] at ht ⊢
    exact ⟨rfl, by simp only [bitSign, signNo, Fin.val_ofNat, NumId.g]; omega⟩
  · rw [numOf, if_neg h]
    simp only [if_neg h] at ht ⊢
    exact ⟨rfl, by simp only [bitSign, signNo, Fin.val_ofNat, NumId.g]; omega⟩
theorem pair_no (hu : u < 14) {t : ℕ} (ht : t < gOf u) :
    blindNo (.pair (numOf a u) (.ofNat _ t)) = tryAt (tn a) + 764 + (offOf u + t) := by
  unfold offOf gOf at *
  by_cases h : u < 12
  · rw [numOf_lt h]
    simp only [if_pos h] at *
    simp only [blindNo, Fin.val_ofNat, NumId.g]; omega
  · rw [numOf, if_neg h]
    simp only [if_neg h] at *
    simp only [blindNo, Fin.val_ofNat, NumId.g]; omega
theorem pairBlind_no {i : ℕ} (hi : i < 320) : blindNo (pairBlind a i) = tryAt (tn a) + 764 + i := by
  obtain ⟨h1, h2, h3⟩ := uOf_lt hi
  rw [pairBlind, pair_no h1 h3, Nat.add_sub_cancel' h2]
theorem pairBlind_off (hu : u < 14) {t : ℕ} (ht : t < gOf u) : pairBlind a (offOf u + t) = .pair (numOf a u) (.ofNat _ t) :=
  have e (v) (hv : v = u) : Blind.pair (numOf a v) (.ofNat _ (offOf u + t - offOf v)) = .pair (numOf a u) (.ofNat _ t) := by
    subst hv; rw [Nat.add_sub_cancel_left]
  e _ (uOf_off hu ht)
theorem all_bits (n : NumId) (P : Sign → Prop) : (∀ t < 2 * n.g, P (bitSign n t)) ↔ ∀ e j, P (.bit n e j) := by
  refine ⟨fun h e j => ?_, fun h t _ => h _ _⟩
  have := h (2 * e + j) (by omega)
  rwa [bitSign, show (2 * e.val + j.val) / 2 = e by omega, ofNat_fin,
    show Fin.ofNat 2 (2 * e.val + j.val) = j from Fin.ext (by simp only [Fin.val_ofNat]; omega)] at this
theorem bit_high (n : NumId) (t : ℕ) : bitOf V n (1 + 2 * t) = V.bit (.bit n (.ofNat _ t) 1) := by
  rw [bitOf, show (1 + 2 * t) / 2 = t by omega, show Fin.ofNat 2 (1 + 2 * t) = 1 from Fin.ext (by simp only [Fin.val_ofNat]; omega)]
theorem bit_low (n : NumId) (t : ℕ) : bitOf V n (2 * t) = V.bit (.bit n (.ofNat _ t) 0) := by
  rw [bitOf, show 2 * t / 2 = t by omega, show Fin.ofNat 2 (2 * t) = 0 from Fin.ext (by simp only [Fin.val_ofNat]; omega)]

theorem cmps_th {r : ℕ} (hr : r < 13) : (cmpsOf a)[r]? = some (.th (tn a) (.ofNat _ r)) := by interval_cases r <;> rfl
theorem cmps_good (c : Fin 2) : (cmpsOf a)[13 + c.val]? = some (.good (.try (tn a) c)) := by fin_cases c <;> rfl
theorem round_numbers {r : ℕ} (hr : r < 5) :
    ((cmpsOf a).flatMap fun x => (List.range (x.len r - 1)).map fun t => blindNo (roundBlind x r t)) =
      List.range' (tryAt (tn a) + 764 + taken r (min r 2)) (roundCount r) ∧ taken r (min r 2) + roundCount r = taken (r + 1) (min r 2) ∧
      taken (r + 1) (min r 2) ≤ 1165 ∧ roundCount r ≤ 328 := by
  refine ⟨?_, by interval_cases r <;> decide⟩
  have e : ∀ r < 5, ((List.finRange 13).flatMap fun j : Fin 13 => (List.range ((23 + 2 ^ r - 1) / 2 ^ r - 1)).map fun t =>
      ![320, 672, 1045, 1120, 1150] (.ofNat 5 r) + (![22, 11, 5, 2, 1] (.ofNat 5 r) * j.val + (2 * (t / 2 % 12) + t % 2))) ++
      ((List.finRange 2).flatMap fun j : Fin 2 => (List.range ((22 + 2 ^ r - 1) / 2 ^ r - 1)).map fun t =>
      ![606, 815, 1110, 1146, 1163] (.ofNat 5 r) + (![21, 10, 5, 2, 1] (.ofNat 5 r) * j.val + (2 * (t / 2 % 12) + t % 2))) =
      List.range' (taken r (min r 2)) (roundCount r) := by decide +kernel
  rw [← List.map_add_range', ← e r hr]
  simp only [cmpsOf, List.flatMap_append, List.flatMap_map, List.map_append, List.map_flatMap, List.map_map, Function.comp_def,
    roundBlind, blindNo, Cmp.len, Fin.val_ofNat, Nat.add_assoc]
theorem good_not_ties {n m x} : Lab.good x ∉ ties n m := fun h => by obtain ⟨_, _, e⟩ := mem_ties.1 h; cases e
end Refine.MoulinBlock.Prog
