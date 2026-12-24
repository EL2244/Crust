import Refine.MoulinUnaided.Proof.Program.Block
import Refine.MoulinUnaided.Proof.Scalar
/-! # The numbers, pairs and comparisons of an attempt, by their places -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)

variable {k : Kind} {a u : ℕ} {V : View}

theorem numbers_val : moulin_core.dist.NUMBERS.val = 12 := by unfold moulin_core.dist.NUMBERS; rfl
theorem candidates_val : moulin_core.dist.CANDIDATES.val = 2 := by unfold moulin_core.dist.CANDIDATES; rfl
theorem number_bits_val : moulin_core.dist.NUMBER_BITS.val = 46 := by unfold moulin_core.dist.NUMBER_BITS; rfl
theorem noise_bits_val : moulin_core.dist.NOISE_BITS.val = 124 := by unfold moulin_core.dist.NOISE_BITS; rfl
theorem period_val : moulin_core.dist.NOISE_PERIOD.val = 31 := by unfold moulin_core.dist.NOISE_PERIOD; rfl
theorem candidate_bits_val : moulin_core.dist.CANDIDATE_BITS.val = 44 := by unfold moulin_core.dist.CANDIDATE_BITS; rfl
theorem cell_count : moulin_core.dist.CELLS.val = 120 := by unfold moulin_core.dist.CELLS; rfl
theorem cell_log_val : (UScalar.cast .Usize moulin_core.dist.CELL_LOG).val = 37 := by
  rw [castSize]; unfold moulin_core.dist.CELL_LOG; rfl
theorem seven_bits : moulin_core.dist.TOP_BITS ⦃ (r : Usize) => r.val = 7 ⦄ := by
  have := cell_log_val; have := candidate_bits_val
  unfold moulin_core.dist.TOP_BITS
  simp only [Std.lift, bind_tc_ok]
  step as ⟨r, hr⟩
  omega
theorem sets_val : maps.SETS ⦃ (r : Usize) => r.val = 128 ⦄ := by
  unfold maps.SETS
  refine spec_bind seven_bits fun i hi => ?_
  have : i.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨r, hr⟩
  rw [hr, hi]
  cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *]
theorem thresholds_val : ∀ r < 13, (moulin_core.dist.THRESHOLDS.val[r]!).1.val = min r 11 ∧
    (moulin_core.dist.THRESHOLDS.val[r]!).2.1.val = Moulin.Proof.th (.ofNat 13 r) ∧ Moulin.Proof.th (.ofNat 13 r) < 4 ^ 23 ∧
    (moulin_core.dist.THRESHOLDS.val[r]!).2.2.val = 31 + min r 11 := by
  unfold moulin_core.dist.THRESHOLDS; decide
theorem threshold_at {i : Usize} (hi : i.val < 13) : Array.index_usize moulin_core.dist.THRESHOLDS i ⦃ x => x.1.val = min i.val 11 ∧
    x.2.1.val = Moulin.Proof.th (.ofNat 13 i.val) ∧ Moulin.Proof.th (.ofNat 13 i.val) < 4 ^ 23 ∧ x.2.2.val = 31 + min i.val 11 ⦄ :=
  spec_mono (array_gives _ hi) fun _ e => e ▸ thresholds_val i hi

theorem try_block (hk : k.Valid) (ha : a < 4 * k.blocks) : k.Block (tn a).1 ∧ Tn.no (tn a) = a := by
  cases k <;> simp only [Kind.blocks] at ha <;> try omega
  obtain ⟨-, h8⟩ := hk
  refine ⟨⟨_, rfl, ?_⟩, ?_⟩ <;> simp only [tn, Tn.no, Fin.val_ofNat] <;> omega
theorem numOf_lt (hu : u < 12) : numOf a u = .U (tn a) (.ofNat _ u) := if_pos hu
theorem numOf_cand (c : Fin 2) : numOf a (12 + c) = .cand (.try (tn a) c) := by
  rw [numOf, if_neg (by omega), Nat.add_sub_cancel_left, ofNat_fin]
/-- The pairs of bits of number u, and the place of its first pair. -/
def gOf (u : ℕ) : ℕ := if u < 12 then 23 else 22
def offOf (u : ℕ) : ℕ := if u < 12 then 23 * u else 276 + 22 * (u - 12)
def uOf (i : ℕ) : ℕ := if i < 276 then i / 23 else 12 + (i - 276) / 22
theorem numOf_g (a u : ℕ) : (numOf a u).g = gOf u := by unfold numOf gOf; split_ifs <;> rfl
theorem numOf_uses (hb : k.Block (tn a).1) (u : ℕ) : (numOf a u).Uses k := by unfold numOf; split_ifs <;> exact hb
theorem off_succ (hu : u < 14) : offOf (u + 1) = offOf u + gOf u ∧ offOf (u + 1) ≤ 320 := by
  unfold offOf gOf; split_ifs <;> omega
theorem uOf_off {t : ℕ} (hu : u < 14) (ht : t < gOf u) : uOf (offOf u + t) = u := by
  unfold uOf offOf gOf at *; split_ifs at * <;> omega
theorem uOf_lt {i : ℕ} (hi : i < 320) : uOf i < 14 ∧ offOf (uOf i) ≤ i ∧ i - offOf (uOf i) < gOf (uOf i) := by
  unfold offOf gOf uOf; split_ifs <;> omega
theorem each_pairs {α : Type} (F : ℕ → ℕ → α) : ((List.range 14).flatMap fun u => (List.range (gOf u)).map (F u)) =
    (List.range 320).map fun i => F (uOf i) (i - offOf (uOf i)) := by
  have e : ((List.range 14).flatMap fun u => (List.range (gOf u)).map (Prod.mk u)) =
      (List.range 320).map fun i => (uOf i, i - offOf (uOf i)) := by decide +kernel
  simpa only [List.map_flatMap, List.map_map, Function.comp_def] using congrArg (List.map fun x : ℕ × ℕ => F x.1 x.2) e
/-- The source of bit t of a number, and the blind of its pair t. -/
def bitSign (n : NumId) (t : ℕ) : Sign := .bit n (.ofNat _ (t / 2)) (.ofNat _ t)
def pairBlind (a i : ℕ) : Blind := .pair (numOf a (uOf i)) (.ofNat _ (i - offOf (uOf i)))
theorem pair_ties (a : ℕ) : each 14 (fun u => pairTies (numOf a u)) = ties 320 fun i => .blind (pairBlind a i) := by
  have e (u) : pairTies (numOf a u) = (List.range (gOf u)).map fun t => Lab.tie (.blind (.pair (numOf a u) (.ofNat _ t))) := by
    rw [← numOf_g a u]; rfl
  simp only [each, e]
  exact each_pairs _
theorem bitSign_no (hu : u < 14) {t : ℕ} (ht : t < 2 * gOf u) : k.fixed (.sign (bitSign (numOf a u) t)) = none ∧
    k.signNo (bitSign (numOf a u) t) = k.tryAt (tn a) + (if u < 12 then 46 * u else 676 + 44 * (u - 12)) + t := by
  unfold gOf at ht
  by_cases h : u < 12
  · rw [numOf_lt h]
    simp only [if_pos h] at ht ⊢
    exact ⟨rfl, by simp only [bitSign, Kind.signNo, Fin.val_ofNat, NumId.g]; omega⟩
  · rw [numOf, if_neg h]
    simp only [if_neg h] at ht ⊢
    exact ⟨rfl, by simp only [bitSign, Kind.signNo, Fin.val_ofNat, NumId.g]; omega⟩
theorem pair_no (hu : u < 14) {t : ℕ} (ht : t < gOf u) :
    k.blindNo (.pair (numOf a u) (.ofNat _ t)) = k.tryAt (tn a) + 764 + (offOf u + t) := by
  unfold offOf gOf at *
  by_cases h : u < 12
  · rw [numOf_lt h]
    simp only [if_pos h] at *
    simp only [Kind.blindNo, Fin.val_ofNat, NumId.g]; omega
  · rw [numOf, if_neg h]
    simp only [if_neg h] at *
    simp only [Kind.blindNo, Fin.val_ofNat, NumId.g]; omega
theorem pairBlind_no {i : ℕ} (hi : i < 320) : k.blindNo (pairBlind a i) = k.tryAt (tn a) + 764 + i := by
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
theorem take_more {α : Type} {l : List α} {i : ℕ} {x : α} (h : l[i]? = some x) : l.take (i + 1) = l.take i ++ [x] := by
  rw [List.take_add_one, h]; rfl
/-- The products of each round of the comparisons. -/
def roundCount (r : ℕ) : ℕ := [328, 163, 75, 30, 15].getD r 0
theorem round_numbers {r : ℕ} (hr : r < 5) :
    ((cmpsOf a).flatMap fun x => (List.range (x.len r - 1)).map fun t => k.blindNo (roundBlind x r t)) =
      List.range' (k.tryAt (tn a) + 764 + taken r (min r 2)) (roundCount r) ∧ taken r (min r 2) + roundCount r = taken (r + 1) (min r 2) ∧
      taken (r + 1) (min r 2) ≤ 1165 ∧ roundCount r ≤ 328 := by
  refine ⟨?_, by interval_cases r <;> decide⟩
  have e : ∀ r < 5, ((List.finRange 13).flatMap fun j : Fin 13 => (List.range ((23 + 2 ^ r - 1) / 2 ^ r - 1)).map fun t =>
      ![320, 672, 1045, 1120, 1150] (.ofNat 5 r) + (![22, 11, 5, 2, 1] (.ofNat 5 r) * j.val + (2 * (t / 2 % 12) + t % 2))) ++
      ((List.finRange 2).flatMap fun j : Fin 2 => (List.range ((22 + 2 ^ r - 1) / 2 ^ r - 1)).map fun t =>
      ![606, 815, 1110, 1146, 1163] (.ofNat 5 r) + (![21, 10, 5, 2, 1] (.ofNat 5 r) * j.val + (2 * (t / 2 % 12) + t % 2))) =
      List.range' (taken r (min r 2)) (roundCount r) := by decide +kernel
  rw [← List.map_add_range', ← e r hr]
  simp only [cmpsOf, List.flatMap_append, List.flatMap_map, List.map_append, List.map_flatMap, List.map_map, Function.comp_def,
    roundBlind, Kind.blindNo, Cmp.len, Fin.val_ofNat, Nat.add_assoc]
theorem good_not_ties {n m x} : Lab.good x ∉ ties n m := fun h => by obtain ⟨_, _, e⟩ := mem_ties.1 h; cases e
end Refine.MoulinUnaided.Prog
