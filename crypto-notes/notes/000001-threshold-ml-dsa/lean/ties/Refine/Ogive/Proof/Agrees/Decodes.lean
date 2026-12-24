import Refine.Ogive.Statement.Agrees.Blocks
import Refine.Ogive.Proof.Agrees.Reads
import Refine.Ogive.Proof.Blocks.Tools
import Refine.Ogive.Proof.Halves.Digits
/-! # The decoder undoes Enc -/
noncomputable section
namespace Refine.Ogive
open Classical Finset
open Common hiding part
open Fips204 (part)
open Blocks

theorem field_pack (w : ℕ) (v : List ℕ) {p : ℕ} (hp : p < v.length) (hv : v[p]! < 2 ^ w) : field (pack w v) (w * p) w = v[p]! := by
  rw [pack, ← self_upTo v, upTo, List.flatMap_map, field_eq fun e he => even_get w (v[·]!) hp he, Nat.mod_eq_of_lt hv]
  simp [hp]
theorem field_left (a b : Bytes) {i w : ℕ} (h : i + w ≤ 8 * a.length) : field (a ++ b) i w = field a i w :=
  sum_congr rfl fun e he => by
    have := mem_range.1 he
    rw [bitAt, bitAt, List.getD_append _ _ _ _ (by omega)]
theorem digit_of {L : ℕ} (hL : 1 < L) : ∀ (l : List ℕ) (i : ℕ), (∀ y ∈ l, y < L) → Nat.ofDigits L l / L ^ i % L = l[i]!
  | [], i, _ => by simp
  | a :: l, 0, h => by simp [Nat.ofDigits_cons, Nat.mod_eq_of_lt (h a (.head _))]
  | a :: l, i + 1, h => by
    rw [Nat.ofDigits_cons, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (h a (.head _)),
      Nat.zero_add, digit_of hL l i fun y hy => h y (.tail _ hy)]
    rfl
theorem sum_list_map_range_eq (n : ℕ) {f : ℕ → ℕ} : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
theorem decodes : Decodes := by
  intro ρ hρ v lv bv
  have get (p : ℕ) (hp : p < 768) : v[p]! < ρ.m := bv _ (by rw [getElem!_pos v p (by omega)]; exact List.getElem_mem _)
  unfold Row.dec
  dsimp only
  rw [if_neg (not_not.2 (enc_length hρ lv))]
  by_cases he : ρ.Even
  · rw [if_pos he, Row.enc, if_pos he]
    refine congrArg some ?_
    conv_rhs => rw [← self_upTo v, lv]
    exact List.map_congr_left fun p hp => field_pack _ _ (by simp at hp; omega) ((Row.even_sizes he).2.1 ▸ get p (by simpa using hp))
  obtain ⟨g1, g2, g3, -, g5, g6, -, -, g9⟩ := Row.group_facts (Row.odd hρ he)
  have gb := group_bits (Row.odd hρ he)
  have l4 : (pack 4 (v.map (· / ρ.L))).length = 384 := by rw [pack_length, List.length_map, lv]
  generalize hD : (fun n => Nat.ofDigits ρ.L (part (v.map (· % ρ.L)) (ρ.full * n) ρ.full)) = D
  have lt (n : ℕ) : D n < ρ.L ^ ρ.digits n := by
    have : part (v.map (· % ρ.L)) (ρ.full * n) ρ.full = (part v (ρ.full * n) ρ.full).map (· % ρ.L) := by simp [part, List.map_take, List.map_drop]
    rw [← hD]; dsimp only; rw [this]
    refine (digits_lt g1 _).trans_eq ?_
    simp [part, lv, Row.digits]
  have e : ρ.enc v = pack 4 (v.map (· / ρ.L)) ++ bitString ((List.range ρ.groups).flatMap fun n => lowBits (ρ.span (ρ.digits n)) (D n)) := by
    rw [Row.enc, if_neg he, ← hD]
  have len := flat_len (fun n => lowBits (ρ.span (ρ.digits n)) (D n)) (fun n => ρ.span (ρ.digits n)) (fun _ => lowBits_length ..) ρ.groups
  rw [← sum_list_map_range_eq ρ.groups, gb] at len
  have grp (n : ℕ) (hn : n < ρ.groups) : field (bitString ((List.range ρ.groups).flatMap fun n => lowBits (ρ.span (ρ.digits n)) (D n)))
      (ρ.span ρ.full * n) (ρ.span (ρ.digits n)) = D n := by
    rw [field_eq (x := D n) fun j hj => ?_]
    · exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_sub_one_of_lt (lt n)) (Nat.lt_size_self _))
    · have := flat_get (fun n => lowBits (ρ.span (ρ.digits n)) (D n)) (fun n => ρ.span (ρ.digits n)) (fun _ => lowBits_length ..) hn hj
      rw [← sum_list_map_range_eq n, (g9 n hn).2.2.1] at this
      rw [this]; simp [lowBits, List.getD_eq_getElem?_getD, hj]
  rw [if_neg he, e, List.drop_left' l4, if_pos ⟨⟨by rw [bitString_length, len], fun i hi => by
    rw [bitAt_bitString, List.getD_eq_default _ _ (by omega)]⟩, fun n hn => by rw [grp n hn]; exact lt n⟩]
  refine congrArg some ?_
  conv_rhs => rw [← self_upTo v, lv]
  refine List.map_congr_left fun p hp => ?_
  have hp : p < 768 := by simpa using hp
  have d := Nat.div_add_mod p ρ.full
  have m := Nat.mod_lt p g3
  have hi : (v.map (· / ρ.L))[p]! = v[p]! / ρ.L := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show p < v.length by omega)]
  have lo : (v.map (· % ρ.L))[p]! = v[p]! % ρ.L := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show p < v.length by omega)]
  rw [field_left _ _ (by omega), field_pack 4 _ (by simp; omega) (by
      rw [hi]; exact Nat.div_lt_of_lt_mul (by have := get p hp; rw [g5] at this; omega)), hi, grp _ ((g6 _).2 (by omega)), ← hD]
  dsimp only
  rw [digit_of g1 _ _ fun y hy => ?_, Desk.part_get _ _ _ _ m, d, lo, Nat.div_add_mod]
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop (List.mem_of_mem_take hy))
  exact Nat.mod_lt _ (by omega)
end Refine.Ogive
