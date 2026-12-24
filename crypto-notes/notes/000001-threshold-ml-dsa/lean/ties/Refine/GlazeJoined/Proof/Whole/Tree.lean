import Refine.GlazeJoined.Proof.Whole.Read
import Refine.GlazeJoined.Proof.Setup
/-! # The true nodes lead to the root -/
noncomputable section
namespace Refine.GlazeJoined.Whole
open Classical Finset Rust
open Common (Bytes)
open Fips204 (integerToBits bytesToBits bitsToBytes bitsToInteger)
open Glaze (F Hash Flow)
open Glaze.Argument (eval lagrange part bits element octet many sample)

open Glaze.Argument (ups)
variable (node : Bytes → Bytes → Bytes) (N : ℕ → ℕ → Bytes) (hN : ∀ h i, N (h + 1) i = node (N h (2 * i)) (N h (2 * i + 1)))
include hN
theorem joined (h i : ℕ) : (if i % 2 = 0 then node (N h i) (N h (i ^^^ 1)) else node (N h (i ^^^ 1)) (N h i)) = N (h + 1) (i / 2) := by
  rw [hN, xor_one]
  split_ifs with e
  · rw [show 2 * (i / 2) = i by omega]
  · rw [show 2 * (i / 2) = i - 1 by omega, show i - 1 + 1 = i by omega]
theorem climb_true (h : ℕ) (l : List ℕ) (rest : List Bytes) :
    Glaze.Argument.climb node (l.map fun i => (i, N h i)) ((missing l).map (N h) ++ rest) = some ((ups l).map fun i => (i, N (h + 1) i), rest) := by
  fun_induction missing l with
  | case1 => rfl
  | case2 i => simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, Glaze.Argument.climb, ups, joined node N hN]
  | case3 i j t c ih =>
    simp only [List.map_cons]
    rw [Glaze.Argument.climb.eq_def]
    simp only
    rw [if_pos c, ih, ups, if_pos c, Option.map_some, List.map_cons, hN, c.2, show 2 * (i / 2) = i by omega]
  | case4 i j t c ih =>
    simp only [List.map_cons, List.cons_append]
    rw [Glaze.Argument.climb.eq_def]
    simp only
    rw [if_neg c, ← List.map_cons (f := fun i => (i, N h i)), ih, ups, if_neg c, Option.map_some, List.map_cons, joined node N hN]
theorem levels_true (l : List ℕ) (k : ℕ) (rest : List Bytes) :
    (List.range k).foldlM (fun s _ => Glaze.Argument.climb node s.1 s.2) (l.map fun i => (i, N 0 i),
      ((List.range k).flatMap fun h => (missing (ups^[h] l)).map (N h)) ++ rest) = some ((ups^[k] l).map fun i => (i, N k i), rest) := by
  induction k generalizing rest with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldlM_append, List.flatMap_append, List.flatMap_singleton, List.append_assoc, ih, Function.iterate_succ_apply']
    simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil, climb_true node N hN]; rfl
theorem root_true (l : List ℕ) (h : l.Pairwise (· < ·)) (b : ∀ p ∈ l, p < 2 ^ 14) (h0 : l ≠ []) :
    (List.range 14).foldlM (fun s _ => Glaze.Argument.climb node s.1 s.2) (l.map fun i => (i, N 0 i), (wanted l).map fun x => N x.1 x.2) = some ([(0, N 14 0)], []) := by
  have top : ups^[14] l = [0] := by
    rw [(level_eq l h 14).2, List.map_congr_left fun p m => Nat.div_eq_of_lt (b p m), List.map_const']
    obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (fun e => h0 (List.length_eq_zero_iff.1 e))
    rw [e, List.replicate_dedup (Nat.succ_ne_zero n)]
  have := levels_true node N hN l 14 []
  rw [top, List.append_nil] at this
  rw [wanted_eq l h, List.map_flatMap]
  simp only [List.map_map, Function.comp_def]
  exact this
omit hN
theorem grown_length (H S) (leaf : ℕ → Bytes) (hl : ∀ i, (leaf i).length = S.hash) (h i) : (grown H S leaf h i).length = S.hash := by
  cases h with
  | zero => exact hl i
  | succ h => exact short_length ..
theorem cut_flat (n m : ℕ) (f : ℕ → Bytes) (hf : ∀ i, (f i).length = n) (j : ℕ) (hj : j < m) : (cut n m ((List.range m).flatMap f))[j]! = f j := by
  have len (k : ℕ) : ((List.range k).flatMap f).length = n * k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, hf, Nat.mul_succ]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [getElem!_pos _ _ (by simp [cut])]
  simp only [cut, List.getElem_map, List.getElem_range]
  rw [add_assoc, List.range_add, List.flatMap_append, List.drop_left' (len j), add_comm d, List.range_add, List.map_append, List.flatMap_append]
  exact List.take_left' (by simp [hf]) |>.trans (by simp)
/-- Above the cap of the true leaves, the tree on the cap is the tree on the leaves. -/
theorem grown_cap (H S) (leaf : ℕ → Bytes) (h i : ℕ) (hi : i < 2 ^ (9 - h)) (hh : h ≤ 9) :
    grown H S ((cut S.hash 512 ((List.range 512).flatMap (grown H S leaf 5)))[·]!) h i = grown H S leaf (h + 5) i := by
  induction h generalizing i with
  | zero => exact cut_flat _ _ _ (fun _ => short_length ..) i hi
  | succ h ih =>
    have : 2 ^ (9 - h) = 2 * 2 ^ (9 - (h + 1)) := by rw [← pow_succ']; congr 1; omega
    rw [grown, ih _ (by omega) (by omega), ih _ (by omega) (by omega), add_right_comm]; rfl

end Refine.GlazeJoined.Whole
