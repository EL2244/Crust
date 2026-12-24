import Refine.GlazeJoined.Proof.Defs
import Refine.GlazeProof.Proof.MerkleList
import Refine.GlazeProof.Proof.Poly
/-! # The nodes that an opening sends, on lists -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow
open Glaze.Argument (lone ups Sib lone_cons ups_cons ups_le needed)

theorem xor_one (x : ℕ) : x ^^^ 1 = if x % 2 = 0 then x + 1 else x - 1 := by
  split
  · exact Nat.xor_one_of_even (Nat.even_iff.2 ‹_›)
  · exact Nat.xor_one_of_odd (Nat.odd_iff.2 (by omega))
/-- The siblings that a level lacks. -/
def missing : List ℕ → List ℕ
  | [] => []
  | [i] => [i ^^^ 1]
  | i :: j :: rest => if i % 2 = 0 ∧ j = i + 1 then missing rest else (i ^^^ 1) :: missing (j :: rest)
theorem missing_cons (a : ℕ) (t : List ℕ) : missing (a :: t) = if Sib a t then missing t.tail else (a ^^^ 1) :: missing t := by
  cases t <;> simp [missing, Sib]
theorem missing_length (l : List ℕ) : (missing l).length = lone l ∧ lone l + l.length = 2 * (ups l).length := by
  fun_induction lone l with
  | case1 => simp [missing, ups]
  | case2 => simp [missing, ups]
  | case3 i j rest c ih => simp only [missing, ups, if_pos c, List.length_cons]; omega
  | case4 i j rest c ih => simp only [missing, ups, if_neg c, List.length_cons] at *; omega
theorem mem_ups (l : List ℕ) (x : ℕ) : x ∈ ups l ↔ ∃ y ∈ l, x = y / 2 := by
  fun_induction lone l with
  | case1 => simp [ups]
  | case2 => simp [ups]
  | case3 i j rest c ih =>
    simp only [ups, if_pos c, List.mem_cons, ih, exists_eq_or_imp]
    exact ⟨fun h => h.imp_right .inr, fun h => h.elim .inl fun h => h.imp_left fun h => by omega⟩
  | case4 i j rest c ih => simp only [ups, if_neg c, List.mem_cons (b := i / 2), ih, List.mem_cons (b := i), exists_eq_or_imp]
theorem ups_rise (l : List ℕ) (h : l.Pairwise (· < ·)) : (ups l).Pairwise (· < ·) := by
  fun_induction lone l with
  | case1 => simp [ups]
  | case2 => simp [ups]
  | case3 i j rest c ih =>
    simp only [ups, if_pos c, List.pairwise_cons] at *
    refine ⟨fun x m => ?_, ih h.2.2⟩
    obtain ⟨y, m', rfl⟩ := (mem_ups _ _).1 m
    have := h.2.1 y m'; omega
  | case4 i j rest c ih =>
    rw [ups, if_neg c, List.pairwise_cons]
    rw [List.pairwise_cons] at h
    refine ⟨fun x m => ?_, ih h.2⟩
    obtain ⟨y, m', rfl⟩ := (mem_ups _ _).1 m
    have := h.1 j (by simp)
    rcases List.mem_cons.1 m' with rfl | m'
    · omega
    · have := (List.pairwise_cons.1 h.2).1 y m'; omega
theorem missing_eq (l : List ℕ) (h : l.Pairwise (· < ·)) (p : ℕ → Bool) (hp : ∀ x ∈ l, p x = true ↔ x ^^^ 1 ∉ l) :
    missing l = (l.filter p).map (· ^^^ 1) := by
  fun_induction lone l with
  | case1 => rfl
  | case2 i =>
    rw [List.filter_cons_of_pos ((hp i (by simp)).2 (by simp [xor_one]; split <;> omega))]; rfl
  | case3 i j rest c ih =>
    simp only [List.pairwise_cons] at h
    rw [missing, if_pos c, List.filter_cons_of_neg (by rw [hp i (by simp)]; simp [xor_one, c]),
      List.filter_cons_of_neg (by rw [hp j (by simp)]; simp [xor_one, c.2, show ¬ (i + 1) % 2 = 0 by omega])]
    refine ih h.2.2 fun x m => ?_
    have := h.2.1 x m
    rw [hp x (by simp [m]), List.mem_cons, List.mem_cons, or_iff_right, or_iff_right] <;> rw [xor_one] <;> split <;> omega
  | case4 i j rest c ih =>
    rw [List.pairwise_cons] at h
    have lt := h.1 j (by simp)
    have out : i ^^^ 1 ∉ j :: rest := fun m => by
      have := h.1 _ m
      rw [xor_one] at m this
      rcases List.mem_cons.1 m with e | m
      · split at e <;> omega
      · have := (List.pairwise_cons.1 h.2).1 _ m; split at this <;> omega
    rw [missing, if_neg c, List.filter_cons_of_pos ((hp i (by simp)).2 fun m => (List.mem_cons.1 m).elim
      (by rw [xor_one]; split <;> omega) out), List.map_cons, ih h.2 fun x m => ?_]
    rw [hp x (List.mem_cons_of_mem _ m), List.mem_cons (b := i), or_iff_right]
    rintro rfl
    exact out (by rwa [Nat.xor_xor_cancel_right])
theorem level_eq (l : List ℕ) (h : l.Pairwise (· < ·)) (k : ℕ) : (ups^[k] l).Pairwise (· < ·) ∧ ups^[k] l = (l.map (· / 2 ^ k)).dedup := by
  have both : (ups^[k] l).Pairwise (· < ·) ∧ ∀ x, x ∈ ups^[k] l ↔ ∃ y ∈ l, y / 2 ^ k = x := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨ups_rise _ ih.1, fun x => ?_⟩
      simp only [mem_ups, ih.2, pow_succ, ← Nat.div_div_eq_div_mul]
      exact ⟨fun ⟨_, ⟨y, m, e⟩, e'⟩ => ⟨y, m, by rw [e, e']⟩, fun ⟨y, m, e⟩ => ⟨_, ⟨y, m, rfl⟩, e.symm⟩⟩
  have le : (l.map (· / 2 ^ k)).dedup.Pairwise (· ≤ ·) :=
    (List.pairwise_map.2 (h.imp fun {a b} (c : a < b) => show a / 2 ^ k ≤ b / 2 ^ k from Nat.div_le_div_right c.le)).sublist (List.dedup_sublist _)
  have lt : (l.map (· / 2 ^ k)).dedup.Pairwise (· < ·) := (le.and (List.nodup_dedup _)).imp fun c => lt_of_le_of_ne c.1 c.2
  exact ⟨both.1, List.Pairwise.eq_of_mem_iff both.1 lt fun x => by simp [both.2]⟩
theorem wanted_eq (l : List ℕ) (h : l.Pairwise (· < ·)) :
    wanted l = (List.range 14).flatMap fun k => (missing (ups^[k] l)).map (k, ·) := by
  refine List.flatMap_congr fun k _ => ?_
  obtain ⟨h1, h2⟩ := level_eq l h k
  simp only [← h2]
  rw [missing_eq _ h1 (· ^^^ 1 ∉ ups^[k] l) fun _ _ => by simp, List.map_map]; rfl
theorem needed_eq (l : List ℕ) (k : ℕ) : ((List.range k).flatMap fun k => (missing (ups^[k] l)).map (k, ·)).length = needed l k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, needed]; simp [(missing_length _).1]
theorem needed_sum (l : List ℕ) (k : ℕ) : needed l k + l.length = ∑ h ∈ range k, (ups^[h + 1] l).length + (ups^[k] l).length := by
  induction k with
  | zero => simp [needed]
  | succ k ih => have := (missing_length (ups^[k] l)).2; rw [needed, sum_range_succ, Function.iterate_succ_apply']; omega
theorem level_le (l : List ℕ) (h : l.Pairwise (· < ·)) (b : ∀ p ∈ l, p < 2 ^ 14) (k : ℕ) (hk : k ≤ 14) :
    (ups^[k] l).length ≤ min (2 ^ (14 - k)) l.length ∧ ∀ x ∈ ups^[k] l, x < 2 ^ (14 - k) := by
  rw [(level_eq l h k).2]
  have small : ∀ x ∈ (l.map (· / 2 ^ k)).dedup, x < 2 ^ (14 - k) := fun x m => by
    obtain ⟨y, m', rfl⟩ := List.mem_map.1 (List.mem_dedup.1 m)
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hk]; exact b y m'
  refine ⟨le_min ?_ (by simpa using (List.dedup_sublist (l.map (· / 2 ^ k))).length_le), small⟩
  simpa using ((List.nodup_dedup _).subperm fun x m => List.mem_range.2 (small x m)).length_le
/-- A node that is sent lies in its level, beside a node on the path of a position. -/
theorem mem_wanted {l : List ℕ} (h : l.Pairwise (· < ·)) (b : ∀ p ∈ l, p < 2 ^ 14) {x : ℕ × ℕ} (m : x ∈ wanted l) :
    x.1 < 14 ∧ x.2 < 2 ^ (14 - x.1) ∧ ∃ p ∈ l, x.2 / 2 = p / 2 ^ (x.1 + 1) := by
  simp only [wanted, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, List.mem_dedup] at m
  obtain ⟨k, hk, _, ⟨⟨p, mp, rfl⟩, -⟩, rfl⟩ := m
  have lt : p / 2 ^ k < 2 ^ (14 - k) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hk.le]; exact b p mp
  have e : 2 ^ (14 - k) = 2 * 2 ^ (13 - k) := by rw [← pow_succ']; congr 1; omega
  refine ⟨hk, ?_, p, mp, ?_⟩ <;> dsimp only <;> rw [xor_one]
  · generalize p / 2 ^ k = y at *; split <;> omega
  · rw [pow_succ, ← Nat.div_div_eq_div_mul]; generalize p / 2 ^ k = y; split <;> omega

end Refine.GlazeJoined
