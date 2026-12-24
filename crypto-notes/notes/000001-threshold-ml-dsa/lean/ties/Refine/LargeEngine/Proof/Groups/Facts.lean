import Refine.LargeEngine.Proof.Setup.Base
import Refine.LargeEngine.Proof.Keys
/-! # Roles, carried groups, parts and pads -/
noncomputable section
namespace Refine.LargeEngine.Proof.Threes
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.points (Terms)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Calls Pairs Setup
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-! ## Groups -/
theorem group_shape {n j : ℕ} {G : List ℕ} (h : G ∈ groupsOf n j) (hj : j < n) :
    ∃ x y z, G = [x, y, z] ∧ x < y ∧ y < z ∧ z < n ∧ (x = j ∨ y = j ∨ z = j) := by
  obtain ⟨a, b, h1, h2, h3, h4, rfl⟩ := mem_groups.1 h
  exact ⟨_, _, _, rfl, by omega⟩
theorem roles_of {n j : ℕ} {G : List ℕ} (h : G ∈ groupsOf n j) (hj : j < n) : (role G 0 < n ∧ role G 1 < n ∧ role G 2 < n) ∧
    (role G 0 ≠ role G 1 ∧ role G 0 ≠ role G 2 ∧ role G 1 ≠ role G 2) ∧ (role G 0 = j ∨ role G 1 = j ∨ role G 2 = j) := by
  obtain ⟨x, y, z, rfl, h⟩ := group_shape h hj
  have : [x, y, z].sum % 3 = 0 ∨ [x, y, z].sum % 3 = 1 ∨ [x, y, z].sum % 3 = 2 := by omega
  rcases this with c | c | c <;> simp only [role, c] <;> simp <;> omega
theorem roles_at {n j i : ℕ} (hi : i < (groupsOf n j).length) (hj : j < n) : let G := (groupsOf n j)[i]!
    (role G 0 < n ∧ role G 1 < n ∧ role G 2 < n) ∧
    (role G 0 ≠ role G 1 ∧ role G 0 ≠ role G 2 ∧ role G 1 ≠ role G 2) ∧ (role G 0 = j ∨ role G 1 = j ∨ role G 2 = j) := by
  rw [getElem!_pos _ i hi]; exact roles_of (List.getElem_mem hi) hj
theorem others_nodup (n j : ℕ) : (others n j).Nodup := List.nodup_range.filter _
theorem groups_nodup (n j : ℕ) : (groupsOf n j).Nodup := by
  induction n with
  | zero => simp [groupsOf]
  | succ n ih =>
    rw [groupsOf_succ]
    split
    · simpa using ih
    refine List.nodup_append.2 ⟨ih, (others_nodup n j).map_on fun a ha b hb e => ?_, fun G hG H hH e => ?_⟩
    · exact (triple_inj (mem_others.1 ha).1 (mem_others.1 hb).1 e).1
    · obtain ⟨a, b, h1, h2, -, -, rfl⟩ := mem_groups.1 hG
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hH
      have := triple_inj h1 (mem_others.1 hc).1 e
      omega
theorem groups_small {n j : ℕ} (hj : j < n) (h : n ≤ 256) : (groupsOf n j).length < 2 ^ 15 := by
  have := groups_count hj
  have := Nat.mul_le_mul (show n - 1 ≤ 255 by omega) (show n - 2 ≤ 254 by omega)
  omega
theorem zip_range {α : Type} [Inhabited α] (l : List α) : l.zipIdx = (List.range l.length).map fun i => (l[i]!, i) :=
  List.ext_getElem (by simp) fun i a b => by
    have : i < l.length := by simpa using a
    simp [this]
theorem map_range {α β : Type} [Inhabited α] (l : List α) (f : α → β) : l.map f = (List.range l.length).map fun i => f l[i]! :=
  List.ext_getElem (by simp) fun i a b => by
    have : i < l.length := by simpa using a
    simp [this]
theorem carried_eq (n j a b : ℕ) : carriedBy n j a b =
    (List.range (groupsOf n j).length).filter fun i => role (groupsOf n j)[i]! 0 = a ∧ role (groupsOf n j)[i]! 2 = b := by
  rw [carriedBy, zip_range, List.filter_map, List.map_map]
  simp [Function.comp_def]
theorem mem_carried {n j a b i : ℕ} : i ∈ carriedBy n j a b ↔
    i < (groupsOf n j).length ∧ role (groupsOf n j)[i]! 0 = a ∧ role (groupsOf n j)[i]! 2 = b := by simp [carried_eq]
theorem carried_nodup (n j a b : ℕ) : (carriedBy n j a b).Nodup := by rw [carried_eq]; exact List.nodup_range.filter _
theorem carried_small {n j : ℕ} (hj : j < n) (h : n ≤ 256) (a b : ℕ) : (carriedBy n j a b).length < 2 ^ 15 := by
  rw [carried_eq]
  exact (List.length_filter_le ..).trans_lt (by simpa using groups_small hj h)
theorem carried_self {n j : ℕ} (hj : j < n) (a : ℕ) : carriedBy n j a a = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun i hi => by
    obtain ⟨h1, h2⟩ := mem_carried.1 hi
    have := roles_at h1 hj
    omega

/-! ## Parts -/
theorem total_step {j : ℕ} {len : ℕ → ℕ} (h : len j = 0) (v : ℕ) : total (v + 1) j len = total v j len + len v := by
  rw [total_succ]; split <;> simp_all
theorem total_room {n j v : ℕ} {len : ℕ → ℕ} (h : len j = 0) (hv : v < n) : total v j len + len v ≤ total n j len :=
  total_step h v ▸ total_mono hv
theorem others_flat {α : Type} (n j : ℕ) (f : ℕ → List α) :
    (others (n + 1) j).flatMap f = (others n j).flatMap f ++ if n = j then [] else f n := by
  rw [others_succ, List.flatMap_append]; split <;> simp

/-! ## Pads -/
theorem padded_length (t : Tape) (x : Bytes) : (padded t x).length = x.length := by simp [padded, xorBytes, Mldsa.read]
theorem padded_at (t : Tape) (x : Bytes) {i : ℕ} (h : i < x.length) :
    (padded t x)[i]'(by rwa [padded_length]) = .ofNat 256 ((t i).val ^^^ x[i].val) := by simp [padded, xorBytes, Mldsa.read]
theorem padded_piece (t : Tape) (x : Bytes) {a k : ℕ} (h : a + k ≤ x.length) :
    ((padded t x).drop a).take k = xorBytes (read t a k) ((x.drop a).take k) := by
  refine List.ext_getElem (by simp [padded_length, xorBytes, Mldsa.read]) fun i h1 h2 => ?_
  have : i < k := by simp at h1; omega
  simp only [List.getElem_take, List.getElem_drop]
  rw [padded_at t x (by omega)]
  simp [xorBytes, Mldsa.read]
theorem flat_at {α : Type} [Inhabited α] (f : ℕ → List α) : ∀ (C : List ℕ) (i : ℕ), (∀ c ∈ C, (f c).length = 32) → i < 32 * C.length →
    (C.flatMap f)[i]! = (f C[i / 32]!)[i % 32]!
  | [], i, _, h => by simp at h
  | c :: C, i, hl, h => by
    have l := hl c (by simp)
    rw [List.flatMap_cons]
    by_cases e : i < 32
    · rw [Nat.div_eq_of_lt e, Nat.mod_eq_of_lt e]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (l ▸ e)]
    · obtain ⟨k, rfl⟩ : ∃ k, i = 32 + k := ⟨i - 32, by omega⟩
      rw [Nat.add_div_left _ (by norm_num), Nat.add_mod_left, List.getElem!_cons_succ,
        ← flat_at f C k (fun c hc => hl c (by simp [hc])) (by simp at h; omega)]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (show (f c).length ≤ 32 + k by omega), l]
/-- A row of strings of 64 bytes with two of them left out. -/
theorem row_without (f : ℕ → Bytes) {n lo hi : ℕ} (h : lo < hi) (hn : hi < n) (hf : ∀ c, (f c).length = 64) :
    let row := (List.range n).flatMap f
    row.take (64 * lo) ++ (row.drop (64 * lo + 64)).take (64 * hi - (64 * lo + 64)) ++ row.drop (64 * hi + 64) =
      ((List.range n).filter fun c => c ≠ lo ∧ c ≠ hi).flatMap f := by
  obtain ⟨m, rfl⟩ : ∃ m, hi = lo + 1 + m := ⟨hi - lo - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, n = lo + 1 + m + 1 + r := ⟨n - (lo + 1 + m) - 1, by omega⟩
  have e : List.range (lo + 1 + m + 1 + r) =
      List.range' 0 lo ++ ([lo] ++ (List.range' (lo + 1) m ++ ([lo + 1 + m] ++ List.range' (lo + 1 + m + 1) r))) := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [List.getElem_range, List.getElem_append, List.length_range', List.getElem_range', List.length_singleton, List.getElem_singleton]
    split_ifs <;> omega
  have keep (a k : ℕ) (h : a + k ≤ lo ∨ lo < a ∧ a + k ≤ lo + 1 + m ∨ lo + 1 + m < a) :
      (List.range' a k).filter (fun c => c ≠ lo ∧ c ≠ lo + 1 + m) = List.range' a k :=
    List.filter_eq_self.2 fun c hc => by simp at hc ⊢; omega
  have len (a k : ℕ) : ((List.range' a k).flatMap f).length = 64 * k := by rw [flat_length fun c _ => hf c]; simp
  intro row
  simp only [row, e, List.filter_append, keep 0 lo (by omega), keep (lo + 1) m (by omega), keep (lo + 1 + m + 1) r (by omega), List.flatMap_append,
    List.flatMap_singleton]
  have l1 := len 0 lo; have l2 := len (lo + 1) m
  generalize (List.range' 0 lo).flatMap f = A at *
  generalize (List.range' (lo + 1) m).flatMap f = B at *
  rw [List.take_left' l1, ← List.append_assoc A (f lo), List.drop_left' (by simp [l1, hf]), List.take_left' (by omega),
    ← List.append_assoc _ B, ← List.append_assoc _ (f _), List.drop_left' (by simp [l1, l2, hf]; omega)]
  simp

end Refine.LargeEngine.Proof.Threes
