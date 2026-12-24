import Refine.NunatakCores.Statement.Batch
import Refine.NunatakCores.Proof.Profile
/-! # The origins of the items of an order -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
open Refine.SeedEngine.Batch.Build (word)

theorem word_val' {n : ℕ} (h : n < 2 ^ 32) : (Build.word n).val = n := usize_mk_val _ (by scalar_tac)
theorem entries_cons (h : Bool) (t : List Bool) : ((h :: t).mapIdx fun i b => (min i 1, b)) = (0, h) :: t.map (1, ·) := by
  rw [List.mapIdx_cons]
  congr 1
  exact List.ext_getElem (by simp) fun i _ _ => by simp
/-- The entries before part i of attempt k, and its own, start the list of all entries. -/
theorem before_prefix (m : List (List Bool)) {k i : ℕ} (hk : k < m.length) (hi : i < m[k]!.length) :
    entries (m.take k ++ [m[k]!.take i]) ++ [(min i 1, (m[k]!)[i]!)] <+: entries m := by
  rw [getElem!_pos m k hk] at *
  have e : entries m = entries (m.take k) ++ (m[k].mapIdx fun i b => (min i 1, b)) ++ entries (m.drop (k + 1)) := by
    conv_lhs => rw [← List.take_append_drop k m, List.drop_eq_getElem_cons hk]
    simp only [entries, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have p : ((m[k].take i).mapIdx fun i b => (min i 1, b)) ++ [(min i 1, (m[k])[i]!)] <+: m[k].mapIdx fun i b => (min i 1, b) := by
    refine List.prefix_iff_eq_take.2 (List.ext_getElem (by simp; omega) fun j h1 h2 => ?_)
    have : j ≤ i := by simp at h1; omega
    rcases Nat.lt_or_eq_of_le this with l | rfl
    · rw [List.getElem_append_left (by simp; omega)]; simp
    · rw [List.getElem_append_right (by simp)]; simp [hi]
  rw [e]
  simp only [entries, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  exact (List.prefix_append_right_inj _).2 (p.trans (List.prefix_append _ _))
theorem entries_length' (c : List (List Bool)) (t : ℕ) (h : ∀ a ∈ c, a.length = 1 + t) : (entries c).length = c.length * (1 + t) := by
  induction c with
  | nil => simp [entries]
  | cons a c ih =>
    have := ih fun a m => h a (List.mem_cons_of_mem _ m)
    simp only [entries, List.flatMap_cons, List.length_append, List.length_mapIdx, List.length_cons] at *
    rw [this, h a List.mem_cons_self]; ring
theorem entries_true (c : List (List Bool)) : (entries c).countP (·.2) = (entries c).count (0, true) + (entries c).count (1, true) := by
  have : ∀ l : List (ℕ × Bool), (∀ x ∈ l, x.1 ≤ 1) → l.countP (·.2) = l.count (0, true) + l.count (1, true) := by
    intro l h
    induction l with
    | nil => rfl
    | cons x l ih =>
      have := ih fun y m => h y (List.mem_cons_of_mem _ m)
      have := h x List.mem_cons_self
      obtain ⟨a, b⟩ := x
      cases b <;> interval_cases a <;> simp_all <;> omega
  refine this _ fun x m => ?_
  obtain ⟨a, -, m⟩ := List.mem_flatMap.1 m
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 m
  exact min_le_right ..
variable {o : items.Order} {t : ℕ}
theorem isNew_origin (k i : ℕ) : IsNew (origin o k i) = !((carries o)[k]!)[i]! := by
  unfold origin; split <;> simp_all [IsNew]
theorem carries_mem (h : ∀ a ∈ o.attempts.val, a.val.length = 1 + t) : ∀ a ∈ carries o, a.length = 1 + t := by simpa [carries] using h
theorem mem_sideOf {side : ℕ} (hs : side < 2) {x : Origin} (m : x ∈ sideOf o side) :
    ∃ k < (carries o).length, ∃ i < (carries o)[k]!.length, min i 1 = side ∧ x = origin o k i := by
  obtain ⟨a, ma, m⟩ := List.mem_flatMap.1 m
  obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 ma
  refine ⟨k, hk, ?_⟩
  rw [getElem!_pos _ k hk]
  split at m
  · obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 m
    simp only [List.length_map, List.length_range] at hi
    exact ⟨i, by omega, by omega, by simp⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_drop_iff_getElem.1 m
    simp only [List.length_map, List.length_range] at hi
    exact ⟨1 + i, by omega, by omega, by simp⟩
theorem side_count (h : ∀ a ∈ o.attempts.val, a.val.length = 1 + t) {side : ℕ} (hs : side < 2) (b : Bool) :
    (sideOf o side).countP (fun x => IsNew x = !b) = tally o side b := by
  simp only [sideOf, originsOf, tally, entries, List.countP_flatMap, List.count_flatMap]
  refine congrArg List.sum (List.ext_getElem (by simp [origins]) fun k h1 h2 => ?_)
  have hk : k < (carries o).length := by simpa using h2
  have e : ((List.range (carries o)[k].length).map (origin o k)).map IsNew = (carries o)[k].map (!·) :=
    List.ext_getElem (by simp) fun i h3 h4 => by
      simp only [List.getElem_map, List.getElem_range, isNew_origin, getElem!_pos (carries o) k hk]
      rw [getElem!_pos (carries o)[k] i (by simpa using h4)]
  have l := carries_mem h _ (List.getElem_mem hk)
  simp only [origins, List.getElem_map, List.getElem_mapIdx, Function.comp]
  generalize (List.range (carries o)[k].length).map (origin o k) = u at e
  generalize (carries o)[k] = a at e l
  obtain _ | ⟨c, a⟩ := a
  · simp only [List.length_nil] at l; omega
  obtain _ | ⟨x, u⟩ := u
  · simp at e
  simp only [List.map_cons, List.cons.injEq] at e
  have f : u.countP (fun x => IsNew x = !b) = (a.map (1, ·)).count (1, b) := by
    have : u.countP (fun x => IsNew x = !b) = (u.map IsNew).countP (· = !b) := by rw [List.countP_map]; rfl
    rw [this, e.2, List.countP_map, List.count, List.countP_map]
    exact List.countP_congr fun y _ => by cases y <;> cases b <;> simp
  have g : (a.map (1, ·)).count (0, b) = 0 := List.count_eq_zero.2 (by simp)
  rw [entries_cons]
  interval_cases side
  · cases b <;> cases c <;> simp_all
  · simpa [List.count_cons] using f
theorem side_length (h : ∀ a ∈ o.attempts.val, a.val.length = 1 + t) (side : ℕ) :
    (sideOf o side).length = attempts o * (if side = 0 then 1 else t) := by
  have : ∀ l : List (List Origin), (∀ a ∈ l, a.length = 1 + t) → (originsOf l side).length = l.length * (if side = 0 then 1 else t) := by
    intro l hl
    induction l with
    | nil => simp [originsOf]
    | cons a l ih =>
      have := ih fun a m => hl a (List.mem_cons_of_mem _ m)
      have := hl a List.mem_cons_self
      simp only [originsOf, List.flatMap_cons, List.length_append, List.length_cons] at *
      rw [‹(List.flatMap _ l).length = _›]
      split_ifs <;> simp only [List.length_take, List.length_drop, this] <;> ring_nf <;> omega
  rw [sideOf, this]
  · simp [origins, carries, attempts]
  · intro a m
    obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 m
    simpa using carries_mem h _ (List.getElem_mem hk)
theorem origin_lt (h : ∀ a ∈ o.attempts.val, a.val.length = 1 + t) (h64 : attempts o ≤ 64) (ht : t ≤ 6) {k i : ℕ} (hk : k < (carries o).length)
    (hi : i < (carries o)[k]!.length) : match origin o k i with
      | .New x => x.val < tally o (min i 1) false
      | .Carried x a => x.val < tally o (min i 1) true ∧ a.val < tally o 0 true + tally o 1 true := by
  have p := before_prefix (carries o) hk hi
  have l := entries_length' _ t (carries_mem h)
  have l' : (entries (carries o)).length ≤ 64 * 7 := by
    rw [l]; exact Nat.mul_le_mul (by simpa [carries, attempts] using h64) (by omega)
  have c1 := fun x => p.sublist.count_le x
  have c2 := p.sublist.countP_le (p := (·.2))
  have b1 := fun x => List.count_le_length (a := x) (l := entries (carries o))
  have b2 := List.countP_le_length (p := (·.2)) (l := entries (carries o))
  unfold origin
  dsimp only
  split_ifs with e
  · have := c1 (min i 1, true)
    have := b1 (min i 1, true)
    simp only [e, List.count_append, List.countP_append, List.count_singleton_self, List.countP_singleton, if_true] at *
    rw [word_val' (by omega), word_val' (by omega), tally, tally, tally, ← entries_true]
    omega
  · have := c1 (min i 1, false)
    have := b1 (min i 1, false)
    simp only [Bool.not_eq_true] at e
    simp only [e, List.count_append, List.count_singleton_self] at *
    rw [word_val' (by omega), tally]
    omega

end Refine.NunatakCores.Prep
