import Refine.Seed.Statement.Session
import Refine.Seed.Proof.TableCode

/-! # Orders of parties -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)

/-! ## Orders -/

theorem val_cast {k : ℕ} (h : k < 3329) : (k : F).val = k := ZMod.val_cast_of_lt h
theorem cast_val (j : F) : ((j.val : ℕ) : F) = j := ZMod.natCast_zmod_val j

/-- A list of points rises. -/
abbrev Rises (l : List F) : Prop := l.Pairwise (·.val < ·.val)

theorem rises_cast {l : List ℕ} (h : l.Pairwise (· < ·)) (hb : ∀ x ∈ l, x < 3329) : Rises (l.map (Nat.cast : ℕ → F)) := by
  rw [Rises, List.pairwise_map]
  exact h.imp_of_mem fun ha hb' hab => by rwa [val_cast (hb _ ha), val_cast (hb _ hb')]

theorem Rises.nodup {l : List F} (h : Rises l) : l.Nodup := List.Pairwise.imp (fun hab e => by subst e; omega) h

theorem Rises.ext {l m : List F} (hl : Rises l) (hm : Rises m) (h : ∀ j, j ∈ l ↔ j ∈ m) : l = m :=
  List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => by omega) hl hm ((List.perm_ext_iff_of_nodup hl.nodup hm.nodup).2 h)

theorem mem_rising {M : Finset F} {j : F} : j ∈ rising M ↔ j ∈ M := by
  simp only [rising, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨⟨j.val, ZMod.val_lt j, cast_val j⟩, h⟩⟩

theorem rising_rises (M : Finset F) : Rises (rising M) :=
  (rises_cast List.pairwise_lt_range fun _ h => List.mem_range.1 h).filter _

theorem rising_eq {M : Finset F} {l : List F} (hl : Rises l) (h : ∀ j, j ∈ l ↔ j ∈ M) : rising M = l :=
  (rising_rises M).ext hl fun j => by rw [mem_rising, h]

theorem rising_toFinset (M : Finset F) : (rising M).toFinset = M := by ext j; simp [mem_rising]

theorem rising_length (M : Finset F) : (rising M).length = #M := by
  rw [← List.toFinset_card_of_nodup (rising_rises M).nodup, rising_toFinset]

theorem rising_empty : rising ∅ = [] := rising_eq .nil (by simp)

theorem rising_low (n : ℕ) (M : Finset F) : rising (low n M) = (rising M).take n :=
  rising_eq ((rising_rises M).sublist (List.take_sublist ..)) fun j => by simp [low]

variable {st : setup.Setup}

theorem mem_committee (hn : st.n.val ≤ 128) {j : F} : j ∈ (model st).committee () ↔ 1 ≤ j.val ∧ j.val ≤ st.n.val := by
  simp only [model, mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; rw [val_cast (by omega)]; omega
  · rintro ⟨h1, h2⟩; exact ⟨j.val - 1, by omega, by rw [Nat.sub_add_cancel h1, cast_val]⟩

theorem parties_rises (hn : st.n.val ≤ 128) : Rises (parties st) :=
  rises_cast (List.pairwise_lt_range' ..) fun x h => by have := List.mem_range'_1.1 h; omega

theorem mem_parties (hn : st.n.val ≤ 128) {j : F} : j ∈ parties st ↔ j ∈ (model st).committee () := by
  rw [mem_committee hn]
  simp only [parties, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨i, hi, rfl⟩; rw [val_cast (by omega)]; omega
  · rintro ⟨h1, h2⟩; exact ⟨j.val, by omega, cast_val j⟩

theorem parties_length : (parties st).length = st.n.val := by simp [parties]

theorem card_committee (hn : st.n.val ≤ 128) : #((model st).committee ()) = st.n.val := by
  rw [← rising_length, rising_eq (parties_rises hn) fun j => mem_parties hn, parties_length]

theorem parties_getD (hn : st.n.val ≤ 128) {α : Type} (g : F → α) (d : α) {j : F} (hj : j ∈ (model st).committee ()) :
    ((parties st).map g).getD (j.val - 1) d = g j := by
  obtain ⟨h1, h2⟩ := (mem_committee hn).1 hj
  rw [List.getD_eq_getElem _ _ (by simp [parties]; omega)]
  simp only [parties, List.getElem_map, List.getElem_range']
  rw [show 1 + 1 * (j.val - 1) = j.val by omega, cast_val]

theorem mem_dom {α : Type} {x : F → Option α} {j : F} :
    j ∈ dom (p := model st) () x ↔ j ∈ (model st).committee () ∧ (x j).isSome := by simp [dom]

theorem dom_sub {α : Type} (x : F → Option α) : dom (p := model st) () x ⊆ (model st).committee () := filter_subset _ _

theorem mem_present {α : Type} {l : List F} {x : F → Option α} {y : F × α} : y ∈ present l x ↔ y.1 ∈ l ∧ x y.1 = some y.2 := by
  obtain ⟨j, a⟩ := y
  simp only [present, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  exact ⟨fun ⟨i, hi, b, hb, e1, e2⟩ => by subst e1 e2; exact ⟨hi, hb⟩, fun ⟨h1, h2⟩ => ⟨j, h1, a, h2, rfl, rfl⟩⟩

theorem present_fst {α : Type} (l : List F) (x : F → Option α) : (present l x).map (·.1) = l.filter fun j => (x j).isSome := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    unfold present at ih ⊢
    cases h : x j <;> simp [List.filterMap_cons, List.filter_cons, h, ih]

theorem present_ext {α : Type} {l : List F} (hl : Rises l) {x : F → Option α} {L : List (F × α)} (hL : Rises (L.map (·.1)))
    (h : ∀ y, y ∈ L ↔ y.1 ∈ l ∧ x y.1 = some y.2) : present l x = L := by
  have h1 : Rises ((present l x).map (·.1)) := by rw [present_fst]; exact hl.filter _
  rw [Rises, List.pairwise_map] at h1 hL
  refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => by omega) h1 hL ((List.perm_ext_iff_of_nodup
    (h1.imp fun hab e => by subst e; omega) (hL.imp fun hab e => by subst e; omega)).2 fun y => by rw [mem_present, h])

theorem present_congr {α : Type} {l m : List F} (hl : Rises l) (hm : Rises m) {x y : F → Option α}
    (h : ∀ j a, j ∈ l ∧ x j = some a ↔ j ∈ m ∧ y j = some a) : present l x = present m y :=
  present_ext hl (by rw [present_fst]; exact hm.filter _) fun z => by rw [mem_present, h]

theorem rising_dom (hn : st.n.val ≤ 128) {α : Type} (x : F → Option α) :
    rising (dom (p := model st) () x) = (present (parties st) x).map (·.1) := by
  rw [present_fst]
  exact rising_eq ((parties_rises hn).filter _) fun j => by simp [mem_dom, mem_parties hn]

theorem present_dom (hn : st.n.val ≤ 128) {α : Type} (x : F → Option α) :
    present (rising (dom (p := model st) () x)) x = present (parties st) x :=
  present_congr (rising_rises _) (parties_rises hn) fun j a => by
    rw [mem_rising, mem_dom, mem_parties hn]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by simp [h.2]⟩, h.2⟩⟩

theorem present_total {α : Type} (l : List F) (x : F → Option α) (g : F → α) (h : ∀ j ∈ l, x j = some (g j)) :
    present l x = l.map fun j => (j, g j) := by
  unfold present
  rw [← List.filterMap_eq_map]
  exact List.filterMap_congr fun j hj => by simp [h j hj]

theorem present_map {α β : Type} (l : List F) (x : F → Option α) (g : F → α → β) :
    present l (fun j => (x j).map (g j)) = (present l x).map fun y => (y.1, g y.1 y.2) := by
  unfold present
  rw [List.map_filterMap]
  exact List.filterMap_congr fun j _ => by cases h : x j <;> simp [h]

theorem numbers_cast (M : Finset F) : (numbers M).map (Nat.cast : ℕ → F) = rising M := by
  simp [numbers, List.map_map, Function.comp_def]

theorem numbers_length (M : Finset F) : (numbers M).length = #M := by simp [numbers, rising_length]

theorem mem_numbers {M : Finset F} {k : ℕ} (hk : k < 3329) : k ∈ numbers M ↔ (k : F) ∈ M := by
  simp only [numbers, List.mem_map, mem_rising]
  exact ⟨fun ⟨j, hj, e⟩ => by rw [← e, cast_val]; exact hj, fun h => ⟨_, h, val_cast hk⟩⟩

theorem numbers_range (hn : st.n.val ≤ 128) {M : Finset F} (hM : M ⊆ (model st).committee ()) :
    ∀ k ∈ numbers M, 1 ≤ k ∧ k ≤ st.n.val := fun k hk => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
  exact (mem_committee hn).1 (hM (mem_rising.1 hj))

theorem numbers_rise (M : Finset F) : (numbers M).Pairwise (· < ·) := List.pairwise_map.2 (rising_rises M)

theorem numbers_others (hn : st.n.val ≤ 128) (M : Finset F) :
    numbers ((model st).committee () \ M) = (List.range' 1 st.n.val).filter fun j => j ∉ numbers M := by
  have h : rising ((model st).committee () \ M) =
      ((List.range' 1 st.n.val).filter fun j => j ∉ numbers M).map (Nat.cast : ℕ → F) :=
    rising_eq (rises_cast ((List.pairwise_lt_range' ..).filter _) fun x h => by
      have := List.mem_range'_1.1 (List.mem_of_mem_filter h); omega) fun j => by
      simp only [List.mem_map, List.mem_filter, List.mem_range'_1, decide_eq_true_eq, mem_sdiff, mem_committee hn]
      constructor
      · rintro ⟨i, ⟨hi, h⟩, rfl⟩
        rw [val_cast (by omega), ← mem_numbers (by omega)]; exact ⟨by omega, h⟩
      · rintro ⟨h1, h2⟩
        exact ⟨j.val, ⟨by omega, by rwa [mem_numbers (ZMod.val_lt j), cast_val]⟩, cast_val j⟩
  rw [numbers, h, List.map_map]
  conv_rhs => rw [← List.map_id (List.filter _ _)]
  exact List.map_congr_left fun x h => by
    have := List.mem_range'_1.1 (List.mem_of_mem_filter h); exact val_cast (by omega)

/-! ## The members that follow a dealer -/

theorem following_length (f : ℕ) (M : Finset F) (i : F) : (following f M i).length = f := by simp [following]

theorem following_spec {f : ℕ} {M : Finset F} {i : F} (hi : i ∈ M) (hf : f < #M) :
    (following f M i).Nodup ∧ ∀ j ∈ following f M i, j ∈ M ∧ j ≠ i := by
  have hl := rising_length M
  have ha : (rising M).idxOf i < (rising M).length := List.idxOf_lt_length_of_mem (mem_rising.2 hi)
  set a := (rising M).idxOf i with hd
  set n := (rising M).length
  have inj : ∀ k < n, ∀ l < n, (rising M).getD k 0 = (rising M).getD l 0 → k = l := fun k hk l hl' e => by
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hl'] at e
    exact (List.Nodup.getElem_inj_iff (rising_rises M).nodup).1 e
  have md : ∀ k < n, (a + k) % n = if a + k < n then a + k else a + k - n := fun k hk => by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨List.Nodup.map_on (fun k hk l hl' e => ?_) List.nodup_range, fun j hj => ?_⟩
  · have hk := List.mem_range.1 hk
    have hl' := List.mem_range.1 hl'
    have := inj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) e
    rw [Nat.add_assoc, Nat.add_assoc, md _ (by omega), md _ (by omega)] at this
    split_ifs at this <;> omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hj
    have hk := List.mem_range.1 hk
    have lt : (a + k + 1) % n < n := Nat.mod_lt _ (by omega)
    refine ⟨by rw [List.getD_eq_getElem _ _ lt]; exact mem_rising.1 (List.getElem_mem _), fun e => ?_⟩
    have e' : (rising M).getD a 0 = i := by rw [List.getD_eq_getElem _ _ ha]; exact List.getElem_idxOf ha
    have := inj _ lt _ ha (e.trans e'.symm)
    rw [Nat.add_assoc, md _ (by omega)] at this
    split_ifs at this <;> omega

end Refine.Seed.Session.Proof
