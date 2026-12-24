import Gyre.Party.Proof.AlgebraPoly
import Gyre.Links.Statement.Real
/-! # The seeded parties of a dealer, and its polynomials -/
noncomputable section
namespace Gyre.Party
open Common Classical Finset
open Gyre.Engine (Setup point Members Poly)
variable {p : Setup}

theorem mod_wrap {x m : ℕ} (h : x < 2 * m) : x % m = if x < m then x else x - m := by
  split_ifs with c
  · exact Nat.mod_eq_of_lt c
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
/-- Rotating past a kept element commutes with a filter. -/
theorem filter_rotate {α : Type} [DecidableEq α] (keep : α → Bool) {X Y : List α} {i : α} (hi : keep i) (new : i ∉ X) :
    ((X ++ i :: Y).rotate (X.length + 1)).filter keep =
      ((X ++ i :: Y).filter keep).rotate (((X ++ i :: Y).filter keep).idxOf i + 1) := by
  have a := List.rotate_append_length_eq (X ++ [i]) Y
  have b := List.rotate_append_length_eq (X.filter keep ++ [i]) (Y.filter keep)
  have c : i ∉ X.filter keep := fun h => new (List.mem_of_mem_filter h)
  simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at a b
  simp [a, b, hi, List.idxOf_append_of_notMem c]
/-- The f + 1 places after place a of a cycle, by their distance from a. -/
theorem mem_take_rotate {α : Type} [DecidableEq α] {L : List α} (nd : L.Nodup) {a f : ℕ} (ha : a < L.length) (hf : f + 2 ≤ L.length)
    (l : α) : l ∈ (L.rotate (a + 1)).take (f + 1) ↔
      l ∈ L ∧ 1 ≤ (L.idxOf l + L.length - a) % L.length ∧ (L.idxOf l + L.length - a) % L.length ≤ f + 1 := by
  simp only [List.mem_take_iff_getElem, List.getElem_rotate, List.length_rotate]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨List.getElem_mem _, ?_⟩
    rw [nd.idxOf_getElem, mod_wrap (x := k + (a + 1)) (by omega)]
    split_ifs <;> rw [mod_wrap (by omega)] <;> split_ifs <;> omega
  · rintro ⟨mem, h1, h2⟩
    have hb := List.idxOf_lt_length_iff.2 mem
    refine ⟨(L.idxOf l + L.length - a) % L.length - 1, by omega, ?_⟩
    have : ((L.idxOf l + L.length - a) % L.length - 1 + (a + 1)) % L.length = L.idxOf l := by
      rw [mod_wrap (x := L.idxOf l + L.length - a) (by omega)] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> rw [mod_wrap (by omega)] <;> split_ifs <;> omega
    simp only [this, List.getElem_idxOf]

/-- The members that a batch lists. -/
def listed (M : Members p) : Finset (Engine.Party p) := {l | (M l).isSome}
theorem rising_listed (M : Members p) : rising (listed M) = ((List.finRange p.N).filter fun l => (M l).isSome).map num :=
  eq_of_rises (rising_rises _) (List.pairwise_map.2 (((List.pairwise_lt_finRange _).filter _).imp num_lt_num.2)) fun x => by
    simp [mem_rising, listed]
theorem idxOf_num (L : List (Engine.Party p)) (l) : (L.map num).idxOf (num l) = L.idxOf l := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.idxOf_cons, ih, num_injective.eq_iff, Bool.cond_eq_ite]

variable {B : Batch} {M : Members p} {i : Engine.Party p}
theorem seeded_iff (hB : B.listed = rising (listed M)) (hf : B.f = p.f) (hi : (M i).isSome) (many : p.f + 2 ≤ #(listed M))
    (l : Engine.Party p) : num l ∈ B.seeded (num i) ↔ l ∈ Links.seeded M i := by
  set L := (List.finRange p.N).filter fun l => (M l).isSome with hL
  have len : L.length = #(listed M) := by rw [← length_rising, rising_listed, List.length_map]
  have split : List.finRange p.N = (List.finRange p.N).take i ++ i :: (List.finRange p.N).drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i (List.finRange p.N), List.drop_eq_getElem_cons (by simp)]
    simp
  have rot : ((List.finRange p.N).rotate (i.val + 1)).filter (fun l => (M l).isSome) = L.rotate (L.idxOf i + 1) := by
    have := filter_rotate (fun l => (M l).isSome) (X := (List.finRange p.N).take i) (Y := (List.finRange p.N).drop (i + 1)) hi
      (by simp [List.mem_take_iff_getElem, Fin.ext_iff])
    rwa [← split, List.length_take, List.length_finRange, min_eq_left i.isLt.le] at this
  rw [Links.seeded, rot, mem_take_rotate ((List.nodup_finRange _).filter _) (List.idxOf_lt_length_iff.2 (by simpa [hL] using hi))
    (len ▸ many), Batch.seeded, hB, rising_listed, hf]
  simp only [← hL, List.mem_filter, List.mem_map, num_injective.eq_iff, exists_eq_right, idxOf_num, List.length_map,
    decide_eq_true_eq]
theorem seeded_sublist (B : Batch) (i : ℕ) : (B.seeded i).Sublist B.listed := List.filter_sublist
theorem self_not_seeded {i : ℕ} : i ∉ B.seeded i := by simp [Batch.seeded]
theorem links_seeded_nodup (M : Members p) (i) : (Links.seeded M i).Nodup :=
  (((List.nodup_rotate.2 (List.nodup_finRange _)).filter _).sublist (List.take_sublist ..))
theorem links_seeded_length (many : p.f + 1 ≤ #(listed M)) : (Links.seeded M i).length = p.f + 1 := by
  rw [Links.seeded, List.length_take, ((List.rotate_perm _ _).filter _).length_eq, ← List.length_map num, ← rising_listed,
    length_rising, min_eq_left many]
/-- The seeded parties on bytes are the rising list of those of the engine, f + 1 in number. -/
theorem seeded_eq (hB : B.listed = rising (listed M)) (hf : B.f = p.f) (hi : (M i).isSome) (many : p.f + 2 ≤ #(listed M)) :
    B.seeded (num i) = rising (Links.seeded M i).toFinset ∧ (B.seeded (num i)).length = p.f + 1 := by
  have e : B.seeded (num i) = rising (Links.seeded M i).toFinset :=
    eq_of_rises ((hB ▸ rising_rises _ : B.listed.Pairwise (· < ·)).sublist (seeded_sublist ..)) (rising_rises _) fun x => by
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨l, -, rfl⟩ := mem_rising.1 (hB ▸ (seeded_sublist ..).subset hx)
        simpa using (seeded_iff hB hf hi many l).1 hx
      · obtain ⟨l, hl, rfl⟩ := mem_rising.1 hx
        exact (seeded_iff hB hf hi many l).2 (by simpa using hl)
  exact ⟨e, by rw [e, length_rising, List.toFinset_card_of_nodup (links_seeded_nodup M i), links_seeded_length (by omega)]⟩

theorem points_rising (hN : p.N ≤ 128) (G : Finset (Engine.Party p)) : Points (rising G) :=
  points_of_le (rising_nodup G) fun a ha => by
    obtain ⟨j, -, rfl⟩ := mem_rising.1 ha
    have := j.isLt; unfold num; omega
/-- The polynomial that a dealer of the engine draws through its streams is the written-out one. -/
theorem links_through (hN : p.N ≤ 128) (many : p.f + 1 ≤ #(listed M)) {v : List (List Fq)} {c : ℕ} {s : Engine.Party p → Fq}
    (hs : ∀ l ∈ Links.seeded M i, s l = (entry (rising (Links.seeded M i).toFinset) v (num l)).getD c 0) :
    Links.through M i s = poly p (rising (Links.seeded M i).toFinset) v c := by
  have full : (rising (Links.seeded M i).toFinset).length = p.f + 1 := by
    rw [length_rising, List.toFinset_card_of_nodup (links_seeded_nodup M i), links_seeded_length many]
  have fits := epsilon_spec (p := fun y : Poly p => ∀ l ∈ Links.seeded M i, y.at l = s l)
    ⟨_, fun l hl => (poly_at (points_rising hN _) full.le c (by simpa using hl)).trans (hs l hl).symm⟩
  refine poly_unique (points_rising hN _) full fun a ha => ?_
  obtain ⟨l, hl, rfl⟩ := mem_rising.1 ha
  rw [← hs l (by simpa using hl), ← fits l (by simpa using hl), cast_num]; rfl
end Gyre.Party
