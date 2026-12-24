import Rime.Turns.Statement.Covers
/-! # Rime in turns: the proofs on covers -/
namespace Rime.Turns.Covers
open Finset
variable {n N : ℕ}
theorem Cover.holds {f : ℕ} {B : Finset (Finset (Fin n))} (h : Cover f B) (hf : f ≤ n) {C : Finset (Fin n)} (c : #C ≤ f) : ∃ U ∈ B, C ⊆ U := by
  obtain ⟨F, a, -, b⟩ := exists_subsuperset_card_eq (subset_univ C) c (by simpa using hf)
  obtain ⟨U, m, s⟩ := h F (mem_powersetCard.2 ⟨subset_univ _, b⟩)
  exact ⟨U, m, a.trans s⟩
theorem reads : Reads := fun n f B m hf h => by
  have d {W U} (w : W ∈ workers f B m) (u : U ∈ B) : #(W \ U) ∣ common f B m :=
    dvd_lcm (f := fun x : Finset (Fin n) × Finset (Fin n) => #(x.1 \ x.2)) (b := (W, U)) (mem_product.2 ⟨w, u⟩)
  have ne {W U} (w : W ∈ workers f B m) (u : U ∈ B) : (W \ U).Nonempty := sdiff_nonempty.2 ((mem_filter.1 w).2.1 U u)
  refine ⟨fun C c => ?_, fun M _ s W w => ?_⟩
  · obtain ⟨U, u, sub⟩ := h.holds hf c
    exact ⟨U, u, sub, fun W w => ⟨ne w u, sdiff_disjoint.mono_right sub, d w u⟩⟩
  · simp only [share, sum_filter]
    rw [sum_comm, smul_sum]
    refine sum_congr rfl fun U u => ?_
    rw [← sum_filter, sum_const, filter_notMem_eq_sdiff, smul_smul, Nat.mul_div_cancel' (d w u)]
theorem teams_hold : Teams := fun n N f τ B hf h => by
  have up {F : Finset (Fin N)} (c : #(F.image τ) ≤ f) : ∃ U ∈ teams τ B, F ⊆ U := by
    obtain ⟨U, u, sub⟩ := h.holds hf c
    exact ⟨_, mem_image_of_mem _ u, fun j hj => mem_filter.2 ⟨mem_univ _, sub (mem_image_of_mem τ hj)⟩⟩
  refine ⟨fun F hF => up (card_image_le.trans (mem_powersetCard.1 hF).2.le), fun W c no => card_image_iff.1 ?_⟩
  by_contra q
  obtain ⟨U, u, sub⟩ := up (F := W) (by have := card_image_le (s := W) (f := τ); omega)
  exact no U u sub
instance (f : ℕ) (B : Finset (Finset (Fin n))) : Decidable (Cover f B) := by unfold Cover; infer_instance
instance (f : ℕ) (B : Finset (Finset (Fin n))) (w L : ℕ) (m : ℚ) (T : ℕ) : Decidable (Line f B w L m T) := by unfold Line; infer_instance
theorem length_points {W : Finset (Fin n)} (c : #W = 2) {i} (hi : i ∈ W) : length (points n) W i = 1 + (n - 2) / 4 := by
  obtain ⟨j, hj⟩ := card_eq_one.1 (show #(W.erase i) = 1 by rw [card_erase_of_mem hi, c])
  have ne : j ≠ i := (mem_erase.1 (hj ▸ mem_singleton_self j)).1
  have w : W = {i, j} := by rw [← insert_erase hi, hj]
  have n2 : 2 ≤ n := by have := card_le_univ W; simp at this; omega
  rw [length, points, filter_image, sum_image fun _ _ _ _ e => singleton_injective e]
  have e : (univ.filter fun x : Fin n => i ∉ ({x} : Finset (Fin n))) = insert j (univ \ W) := by
    ext x; simp only [w, mem_filter, mem_univ, true_and, mem_singleton, mem_insert, mem_sdiff, not_or]
    constructor
    · intro h; by_cases q : x = j; exacts [.inl q, .inr ⟨Ne.symm h, q⟩]
    · rintro (rfl | h); exacts [ne.symm, Ne.symm h.1]
  rw [e, sum_insert (by simp [w]), sum_congr rfl fun x hx => show (1 : ℚ) / (#(W \ {x}) : ℚ) ^ 2 = 1 / 4 by
    rw [sdiff_singleton_eq_erase, erase_eq_of_notMem (mem_sdiff.1 hx).2, c]; norm_num, sum_const, card_sdiff_of_subset (subset_univ _), c,
    sdiff_singleton_eq_erase, card_erase_of_mem (by simp [w]), c]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub n2]; norm_num; ring
theorem workers_points : workers 1 (points n) (1 + (n - 2) / 4) = powersetCard 2 univ := filter_true_of_mem fun W w => by
  have c := (mem_powersetCard.1 w).2
  refine ⟨fun U u s => ?_, fun i hi => (length_points c hi).le⟩
  obtain ⟨x, -, rfl⟩ := mem_image.1 u
  have := card_le_card s; simp at this; omega
theorem line_points (h : 3 ≤ n) : Line 1 (points n) (n.choose 2) 2 (1 + (n - 2) / 4) 2 := by
  let a : Fin n := ⟨0, by omega⟩; let b : Fin n := ⟨1, by omega⟩; let d : Fin n := ⟨2, by omega⟩
  have c : #({a, b} : Finset (Fin n)) = 2 := card_pair (by simp [a, b])
  have m : ({a, b} : Finset (Fin n)) ∈ powersetCard 2 (univ : Finset (Fin n)) := mem_powersetCard.2 ⟨subset_univ _, c⟩
  unfold Line common
  rw [workers_points]
  refine ⟨fun F hF => ?_, by simp, Nat.dvd_antisymm (lcm_dvd fun x hx => ?_) ?_, ⟨_, m, a, by simp, length_points c (by simp)⟩, fun S s => ⟨S, s, subset_rfl⟩⟩
  · obtain ⟨x, rfl⟩ := card_eq_one.1 (mem_powersetCard.1 hF).2
    exact ⟨_, mem_image_of_mem _ (mem_univ x), subset_rfl⟩
  · obtain ⟨w, u⟩ := mem_product.1 hx
    obtain ⟨y, -, e⟩ := mem_image.1 u
    rw [← e, sdiff_singleton_eq_erase, card_erase_eq_ite, (mem_powersetCard.1 w).2]; split_ifs <;> simp
  · have := dvd_lcm (f := fun x : Finset (Fin n) × Finset (Fin n) => #(x.1 \ x.2)) (b := ({a, b}, {d}))
      (mem_product.2 ⟨m, mem_image_of_mem (fun x => ({x} : Finset (Fin n))) (mem_univ d)⟩)
    rwa [sdiff_singleton_eq_erase, erase_eq_of_notMem (by simp [a, b, d]), c] at this
theorem common_eq {f L : ℕ} {B : Finset (Finset (Fin n))} {m : ℚ} (a : ∀ W ∈ workers f B m, ∀ U ∈ B, #(W \ U) ∣ L)
    (b : ∃ W ∈ workers f B m, ∃ U ∈ B, #(W \ U) = L) : common f B m = L := by
  obtain ⟨W, w, U, u, e⟩ := b
  exact Nat.dvd_antisymm (Finset.lcm_dvd fun x hx => a _ (mem_product.1 hx).1 _ (mem_product.1 hx).2)
    (e ▸ Finset.dvd_lcm (f := fun x : Finset (Fin n) × Finset (Fin n) => #(x.1 \ x.2)) (b := (W, U)) (mem_product.2 ⟨w, u⟩))
theorem line_four : Line 2 four 6 2 (5 / 4) 5 := by decide +kernel
theorem line_fano : Line 2 fano 28 6 (29 / 18) 5 := by decide +kernel
theorem short : Short := by unfold Short; decide +kernel
end Rime.Turns.Covers
