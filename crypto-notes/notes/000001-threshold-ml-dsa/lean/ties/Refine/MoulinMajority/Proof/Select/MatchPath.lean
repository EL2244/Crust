import Refine.MoulinMajority.Proof.Select.MatchMath
/-! # The search for a path -/
namespace Refine.Moulin.Plan
open Rust moulin_core moulin_majority
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Function

def at8 (a : Std.Array U8 129#usize) (s : ℕ) : ℕ := (a.val[s]!).val
theorem len129 {T : Type} (a : Std.Array T 129#usize) : a.val.length = 129 := by simp
theorem cast8 (x : U8) : lift (UScalar.cast .Usize x) ⦃ y => y.val = x.val ⦄ := UScalar.cast_inBounds_spec _ _ (by scalar_tac)
theorem get8 (a : Std.Array U8 129#usize) (i : Usize) (h : i.val ≤ 128) : a.index_usize i ⦃ x => x.val = at8 a i.val ⦄ := by
  have := len129 a
  step as ⟨x, hx⟩
  rw [hx, at8, getElem!_pos]
theorem get128 (a : Std.Array U128 129#usize) (i : Usize) (h : i.val ≤ 128) : a.index_usize i ⦃ x => bits x = nb a i.val ⦄ := by
  have := len129 a
  step as ⟨x, hx⟩
  rw [hx, nb, getElem!_pos]
theorem set_get {T : Type} [Inhabited T] (a : Std.Array T 129#usize) (i : Usize) (h : i.val ≤ 128) (v : T) (s : ℕ) :
    (a.set i v).val[s]! = if s = i.val then v else a.val[s]! := by
  have := len129 a
  rw [Std.Array.set_val_eq]
  split_ifs with e
  · subst e; rw [getElem!_pos _ _ (by simp; omega)]; simp
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
theorem at8_set (a : Std.Array U8 129#usize) (i : Usize) (h : i.val ≤ 128) (v : U8) :
    at8 (a.set i v) = update (at8 a) i.val v.val := by
  funext s; rw [at8, set_get a i h, update_apply]; split_ifs <;> rfl
theorem nb_set (a : Std.Array U128 129#usize) (i : Usize) (h : i.val ≤ 128) (v : U128) :
    nb (a.set i v) = update (nb a) i.val (bits v) := by
  funext s; rw [nb, set_get a i h, update_apply]; split_ifs <;> rfl
theorem at8_zero (s : ℕ) : at8 (Std.Array.repeat 129#usize 0#u8) s = 0 := by
  simp only [at8, Std.Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
theorem nb_zero (s : ℕ) : nb (Std.Array.repeat 129#usize 0#u128) s = ∅ := by
  simp only [nb, Std.Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> exact bits_zero
theorem nb_range {a : Std.Array U128 129#usize} {s x : ℕ} (h : x ∈ nb a s) : 1 ≤ x ∧ x ≤ 128 := mem_Icc.1 (bits_subset _ h)

variable {D Z : Finset ℕ} {r : ℕ → ℕ} {s : ℕ}
theorem augment_spec (out : Std.Array U128 129#usize) (fr mo mi : Std.Array U8 129#usize) (p : U8)
    (hD : insert s D ⊆ Icc 1 128) (hs : s ∉ D) (hp : p.val ∈ Z) (hm : Mates (nb out) D (at8 mo) (at8 mi) p.val)
    (ht : Tree (nb out) D Z (at8 mi) (at8 fr) r s (r p.val + 1)) :
    select.augment fr p mo mi ⦃ mo' mi' => Mates (nb out) (insert s D) (at8 mo') (at8 mi') 0 ⦄ := by
  unfold select.augment select.augment_loop
  refine loop.spec_decr_nat (fun x => if x.2.2.val = 0 then 0 else r x.2.2.val + 1)
    (fun x => (x.2.2.val = 0 ∧ Mates (nb out) (insert s D) (at8 x.1) (at8 x.2.1) 0) ∨ (x.2.2.val ∈ Z ∧
      Mates (nb out) D (at8 x.1) (at8 x.2.1) x.2.2.val ∧ Tree (nb out) D Z (at8 x.2.1) (at8 fr) r s (r x.2.2.val + 1)))
    _ _ _ ?_ (.inr ⟨hp, hm, ht⟩)
  rintro ⟨mo, mi, p⟩ h
  dsimp only at h ⊢
  unfold select.augment_loop.body
  rcases h with ⟨h0, h⟩ | ⟨hp, hm, ht⟩
  · rw [if_neg (by simp; scalar_tac)]; simpa using h
  · obtain ⟨a, b⟩ := ht _ hp (by omega)
    have hp' := nb_range a
    have hc : 1 ≤ at8 fr p.val ∧ at8 fr p.val ≤ 128 := mem_Icc.1 (hD (by rcases b with b | b <;> simp [b]))
    rw [if_pos (by simp; scalar_tac)]
    step with cast8 as ⟨i, hi⟩
    step with get8 as ⟨c, e⟩
    step with cast8 as ⟨i1, hi1⟩
    step with get8 as ⟨q, e'⟩
    step with cast8 as ⟨i2, hi2⟩
    step as ⟨m1, hm1⟩
    step with cast8 as ⟨i3, hi3⟩
    step as ⟨m2, hm2⟩
    rw [hi] at e; rw [hi1, e] at e'
    rw [hm1, hm2, at8_set _ _ (by omega), at8_set _ _ (by omega), hi2, hi3, e, e', if_neg (by omega : ¬ p.val = 0)]
    rcases b with b | ⟨b, b', b''⟩
    · rw [b] at a ⊢
      rw [hm.rest s hs]
      exact ⟨.inl ⟨rfl, hm.last hs a (by omega) fun c x => by have := nb_range x; omega⟩, by simp⟩
    · refine ⟨.inr ⟨b', hm.turn b a, ht.turn (by omega)⟩, ?_⟩
      split_ifs <;> omega
structure Seen (out : Std.Array U128 129#usize) (D : Finset ℕ) (mo mi : ℕ → ℕ) (s : ℕ) (fr : Std.Array U8 129#usize)
    (seen : U128) (queue : List U8) (head : ℕ) : Prop where
  mem : ∀ x, x ∈ nums queue ↔ x = s ∨ ∃ z ∈ bits seen, mo z = x
  taken : ∀ z ∈ bits seen, mo z ≠ 0
  len : queue.length = #(bits seen) + 1
  le : head ≤ queue.length
  done : ∀ c ∈ queue.take head, nb out c.val ⊆ bits seen
  tree : ∃ r, Tree (nb out) D (bits seen) mi (at8 fr) r s #(bits seen) ∧ ∀ z ∈ bits seen, r z < #(bits seen)
theorem path_spec (out : Std.Array U128 129#usize) (mo : Std.Array U8 129#usize) (mi : ℕ → ℕ) (s : U8)
    (hD : insert s.val D ⊆ Icc 1 128) (hs : s.val ∉ D) (hm : Mates (nb out) D (at8 mo) mi 0)
    (hall : ∀ S ⊆ insert s.val D, #S ≤ #(S.biUnion (nb out))) :
    select.path out mo s ⦃ fr p => at8 mo p.val = 0 ∧ ∃ Z r, p.val ∈ Z ∧ Tree (nb out) D Z mi (at8 fr) r s.val (r p.val + 1) ⦄ := by
  unfold select.path select.path_loop
  step as ⟨q0, hq0⟩
  refine loop.spec_decr_nat (fun x => 257 - #(bits x.2.1) - x.2.2.2.val)
    (fun x => Seen out D (at8 mo) mi s.val x.1 x.2.1 x.2.2.1.val x.2.2.2.val) _ _ _ ?_
    ⟨by simp [hq0], by simp, by simp [hq0], by simp, by simp, fun _ => 0, by simp [Tree], by simp⟩
  rintro ⟨fr, seen, queue, head⟩ h
  dsimp only at h ⊢
  have h128 := card_bits seen
  have hl := h.len
  have z0 : ∀ {b : U128} {z}, z ∈ bits b → 1 ≤ z ∧ z ≤ 128 := fun hz => mem_Icc.1 (bits_subset _ hz)
  unfold select.path_loop.body
  dsimp only
  split_ifs with hh
  · have hh' : head.val < queue.val.length := by scalar_tac
    step as ⟨c, hc⟩
    have hcq : c.val = s.val ∨ c.val ∈ D ∧ mi c.val ∈ bits seen := by
      refine ((h.mem c.val).1 (List.mem_map_of_mem (hc ▸ List.getElem_mem _))).imp_right fun ⟨z, hz, e⟩ => ?_
      have := hm.outer z (by have := z0 hz; omega) (by have := z0 hz; omega) (h.taken z hz)
      rw [e] at this; exact ⟨this.1, this.2.symm ▸ hz⟩
    have hc' : 1 ≤ c.val ∧ c.val ≤ 128 := mem_Icc.1 (hD (by rcases hcq with b | b <;> simp [b]))
    step with cast8 as ⟨i1, hi1⟩
    step with get128 as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨p, hp⟩
    have e4 : bits i4 = nb out c.val \ bits seen := by
      rw [← hi1, ← hi2, ← bits_and_not]; congr 1; apply UScalar.eq_of_val_eq; rw [hi4, hi3]
    rw [e4] at hp
    split_ifs with p0
    · step as ⟨head1, hh1⟩
      have : nb out c.val \ bits seen = ∅ := by
        rcases hp with hp | hp
        · exact hp.1
        · have := nb_range (mem_sdiff.1 hp.1).1; scalar_tac
      refine ⟨⟨h.mem, h.taken, h.len, by omega, fun d hd => ?_, h.tree⟩, by omega⟩
      rw [hh1, List.take_add_one, List.getElem?_eq_getElem hh', ← hc] at hd
      rcases List.mem_append.1 hd with hd | hd
      · exact h.done d hd
      · obtain rfl : d = c := by simpa using hd
        exact sdiff_eq_empty_iff_subset.1 this
    · have hp : p.val ∈ nb out c.val \ bits seen := by
        rcases hp with hp | hp
        · scalar_tac
        · exact hp.1
      obtain ⟨pN, pZ⟩ := mem_sdiff.1 hp
      have hp' := nb_range pN
      step as ⟨i5, hi5⟩
      step as ⟨seen1, hs1⟩
      step with cast8 as ⟨i6, hi6⟩
      step as ⟨_, back, _, hback⟩
      step with cast8 as ⟨i7, hi7⟩
      step with get8 as ⟨i8, hi8⟩
      have e1 : bits seen1 = insert p.val (bits seen) := by
        rw [insert_eq, union_comm, ← hi5, ← bits_or]; congr 1; exact UScalar.eq_of_val_eq hs1
      obtain ⟨r, ht, hr⟩ := h.tree
      obtain ⟨ht', hr'⟩ := ht.grow hr pZ pN hcq
      have ef : at8 (back c) = update (at8 fr) p.val c.val := by rw [hback, at8_set _ _ (by omega), hi6]
      rw [hi7] at hi8
      split_ifs with m0
      · simp only [spec_ok, ef]
        refine ⟨by scalar_tac, _, _, mem_insert_self _ _, fun q hq _ => ht' q hq (hr' q hq)⟩
      · step with cast8 as ⟨i9, hi9⟩
        step with get8 as ⟨i10, hi10⟩
        step as ⟨queue1, hq1⟩
        rw [hi9] at hi10
        have hcard := card_insert_of_notMem pZ
        have := card_bits seen1
        rw [e1] at this
        refine ⟨⟨fun x => ?_, ?_, by rw [hq1, e1]; simp; omega, by rw [hq1]; simp; omega, fun d hd => ?_, ?_⟩, by rw [e1]; omega⟩
        · have := h.mem x
          rw [hq1, e1]; simp only [nums, List.map_append, List.mem_append] at this ⊢
          rw [this, exists_mem_insert, List.map_singleton, List.mem_singleton, hi10, or_assoc, or_comm (b := x = _), eq_comm (a := x) (b := at8 mo p.val)]
        · rw [e1]; intro z hz
          rcases mem_insert.1 hz with rfl | hz
          · scalar_tac
          · exact h.taken z hz
        · rw [hq1, List.take_append_of_le_length h.le] at hd
          rw [e1]; exact (h.done d hd).trans (subset_insert _ _)
        · rw [e1, ef]; exact ⟨_, ht', hr'⟩
  · exfalso
    refine hm.stuck hs hall (fun x => by have := z0 x; omega) h.taken fun x hx => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ((h.mem x).2 hx)
    exact h.done c (by rwa [List.take_of_length_le (by scalar_tac)])
end Refine.Moulin.Plan
