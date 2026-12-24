import Refine.Yedoma.Proof.Coordinator.Lists
/-! # The sums of the MACs of approval, and the mark of replies -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open Refine.SeedEngine (Matches Words64 xorBytes)

/-- Byte t of row v, and the place of the MAC toward v in the answer of j. -/
def cell (l : List (alloc.vec.Vec U8)) (v t : ℕ) : ℕ := ((l[v]!).val[t]!).val
def toward (j v : ℕ) : ℕ := if j < v then v - 1 else v
theorem add_macs_spec (out : Slice (alloc.vec.Vec U8)) (j : Usize) (a : Slice U8) (hj : j.val < out.val.length)
    (rows : ∀ v < out.val.length, (out.val[v]!).val.length = 32) (ha : a.val.length ≤ 32 * (out.val.length - 1)) :
    coordinator.add_macs out j a ⦃ r => r.val.length = out.val.length ∧ ∀ v < out.val.length, (r.val[v]!).val.length = 32 ∧ ∀ t < 32,
      cell r.val v t = if v ≠ j.val ∧ 32 * toward j.val v + t < a.val.length then cell out.val v t ^^^ (a.val[32 * toward j.val v + t]!).val
        else cell out.val v t ⦄ := by
  unfold coordinator.add_macs coordinator.add_macs_loop
  refine index_loop _ (fun b r => r.val.length = out.val.length ∧ ∀ v < out.val.length, (r.val[v]!).val.length = 32 ∧ ∀ t < 32,
    cell r.val v t = if v ≠ j.val ∧ 32 * toward j.val v + t < b then cell out.val v t ^^^ (a.val[32 * toward j.val v + t]!).val
      else cell out.val v t) _ _ _ _ (by simp) ⟨rfl, fun v hv => ⟨rows v hv, by simp⟩⟩ ?_ ?_
  · rintro b it it' r hb e ⟨hl, hr⟩
    have hb : b.val < a.val.length := by simpa using hb
    have := out.property
    simp only [coordinator.add_macs_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    have h3 : i3.val = if j.val ≤ b.val / 32 then 1 else 0 := by
      rw [h3, ← h2]; by_cases q : j.val ≤ i2.val <;> simp [q]
    have row : i1.val + i3.val < out.val.length ∧ i1.val + i3.val ≠ j.val ∧ toward j.val (i1.val + i3.val) = b.val / 32 := by
      unfold toward; split at h3 <;> split <;> omega
    step as ⟨i4, h4⟩
    step as ⟨v, back, hv, hback⟩
    have hv' : r.val[i4.val]! = v := by rw [hv]; exact getElem!_pos ..
    have lv : v.val.length = 32 := hv' ▸ (hr _ (by omega)).1
    step as ⟨i5, h5⟩
    step as ⟨y, back1, hy, hback1⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, by simp [hback, hl], fun u hu => ?_⟩
    obtain ⟨l32, old⟩ := hr u hu
    by_cases q : u = i4.val
    · subst q
      have new : (back (back1 z)).val[i4.val]! = v.set i5 z := by
        rw [hback, hback1, Slice.set_val_eq, getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
      refine ⟨by simp [new, lv], fun t ht => ?_⟩
      have old := old t ht
      rw [h4, row.2.2] at old ⊢
      rw [← h4] at old ⊢
      simp only [cell, new, hv'] at old ⊢
      by_cases q : t = i5.val
      · subst q
        rw [if_neg (by omega)] at old
        rw [if_pos ⟨by omega, by omega⟩, alloc.vec.Vec.set_val_eq, getElem!_pos _ _ (by simp; omega), List.getElem_set_self, hz,
          UScalar.val_xor, ← old, show 32 * (b.val / 32) + i5.val = b.val by omega, getElem!_pos a.val _ hb, ← hx, hy,
          getElem!_pos v.val _ (by omega)]
      · rw [alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm q), ← List.getElem!_eq_getElem?_getD,
          old]
        exact if_congr (and_congr_right fun _ => by omega) rfl rfl
    · have same : (back (back1 z)).val[u]! = r.val[u]! := by
        rw [hback, Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm q), ← List.getElem!_eq_getElem?_getD]
      refine ⟨same ▸ l32, fun t ht => ?_⟩
      have old := old t ht
      simp only [cell, same] at old ⊢
      rw [old]
      refine if_congr (and_congr_right fun ne => ?_) rfl rfl
      have : toward j.val u ≠ b.val / 32 := by have := row.2.2; unfold toward at this ⊢; split at this <;> split <;> omega
      omega
  · rintro it it' r e h
    simp only [coordinator.add_macs_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, h⟩

theorem sized_spec (hw : Words64) (all : Slice Usize) (U : U32) (answers : Slice (alloc.vec.Vec U8)) (h : ∀ j ∈ all.val, j.val < 32)
    (hn : all.val.length ≤ 32) (hl : answers.val.length = all.val.length) : coordinator.sized all U answers ⦃ r => (r = true ↔
      ∀ j < all.val.length, (owned answers.val)[j]!.length = if U.val.testBit (nats all.val)[j]! then 32 * (all.val.length - 1) else 0) ⦄ := by
  have M := wide hw
  unfold coordinator.sized coordinator.sized_loop
  refine spec_mono (all_loop _ (fun j => (owned answers.val)[j]!.length =
    if U.val.testBit (nats all.val)[j]! then 32 * (all.val.length - 1) else 0) _ _ _ (by simp) ?_ ?_) fun r hr => by simpa using hr
  · intro j it it' b _ hj e
    have hj : j.val < all.val.length := by simpa using hj
    simp only [coordinator.sized_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨i, hi⟩
    have := h i (hi ▸ List.getElem_mem _)
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    have bit := low_bit h2 h3
    step as ⟨i4, h4⟩
    have h4 : i4.val = (U.val.testBit i.val).toNat := by rw [h4, ← bit]; simp
    have := Bool.toNat_le (U.val.testBit i.val)
    step as ⟨i5, h5⟩
    step as ⟨i7, h7⟩
    have : i5.val * i7.val ≤ 32 * 32 := Nat.mul_le_mul (by omega) (by simp at h7; omega)
    step as ⟨i8, h8⟩
    refine ⟨_, rfl, ?_⟩
    have e1 : (owned answers.val)[j.val]!.length = v.val.length := by simp [owned, hv, hl, hj]
    have e2 : (nats all.val)[j.val]! = i.val := by simp [nats, hi, hj]
    simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv, e1, e2, h8, h5, h4, h7]
    cases U.val.testBit i.val <;> simp
  · intro it it' b e
    simp [coordinator.sized_loop.body, e]

/-- The sum toward v of the MACs in the first j answers. -/
def sofar (answers : List Common.Bytes) (j v : ℕ) : Common.Bytes := ((List.range j).filter fun i => i ≠ v ∧ answers[i]! ≠ []).foldl
  (fun sum i => xorBytes sum ((answers[i]!.drop (32 * toward i v)).take 32)) (.replicate 32 0)

theorem sums_spec (hw : Words64) (r : sign.Request) (answers : Slice (alloc.vec.Vec U8)) :
    coordinator.Coordinator.sums r answers ⦃ x => Matches (owned ·.val = ·) x (macSums (.of r) (owned answers.val)) ⦄ := by
  unfold coordinator.Coordinator.sums coordinator.Coordinator.sums_loop macSums
  step with ((onSets hw).2.2 r.online).1 as ⟨all, ha⟩
  have on : listed (Request.of r).online = nats all.val := ha.symm
  have n32 : all.val.length ≤ 32 := by
    have := congrArg List.length ha; rw [nats_length] at this; rw [this]; exact (List.length_filter_le ..).trans (by simp)
  have small : ∀ j ∈ all.val, j.val < 32 := fun j hj => by
    have : j.val ∈ listed r.online := ha ▸ List.mem_map_of_mem hj
    simp [listed] at this; exact this.1
  step as ⟨z, hz⟩
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) z all.len (vec_clone z) as ⟨out, ho⟩
  simp only [on, nats_length]
  have al : (owned answers.val).length = answers.val.length := by simp [owned]
  split
  · next q => exact spec_of_eq rfl (by rw [if_neg fun h => by have := h.1; scalar_tac]; rfl)
  next q =>
  have hl : answers.val.length = all.val.length := by scalar_tac
  step with sized_spec hw all.deref r.approvers answers (by simpa using small) (by simpa using n32) (by simpa using hl) as ⟨b, hb⟩
  simp only [deref_val] at hb
  split
  swap
  · next q => exact spec_of_eq rfl (by rw [if_neg fun h => q (hb.2 h.2)]; rfl)
  next q =>
  have sizes := hb.1 q
  rw [if_pos ⟨al.trans hl, sizes⟩]
  have : loop (fun (x : Span × alloc.vec.Vec (alloc.vec.Vec U8)) => coordinator.Coordinator.sums_loop.body answers x.1 x.2)
      (⟨0#usize, all.len⟩, out) ⦃ w => owned w.val = (List.range all.val.length).map (sofar (owned answers.val) all.val.length) ⦄ := by
    refine index_loop _ (fun j w => w.val.length = all.val.length ∧ ∀ v < all.val.length, (w.val[v]!).val.length = 32 ∧
      bytes (w.val[v]!).val = sofar (owned answers.val) j v) _ _ _ _ (by simp)
      ⟨by simp [ho], fun v hv => by simp [ho, hz, hv, sofar, bytes, byte]⟩ ?_ ?_
    · rintro j it it' w hj e ⟨hw, rows⟩
      have hj : j.val < all.val.length := by simpa using hj
      simp only [coordinator.Coordinator.sums_loop.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift, uncurry_apply_pair]
      step as ⟨a, hv⟩
      have ea : (owned answers.val)[j.val]! = bytes a.val := by simp [owned, hv, hl, hj]
      have la := sizes j.val hj
      rw [ea, bytes_length] at la
      step with add_macs_spec w.slice j a.deref (hw ▸ hj) (fun v hv => (rows v (hw ▸ hv)).1)
        (by change a.deref.val.length ≤ 32 * (w.val.length - 1); rw [deref_val, hw]; split at la <;> omega) as ⟨s, l1, hs⟩
      refine ⟨_, rfl, l1.trans hw, fun v hv => ?_⟩
      obtain ⟨l2, cells⟩ := hs v (hw ▸ hv)
      obtain ⟨l3, old⟩ := rows v hv
      refine ⟨l2, ?_⟩
      change bytes (s.val[v]!).val = _
      simp only [deref_val] at cells
      have tw : j.val ≠ v → toward j.val v < all.val.length - 1 := by unfold toward; split <;> omega
      rw [sofar, List.range_succ, List.filter_append, List.foldl_append, ← sofar, ← old]
      by_cases c : j.val ≠ v ∧ (owned answers.val)[j.val]! ≠ []
      · have full : a.val.length = 32 * (all.val.length - 1) := by
          split at la
          · exact la
          · exact (c.2 (by rw [ea, List.length_eq_zero_iff.1 la]; rfl)).elim
        have := tw c.1
        rw [List.filter_cons_of_pos (by simpa using c), List.filter_nil, List.foldl_cons, List.foldl_nil, ea]
        refine List.ext_getElem (by
          simp only [xorBytes, bytes_length, List.length_zipWith, List.length_take, List.length_drop, l2, l3]; omega) fun t h1 h2 => Fin.ext ?_
        have ht : t < 32 := by rwa [bytes_length, l2] at h1
        have := cells t ht
        rw [if_pos ⟨c.1.symm, by omega⟩, cell, cell, getElem!_pos (s.val[v]!).val _ (by omega), getElem!_pos a.val _ (by omega)] at this
        change _ = (w.val[v]!.val[t]!).val ^^^ _ at this
        rw [getElem!_pos (w.val[v]!).val _ (by omega)] at this
        have lt : (s.val[v]!).val[t].val < 256 := by scalar_tac
        simp only [xorBytes, bytes, List.getElem_map, List.getElem_zipWith, List.getElem_take, List.getElem_drop, byte_val, Fin.val_ofNat]
        rw [← this, Nat.mod_eq_of_lt lt]
      · rw [List.filter_cons_of_neg (by simpa using c), List.filter_nil, List.foldl_nil, bytes_inj]
        refine List.ext_getElem (by omega) fun t h1 h2 => UScalar.eq_of_val_eq ?_
        have := cells t (by omega)
        rw [if_neg fun h => c ⟨h.1.symm, by rw [ea]; intro e; have := congrArg List.length e; simp at this; simp [this] at h⟩,
          cell, cell, getElem!_pos (s.val[v]!).val _ h1] at this
        change _ = (w.val[v]!.val[t]!).val at this
        rwa [getElem!_pos (w.val[v]!).val _ h2] at this
    · rintro it it' w e ⟨hw, rows⟩
      simp only [coordinator.Coordinator.sums_loop.body, e, bind_tc_ok]
      refine spec_of_eq rfl ⟨_, rfl, List.ext_getElem (by simp [owned, hw]) fun v h1 h2 => ?_⟩
      have hv : v < all.val.length := by simpa using h2
      have := (rows v hv).2
      rw [getElem!_pos w.val _ (by omega)] at this
      simpa [owned] using this
  step with this as ⟨w, hw⟩
  exact hw
theorem marked_spec (hw : Words64) (l : Slice (alloc.vec.Vec U8)) (h : ∀ b ∈ l.val, b.val.length < 2 ^ 60) :
    coordinator.marked l ⦃ r => owned r.val = (owned l.val).map (1 :: ·) ⦄ := by
  have M := wide hw
  unfold coordinator.marked coordinator.marked_loop
  refine index_loop _ (fun j v => owned v.val = ((owned l.val).take j).map (1 :: ·)) _ _ _ _ (by simp) (by simp [owned]) ?_ ?_
  · intro j it it' v hj e hv
    have hj : j.val < l.val.length := by simpa using hj
    have := l.property
    have := congrArg List.length hv
    simp only [owned, List.length_map, List.length_take] at this
    simp only [coordinator.marked_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have := h a (ha ▸ List.getElem_mem _)
    step as ⟨n, hn⟩
    have : (alloc.vec.Vec.with_capacity U8 n).val.length < Usize.max := by simp; omega
    step as ⟨o, ho⟩
    step as ⟨b, hb⟩
    obtain rfl : b = a := hb.trans ha.symm
    step with extend_spec o b.deref (by simp [ho]; omega) as ⟨x, hx⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [show (owned l.val).take (j.val + 1) = _ from take_map_succ _ hj, List.map_append, ← owned, ← hv, hw, ← ha]
    simp [owned, hx, ho, bytes, party.REPLY, byte]
  · intro it it' v e hv
    simp only [coordinator.marked_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, by rw [hv, List.take_of_length_le (by simp [owned])]⟩

end Refine.Yedoma.Proof.Coordinator
