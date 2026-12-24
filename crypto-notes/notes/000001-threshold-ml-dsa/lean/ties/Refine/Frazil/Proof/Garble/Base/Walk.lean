import Refine.Frazil.Proof.Garble.Base.Vectors
import Refine.SeedEngine.Proof.Wire.Take
/-! # Sizes and the public maps -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.small (Modulus)
open seed_engine (Abort)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served
set_option linter.unusedSectionVars false
variable [X : Ext] {p : Profile} {w : garble.Walk}

theorem most64 (W : Words64) : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, W]
theorem to_usize {ty} (x : UScalar ty) (h : x.val < 2 ^ 32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by norm_num) ?_))
  rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
theorem _root_.Refine.Frazil.InTwo.ends (h : InTwo p) : 101 ≤ lastPrime p ∧ lastPrime p ≤ 151 ∧ 16 ≤ cells p ∧ cells p ≤ 32 := by
  have := h.last; omega
/-- The rows of the first t tables. -/
theorem before_succ (p : Profile) {t : ℕ} (ht : t < 5) :
    ((primes p).take (t + 1)).sum - (t + 1) = ((primes p).take t).sum - t + (primeAt p t - 1) ∧ ((primes p).take (t + 1)).sum ≤ 59 * (t + 1) := by
  unfold primeAt
  rcases primes_mem p with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e] <;> interval_cases t <;> simp
theorem before_all (p : Profile) : ((primes p).take 5).sum = (primes p).sum := by rw [List.take_of_length_le (primes_length p).le]

/-! ## Sizes -/
theorem table_bytes_spec (W : Words64) (h : InTwo p) : garble.table_bytes p ⦃ x => x.val = tableBytes p ⦄ := by
  have := usize_big
  have hb := h.bytes
  unfold garble.table_bytes garble.table_bytes_loop
  step as ⟨all, ha⟩
  have loop : loop (fun (x : Span × Usize) => garble.table_bytes_loop.body all x.1 x.2) (⟨0#usize, 5#usize⟩, 0#usize)
      ⦃ r => r.val = (primes p).sum - 5 ⦄ := by
    refine index_loop _ (fun k (r : Usize) => r.val = ((primes p).take k).sum - k) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro t it it' r ht e hr
      have ht : t.val < 5 := ht
      obtain ⟨b1, b2⟩ := before_succ p ht
      have f := primeAt_facts p ht
      simp only [garble.table_bytes_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨a, ea⟩
      have ea : a.val = primeAt p t.val := by rw [primeAt, ← ha, ea]; simp [nats, ht]
      step as ⟨b, eb⟩
      have eb : b.val = a.val := by rw [eb]; scalar_tac
      step as ⟨c, ec⟩
      have : r.val + c.val ≤ 295 := by omega
      step as ⟨d, ed⟩
      exact ⟨_, rfl, by omega⟩
    · intro it it' r e hr
      simp only [garble.table_bytes_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, before_all p ▸ hr⟩
  refine spec_bind loop fun rows hr => ?_
  unfold tableBytes firstBytes at *
  obtain ⟨l1, l2, l3, l4⟩ := h.ends
  have : small.PACKED.val * rows.val ≤ 7854 := by rw [packed_val, hr]; exact hb.1
  clear hb
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have hj : j.val = lastPrime p := by rw [hj, lastPrime]; scalar_tac
  step as ⟨k, hk⟩
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  rw [ec, hi, eb, ea, hj, hk, hr, packed_val]
theorem garbled_bytes_spec (W : Words64) (h : InTwo p) : garble.garbled_bytes p ⦃ x => x.val = garbledBytes p ⦄ := by
  have := usize_big
  have := h.bytes
  have := h.sizes
  unfold garble.garbled_bytes garbledBytes
  step with table_bytes_spec W h as ⟨i, hi⟩
  step*
theorem row_bytes_spec (W : Words64) (h : InTwo p) : garble.row_bytes p ⦃ x => x.val = rowBytes p ⦄ := by
  have := usize_big
  have := h.bytes
  have := h.sizes
  have := two_rows h
  unfold garble.row_bytes rowBytes at *
  have := lateWord_val p
  simp only [late_run, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step as ⟨l, hl⟩
  · rw [hj, hk, hi, this]; omega
  rw [hl, hj, hk, hi, this]
theorem terms_bytes_spec (h : InTwo p) : garble.term_bytes p ⦃ x => x.val = termsBytes p ⦄ := by
  have := usize_big
  have := h.sizes
  rw [h.bytes.2.2.2.2.2]
  unfold garble.term_bytes small.PACKED
  have := lateWord_val p
  simp only [late_run, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have hi : i.val = 165 := hi
  step as ⟨k, hk⟩
  step as ⟨l, hl⟩
  rw [hl, hk, hi, hj, lateWord_val]
theorem garble_bytes_spec (W : Words64) (h : InTwo p) (τ a j : Usize) (hτ : τ.val < 2 ^ 32) (ha : a.val < 2 ^ 32) (hj : j.val < 32) :
    garble.sent_bytes p τ a j ⦃ x => x.val = garbleBytes p τ.val a.val j.val ⦄ := by
  have := most64 W
  have := h.bytes
  unfold garble.sent_bytes garbleBytes
  step with garblers_all W τ a h.1 (by omega) (by omega) as ⟨g, hg⟩
  step as ⟨g1, h1⟩
  step as ⟨g2, h2⟩
  step with row_panel_all W τ a h.1 (by omega) (by omega) as ⟨r, hr⟩
  step as ⟨r1, h3⟩
  step as ⟨r2, h4⟩
  have e1 := bit_val h1 h2
  have e2 := bit_val h3 h4
  step as ⟨c, hc⟩
  have hc : c.val = g2.val := by rw [hc]; scalar_tac
  step with garbled_bytes_spec W h as ⟨x, hx⟩
  have b1 : c.val * x.val = if (garblers p τ.val a.val).testBit j.val then garbledBytes p else 0 := by
    rw [hc, e1, hx, hg]; cases (garblers p τ.val a.val).testBit j.val <;> simp
  have : c.val * x.val ≤ 13710 := by rw [b1]; split <;> omega
  step as ⟨y, hy⟩
  step as ⟨d, hd⟩
  have hd : d.val = r2.val := by rw [hd]; scalar_tac
  step with row_bytes_spec W h as ⟨z, hz⟩
  have b2 : d.val * z.val = if (rowPanel p τ.val a.val).testBit j.val then rowBytes p else 0 := by
    rw [hd, e2, hz, hr]; cases (rowPanel p τ.val a.val).testBit j.val <;> simp
  have : d.val * z.val ≤ 9216 := by rw [b2]; split <;> omega
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  rw [hv, hy, hu, b1, b2]

/-! ## The last table -/
theorem arc_of_spec (h : InTwo p) (d : Usize) (hd : d.val < lastPrime p) : garble.arc p d ⦃ x => x.val = arcOf p d.val ⦄ := by
  obtain ⟨l1, l2, l3, l4⟩ := h.ends
  have hv := h.sizes.2.2.2.2.2.2.2
  have lt := arcOf_lt h d.val
  unfold garble.arc
  step as ⟨i, hi⟩
  step as ⟨g, hg⟩
  have hg : g.val = cells p := by rw [hg, ← hi]; scalar_tac
  step as ⟨l, el⟩
  have el : l.val = lastPrime p := by rw [el, lastPrime]; scalar_tac
  step as ⟨a, ea⟩
  have ea : a.val = d.val := by rw [ea]; scalar_tac
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  step as ⟨c', ec'⟩
  have ec' : c'.val = 2 ^ 40 * (2 * d.val + 5) := by
    rw [ec', ec, eb, ea, Nat.shiftLeft_eq, U128.size, U128.numBits, Nat.mul_comm]; exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨e, ee⟩
  step as ⟨v, ev⟩
  have ev : v.val = p.level.val := by rw [ev]; scalar_tac
  have k1 : e.val * v.val ≤ 302 * 2 ^ 40 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨f, ef⟩
  step as ⟨s, es⟩
  have k2 : g.val * s.val ≤ 32 * 2 ^ 50 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨t, et⟩
  step as ⟨u, eu⟩
  have eu : u.val = 2 ^ 41 * lastPrime p := by
    rw [eu, el, Nat.shiftLeft_eq, U128.size, U128.numBits, Nat.mul_comm]; exact Nat.mod_eq_of_lt (by simp; omega)
  step with wide_ceil_spec t u (by omega) as ⟨y, ey⟩
  step as ⟨z, ez⟩
  have : z.val = arcOf p d.val := by rw [ez, ey, et, es, ef, ee, ec', eu, hg, el, ev, arcOf]
  rw [← this]; exact to_usize _ (by omega)

/-- The rows under d that are sent. -/
def sentUnder (p : Profile) (d : ℕ) : ℕ := ((List.range d).filter fun e => firstOf p (arcOf p e) ≠ e).length
theorem idx_filter (q : ℕ → Bool) {n d : ℕ} (hd : d < n) :
    ((List.range n).filter q).idxOf? d = if q d then some ((List.range d).filter q).length else none := by
  have e : List.range n = List.range d ++ d :: List.range' (d + 1) (n - d - 1) := by
    rw [List.range_eq_range', List.range_eq_range', show n = d + (n - d - 1 + 1) by omega, ← List.range'_append_1]
    simp [List.range'_succ]
  have no : ((List.range d).filter q).idxOf? d = none := by simp
  have no' : ((List.range' (d + 1) (n - d - 1)).filter q).idxOf? d = none := by simp [List.mem_range']; omega
  rw [e, List.filter_append, List.idxOf?, List.findIdx?_append, ← List.idxOf?, no, List.filter_cons]
  cases q d
  · simpa [List.idxOf?] using no'
  · simp [List.idxOf?, List.findIdx?_cons]
theorem arcs_spec (h : InTwo p) (last : Usize) (hl : last.val = lastPrime p) : garble.arcs p last ⦃ a r =>
    nats a.val = (List.range (lastPrime p)).map (arcOf p) ∧ r.val.map (·.map (·.val)) = (List.range (lastPrime p)).map (laterRows p).idxOf? ⦄ := by
  have := usize_big
  obtain ⟨l1', l2', l3', l4'⟩ := h.ends
  unfold garble.arcs garble.arcs_loop
  step as ⟨c, hc⟩
  step with alloc.vec.from_elem_spec core.clone.CloneBool false c rfl as ⟨v, ev, lv⟩
  refine index_loop _ (fun k (s : alloc.vec.Vec Usize × alloc.vec.Vec (Option Usize) × alloc.vec.Vec Bool × Usize) =>
    nats s.1.val = (List.range k).map (arcOf p) ∧ s.2.1.val.map (·.map (·.val)) = (List.range k).map (laterRows p).idxOf? ∧
    s.2.2.1.val.length = cells p ∧ (∀ i < cells p, (s.2.2.1.val[i]! = true ↔ ∃ e < k, arcOf p e = i)) ∧ s.2.2.2.val = sentUnder p k) _ _ _ _
    (by simp) ⟨rfl, rfl, by simpa [hc] using lv, fun i hi => by simp [ev, hc, hi], rfl⟩ ?_ ?_
  · rintro d it it' ⟨a, r, s, n⟩ hd e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    rw [hl] at hd
    have l1 : a.val.length = d.val := by simpa using congrArg List.length h1
    have l2 : r.val.length = d.val := by simpa using congrArg List.length h2
    have l3 : n.val ≤ d.val := by rw [h5]; exact (List.length_filter_le ..).trans (by simp)
    have lt := arcOf_lt h d.val
    simp only [garble.arcs_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step with arc_of_spec h d hd as ⟨x, hx⟩
    step as ⟨a', ha⟩
    step as ⟨b, hb⟩
    have hb' : b = true ↔ firstOf p (arcOf p d.val) ≠ d.val := by
      have := (mem_laterRows (p := p) (d := d.val)).symm
      rw [laterRows, List.mem_filter, List.mem_range, and_congr_right_iff] at this
      rw [← decide_eq_true_iff (p := _ ≠ _), ← this hd, ← h4 _ lt, hb, ← hx, getElem!_pos s.val _ (by omega)]
    have o : garble.numbered b n ⦃ o => o.map (·.val) = (laterRows p).idxOf? d.val ⦄ := by
      rw [laterRows, idx_filter _ hd]
      unfold garble.numbered
      cases b
      · have : ¬ firstOf p (arcOf p d.val) ≠ d.val := fun c => by simpa using hb'.2 c
        simp [this]
      · simp [hb'.1 rfl, h5, sentUnder]
    step with o as ⟨o, ho⟩
    step as ⟨r', hr⟩
    step as ⟨b1, hb1⟩
    step as ⟨i, hi⟩
    have hi : i.val = b.toNat := by rw [hi, hb1, hb]
    have : b.toNat ≤ 1 := Bool.toNat_le b
    step as ⟨n', hn⟩
    step as ⟨y, back, _, hback⟩
    refine ⟨_, rfl, by rw [ha, nats_append, h1, List.range_succ]; simp [nats, hx], by simp [hr, h2, List.range_succ, ho], by simp [hback, h3], fun j hj => ?_, ?_⟩
    · dsimp only
      rw [hback]
      by_cases c : j = x.val
      · subst c
        simpa [h3, hj] using ⟨d.val, le_rfl, hx.symm⟩
      · have := h4 j hj
        simp only [alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] at this ⊢
        rw [this]
        refine ⟨fun ⟨e, h, k⟩ => ⟨e, by omega, k⟩, fun ⟨e, h, k⟩ => ⟨e, ?_, k⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
        exacts [h, absurd (hx.trans k).symm c]
    · dsimp only
      rw [hn, hi, h5, sentUnder, sentUnder, List.range_succ, List.filter_append, List.length_append]
      cases b
      · have : ¬ firstOf p (arcOf p d.val) ≠ d.val := fun c => by simpa using hb'.2 c
        simp [this]
      · simp [hb'.1 rfl]
  · rintro it it' ⟨a, r, s, n⟩ e ⟨h1, h2, -⟩
    simp only [garble.arcs_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl ▸ h1, hl ▸ h2⟩

/-! ## The walk -/
theorem walk_new_spec (W : Words64) (h : InTwo p) : garble.Walk.new p ⦃ w => IsWalk w p ⦄ := by
  have := usize_big
  obtain ⟨l1, l2, l3, l4⟩ := h.ends
  obtain ⟨w1, w2, -⟩ := whole_facts p
  unfold garble.Walk.new garble.Walk.new_loop
  step as ⟨i, hi⟩
  rw [h.m₀] at hi
  step as ⟨whole, hw⟩
  step as ⟨j, hj⟩
  have hj : j.val = lastPrime p := by rw [hj, lastPrime]; scalar_tac
  step as ⟨last, hl⟩
  step as ⟨all, ha⟩
  step as ⟨k, hk⟩
  step with arcs_spec h k (by rw [hk, lastPrime]; scalar_tac) as ⟨a, r, e1, e2⟩
  rw [hi] at hw
  rw [hj] at hl
  have loop : loop (fun (x : Span × alloc.vec.Vec (Modulus × Usize × U64)) => garble.Walk.new_loop.body whole all x.1 x.2)
      (⟨0#usize, 5#usize⟩, alloc.vec.Vec.new _) ⦃ x => x.1 = whole ∧ x.2.val.length = 5 ∧ ∀ t (h : t < x.2.val.length),
        IsSmallModulus x.2.val[t].1 (primeAt p t) ∧ x.2.val[t].2.1.val = countFor (primeAt p t) ∧ x.2.val[t].2.2.val = iota p t ⦄ := by
    refine index_loop _ (fun k (v : alloc.vec.Vec (Modulus × Usize × U64)) => v.val.length = k ∧ ∀ t (h : t < v.val.length),
      IsSmallModulus v.val[t].1 (primeAt p t) ∧ v.val[t].2.1.val = countFor (primeAt p t) ∧ v.val[t].2.2.val = iota p t) _ _ _ _
      (by simp) ⟨rfl, fun t h => by simp at h⟩ ?_ ?_
    · rintro t it it' v ht e ⟨h1, h2⟩
      have ht : t.val < 5 := ht
      have f := primeAt_facts p ht
      simp only [garble.Walk.new_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨a, ea⟩
      have ea : a.val = primeAt p t.val := by rw [primeAt, ← ha, ea]; simp [nats, ht]
      step as ⟨b, eb⟩
      have eb : b.val = primeAt p t.val := by rw [eb, ← ea]; scalar_tac
      step as ⟨m, em⟩
      rw [eb] at em
      step with countM_spec em as ⟨c, ec⟩
      have m1 := em.2.2.1
      step as ⟨q, eq⟩
      rw [hw.2.2.1, m1] at eq
      step with inverseM_spec em q (eq ▸ f.2.2.2.2.2.1) as ⟨o, eo⟩
      step as ⟨v', ev⟩
      refine ⟨_, rfl, by simp [ev, h1], fun s hs => ?_⟩
      by_cases c : s < v.val.length
      · simpa [ev, List.getElem_append_left c] using h2 s c
      · obtain rfl : s = t.val := by simp [ev] at hs; omega
        simp only [ev, ← h1, List.getElem_concat_length]
        rw [h1]
        exact ⟨em, ec, by rw [iota, ← eq]; exact eo⟩
    · rintro it it' v e ⟨h1, h2⟩
      simp only [garble.Walk.new_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, h1, h2⟩
  refine spec_bind loop ?_
  rintro ⟨_, v⟩ ⟨rfl, h1, h2⟩
  simp only [uncurry_apply_pair]
  step with countM_spec hl as ⟨c, ec⟩
  step as ⟨g, eg⟩
  exact ⟨hw, ⟨h1, h2⟩, ⟨hl, ec⟩, e1, e2, eg⟩
/-- Entry t of the list of primes. -/
theorem prime_entry (hw : IsWalk w p) (t : Usize) (ht : t.val < 5) : w.primes.index_usize t ⦃ x =>
    IsSmallModulus x.1 (primeAt p t.val) ∧ x.2.1.val = countFor (primeAt p t.val) ∧ x.2.2.val = iota p t.val ⦄ := by
  have := hw.primes.1
  step as ⟨x, hx⟩
  exact hx ▸ hw.primes.2 _ _
theorem share_spec (h : InTwo p) (hw : IsWalk w p) (t : Usize) (x : U64) (ht : t.val < 5) (hx : x.val < primeAt p t.val) :
    garble.Walk.share w t x ⦃ y => y.val = shareOf p t.val x.val ⦄ := by
  have f := primeAt_facts p ht
  obtain ⟨l1, l2, l3, l4⟩ := h.ends
  have hl := hw.last.1.2.2.1
  unfold garble.Walk.share
  simp only [alloc.vec.Vec.index_slice_index]
  refine spec_bind (prime_entry hw t ht) ?_
  rintro ⟨m, c, o⟩ ⟨hm, -, ho⟩
  have m1 : m.m.val = primeAt p t.val := hm.2.2.1
  dsimp only at ho
  revert hl
  obtain ⟨l, n⟩ := w.last
  intro hl
  dsimp only at hl
  simp only [uncurry_apply_pair]
  step as ⟨a, ea⟩
  have k1 : x.val * o.val ≤ 59 * 59 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨b, eb⟩
  step as ⟨d, ed⟩
  have : d.val < m.m.val := ed ▸ Nat.mod_lt _ (by omega)
  have k2 : a.val * d.val ≤ 302 * 59 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨e, ee⟩
  step as ⟨g, eg⟩
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  step as ⟨k, ek⟩
  rw [ek, ej, ei, eg, ee, ed, eb, ea, hl, m1, ho, shareOf]
theorem end_spec (h : InTwo p) (hw : IsWalk w p) (v : U64) : garble.Walk.end w v ⦃ y => y.val = endOf p v.val ⦄ := by
  obtain ⟨l1, l2, l3, l4⟩ := h.ends
  have hl := hw.last.1.2.2.1
  have lt := endOf_lt h v.val
  have := usize_big
  unfold garble.Walk.end garble.Walk.end_loop
  have loop : loop (fun (x : Span × U64) => garble.Walk.end_loop.body w v x.1 x.2) (⟨0#usize, 5#usize⟩, 0#u64)
      ⦃ x => x.1 = w ∧ x.2.val = ∑ t ∈ Finset.range 5, shareOf p t (v.val % primeAt p t) ⦄ := by
    refine index_loop _ (fun k (s : U64) => s.val = ∑ t ∈ Finset.range k, shareOf p t (v.val % primeAt p t) ∧ s.val ≤ 151 * k) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · rintro t it it' s ht e ⟨h1, h2⟩
      have ht : t.val < 5 := ht
      have f := primeAt_facts p ht
      simp only [garble.Walk.end_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
      refine spec_bind (prime_entry hw t ht) ?_
      rintro ⟨m, c, o⟩ ⟨hm, -⟩
      have m1 : m.m.val = primeAt p t.val := hm.2.2.1
      simp only [uncurry_apply_pair]
      step as ⟨a, ea⟩
      rw [m1] at ea
      step with share_spec h hw t a ht (ea ▸ Nat.mod_lt _ (by omega)) as ⟨b, eb⟩
      have := shareOf_lt h t.val a.val
      have : s.val + b.val ≤ 755 := by omega
      step as ⟨s', es⟩
      exact ⟨_, rfl, by rw [es, h1, eb, ea, Finset.sum_range_succ], by omega⟩
    · rintro it it' s e ⟨h1, -⟩
      simp only [garble.Walk.end_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, h1⟩
  refine spec_bind loop ?_
  rintro ⟨w', s⟩ ⟨rfl, hs⟩
  obtain ⟨a, b, ⟨l, n⟩, c, d, e⟩ := w'
  dsimp only at hl hs
  simp only [uncurry_apply_pair]
  step as ⟨i, hi⟩
  have : i.val = endOf p v.val := by rw [hi, hs, hl, endOf]
  rw [← this]; exact to_usize _ (by omega)
theorem walk_row_spec (hw : IsWalk w p) (t x : Usize) (ht : t.val ≤ 5) (h1 : 1 ≤ x.val) (hx : x.val < 64) :
    garble.Walk.row w t x ⦃ y => y.val = 33 * (((primes p).take t.val).sum - t.val + (x.val - 1)) ⦄ := by
  have := usize_big
  unfold garble.Walk.row garble.Walk.row_loop
  have loop : loop (fun (x : Span × Usize) => garble.Walk.row_loop.body w x.1 x.2) (⟨0#usize, t⟩, 0#usize)
      ⦃ r => r.val = ((primes p).take t.val).sum - t.val ∧ r.val ≤ 59 * t.val ⦄ := by
    refine index_loop _ (fun k (r : Usize) => r.val = ((primes p).take k).sum - k ∧ r.val ≤ 59 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' r hi e ⟨hr, hr'⟩
      have hi : i.val < 5 := by omega
      obtain ⟨b1, b2⟩ := before_succ p hi
      have f := primeAt_facts p hi
      simp only [garble.Walk.row_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
      refine spec_bind (prime_entry hw i hi) ?_
      rintro ⟨m, c, o⟩ ⟨hm, -⟩
      have m1 : m.m.val = primeAt p i.val := hm.2.2.1
      simp only [uncurry_apply_pair]
      step as ⟨b, eb⟩
      have eb : b.val = m.m.val := by rw [eb]; exact to_usize _ (by omega)
      step as ⟨c, ec⟩
      have : r.val + c.val ≤ 295 := by omega
      step as ⟨d, ed⟩
      exact ⟨_, rfl, by omega, by omega⟩
    · intro it it' r e hr
      simp only [garble.Walk.row_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hr⟩
  refine spec_bind loop fun b ⟨hb, hb'⟩ => ?_
  have := packed_val
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  rw [hk, hj, hi, hb, packed_val]; omega

end Refine.Frazil.Proof
