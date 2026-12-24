import Refine.Frazil.Proof.Garble.Kit
/-! # What the coordinator keeps of an attempt -/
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

theorem rising_under {U n : ℕ} (hU : U < 2 ^ n) (hn : n ≤ 32) : rising U = (List.range n).filter U.testBit := by
  have e : List.range 32 = List.range n ++ List.range' n (32 - n) := by
    rw [List.range_eq_range', List.range_eq_range', show List.range' n (32 - n) = List.range' (0 + n) (32 - n) by simp, List.range'_append_1]
    congr 1; omega
  rw [rising, e, List.filter_append, (List.filter_eq_nil_iff (l := List.range' n (32 - n))).2, List.append_nil]
  intro a ha
  have : n ≤ a := (List.mem_range'_1.1 ha).1
  simp [Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by norm_num) this))]
theorem asBytes_get (l : List (alloc.vec.Vec U8)) {j : ℕ} (h : j < l.length) : (asBytes l)[j]! = bytes l[j].val := by simp [asBytes, h]
theorem fold_len {α : Type} (l : List α) (f : α → Bytes) {n : ℕ} (h : ∀ a ∈ l, (f a).length = n) (x : Bytes) (hx : x.length = n) :
    (l.foldl (fun r a => xorBytes r (f a)) x).length = n := by
  induction l generalizing x with
  | nil => exact hx
  | cons a l ih => exact ih (fun b hb => h b (by simp [hb])) _ (by simp [hx, h a])

theorem keepParts_fits (h : InTwo p) {τ a parts L} (e : keepParts p τ a parts = .ok L) : FitTables p L := by
  obtain ⟨g1, g2, g3, g4⟩ := h.garblers τ a
  unfold keepParts at e
  dsimp only at e
  split at e <;> rename_i c
  · obtain rfl := Except.ok.inj e
    refine ⟨g1, g2, by simpa using g2, fun b hb => ?_, fold_len _ _ (fun j hj => ?_) _ (by simp)⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
      have := c.2 j (rising_lt g1 hj)
      rw [garbleBytes, if_pos (mem_rising.1 hj).2] at this
      rw [List.length_take]; omega
    · have := c.2 j (rising_lt g3 hj)
      rw [garbleBytes, if_pos (mem_rising.1 hj).2] at this
      rw [List.length_drop, this]; omega
  · cases e

theorem sized_spec (W : Words64) (h : InTwo p) (τ a : Usize) (parts : Slice (alloc.vec.Vec U8)) (hτ : τ.val < 2 ^ 32) (ha : a.val < 2 ^ 32)
    (hl : parts.val.length = p.n.val) : garble.sized p τ a parts ⦃ r =>
      (r = true ↔ ∀ j < p.n.val, ((asBytes parts.val)[j]!).length = garbleBytes p τ.val a.val j) ⦄ := by
  have := h.sizes
  unfold garble.sized garble.sized_loop
  refine spec_mono (all_loop _ (fun j => ((asBytes parts.val)[j]!).length = garbleBytes p τ.val a.val j) _ _ _ (by simp) ?_ ?_)
    fun r hr => by simpa [hl] using hr
  · intro j it it' x _ hj e
    have hj : j.val < parts.val.length := by simpa using hj
    simp only [garble.sized_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    step with garble_bytes_spec W h τ a j hτ ha (by omega) as ⟨i, hi⟩
    refine ⟨_, rfl, ?_⟩
    rw [asBytes_get _ hj, ← hv, ← hi, bytes_length]
    simp [UScalar.eq_equiv]
  · intro it it' x e
    simp [garble.sized_loop.body, e]

theorem take_part_spec (l : garble.Left) (part : Slice U8) (a : Usize) (ha : a.val ≤ part.val.length)
    (hr : part.val.length - a.val ≤ l.rows.val.length) (hg : l.garbled.val.length < 64) : garble.take l part a ⦃ y =>
      y.garblers = l.garblers ∧ asBytes y.garbled.val = asBytes l.garbled.val ++ (if 0 < a.val then [(bytes part.val).take a.val] else []) ∧
      bytes y.rows.val = xorBytes ((bytes l.rows.val).take (part.val.length - a.val)) ((bytes part.val).drop a.val) ++
        (bytes l.rows.val).drop (part.val.length - a.val) ⦄ := by
  have := usize_big
  unfold garble.take
  have first : (if a > 0#usize then do
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) part { «end» := a }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let v1 ← alloc.vec.Vec.push l.garbled v
      ok { l with garbled := v1 } else ok l) ⦃ y => y.garblers = l.garblers ∧ y.rows = l.rows ∧
        asBytes y.garbled.val = asBytes l.garbled.val ++ (if 0 < a.val then [(bytes part.val).take a.val] else []) ⦄ := by
    split <;> rename_i c
    · have c : 0 < a.val := c
      step as ⟨s, hs⟩
      step as ⟨v, hv⟩
      step as ⟨u, hu⟩
      simp [hu, hv, hs, c, asBytes, List.slice, bytes_take]
    · have c : ¬ 0 < a.val := c
      simp [c]
  refine spec_bind first fun y ⟨h1, h2, h3⟩ => ?_
  step as ⟨i, hi⟩
  have hi : i.val = part.val.length - a.val := by simpa using hi
  rw [h2]
  step as ⟨s, back, hs, ls, hb⟩
  step as ⟨t, ht, lt⟩
  step as ⟨z, hz, lz⟩
  refine ⟨h1, h3, ?_⟩
  have lz : z.val.length = i.val := by simpa [lz] using ls
  rw [hb, List.setSlice!]
  simp only [List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add, lz, Nat.min_eq_left (hi ▸ hr)]
  rw [List.take_of_length_le lz.le, bytes_append, hz, hs, ht, hi, bytes_drop, bytes_drop]
  simp [List.slice, bytes_take]

theorem keep_spec (W : Words64) (h : InTwo p) (τ a : Usize) (parts : Slice (alloc.vec.Vec U8)) (hτ : τ.val < 2 ^ 32) (ha : a.val < 2 ^ 32) :
    garble.keep p τ a parts ⦃ r => Matches (fun l L => tablesOf l = L ∧ FitTables p L) r (keepParts p τ.val a.val (asBytes parts.val)) ⦄ := by
  have := most64 W
  have hs := h.sizes
  have hb := h.bytes
  obtain ⟨g1, g2, g3, g4⟩ := h.garblers τ.val a.val
  unfold garble.keep
  dsimp only
  split <;> rename_i c
  · have : parts.val.length ≠ p.n.val := by simpa [UScalar.eq_equiv] using c
    rw [keepParts, if_neg (by simp [this])]
    simp [Matches]
  have hl : parts.val.length = p.n.val := by simpa [UScalar.eq_equiv] using c
  step with sized_spec W h τ a parts hτ ha hl as ⟨b, hb'⟩
  split <;> rename_i d
  swap
  · rw [keepParts, if_neg fun x => d (hb'.2 x.2)]
    simp [Matches]
  have fits := fun L => keepParts_fits h (τ := τ.val) (a := a.val) (parts := asBytes parts.val) (L := L)
  rw [keepParts, if_pos ⟨by simpa using hl, hb'.1 d⟩] at fits ⊢
  step with garblers_all W τ a h.1 (by omega) (by omega) as ⟨g, hg⟩
  step with row_bytes_spec W h as ⟨n, hn⟩
  step with zeros_spec core.clone.CloneU8 0#u8 n rfl as ⟨v, hv⟩
  unfold garble.keep_loop
  refine spec_bind (index_loop _ (fun k (o : garble.Left) => o.garblers = g ∧
    asBytes o.garbled.val = ((List.range k).filter (garblers p τ.val a.val).testBit).map ((asBytes parts.val)[·]!.take (garbledBytes p)) ∧
    (bytes o.rows.val).length = rowBytes p ∧
    bytes o.rows.val = ((List.range k).filter (rowPanel p τ.val a.val).testBit).foldl (init := List.replicate (rowBytes p) 0)
      fun r j => xorBytes r ((asBytes parts.val)[j]!.drop (if (garblers p τ.val a.val).testBit j then garbledBytes p else 0)))
    (fun o => tablesOf o = _) _ _ _ (by simp) ⟨rfl, rfl, by simp [hv, hn], by simp [hv, hn, bytes]; exact .inr rfl⟩ ?_ ?_) fun o ho =>
      (spec_ok _).2 ⟨ho, fits _ rfl⟩
  · rintro j it it' o hj e ⟨h1, h2, h3, h4⟩
    have len := hb'.1 d j hj
    have lo : o.garbled.val.length ≤ j.val := by
      have := congrArg List.length h2
      simp only [List.length_map] at this
      exact this ▸ (List.length_filter_le ..).trans (by simp)
    simp only [garble.keep_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, hx⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have e2 := bit_val e1 e2
    step as ⟨i3, e3⟩
    have e3 : i3.val = i2.val := by rw [e3]; scalar_tac
    step with garbled_bytes_spec W h as ⟨i4, e4⟩
    have k : i3.val * i4.val = if (garblers p τ.val a.val).testBit j.val then garbledBytes p else 0 := by
      rw [e3, e2, e4, hg]; cases (garblers p τ.val a.val).testBit j.val <;> simp
    have : i3.val * i4.val ≤ 13710 := by rw [k]; split <;> omega
    step as ⟨i5, e5⟩
    rw [k] at e5
    have ex : (asBytes parts.val)[j.val]! = bytes x.val := by rw [asBytes_get _ (by omega), hx]
    rw [ex, bytes_length, garbleBytes, ← e5] at len
    rw [bytes_length] at h3
    step with take_part_spec o x.deref i5 (by simp; omega) (by simp; split at len <;> omega) (by omega) as ⟨o', k1, k2, k3⟩
    simp only [deref_val] at k2 k3
    refine ⟨_, rfl, k1.trans h1, ?_, ?_⟩
    · rw [k2, h2, List.range_succ, List.filter_append, List.map_append, e5]
      cases c : (garblers p τ.val a.val).testBit j.val <;> simp [-List.getElem!_eq_getElem?_getD, c, ex, hb.2.2.2.1]
    · rw [List.range_succ, List.filter_append, List.foldl_append, ← h4, k3]
      cases c : (rowPanel p τ.val a.val).testBit j.val
      · have : x.val.length - i5.val = 0 := by simp [c] at len; omega
        simp [c, this, xorBytes, h3]
      · have : x.val.length - i5.val = (bytes o.rows.val).length := by simp [c] at len; simp; omega
        rw [this, List.take_length, List.drop_length, List.append_nil, List.filter_cons_of_pos c, List.filter_nil, List.foldl_cons,
          List.foldl_nil, ex, ← e5]
        exact ⟨by simp at this ⊢; omega, rfl⟩
  · rintro it it' o e ⟨h1, h2, h3, h4⟩
    simp only [garble.keep_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [rising_under g1 (by omega), rising_under g3 (by omega), ← h2, ← h4, ← hg, ← h1]
    rfl
theorem left_bytes_spec (h : InTwo p) (l : garble.Left) (hl : FitTables p (tablesOf l)) :
    garble.Left.bytes l ⦃ r => r.val = rowBytes p + (late p + 1) * garbledBytes p ⦄ := by
  have := usize_big
  have hs := h.sizes
  have hb := h.bytes
  obtain ⟨-, -, l1, l2, l3⟩ := hl
  simp only [tablesOf, List.length_map, bytes_length] at l1 l2 l3
  unfold garble.Left.bytes
  step as ⟨v, hv⟩
  have lv : v.val.length = garbledBytes p := by simpa using l2 (bytes v.val) (List.mem_map_of_mem (hv ▸ List.getElem_mem _))
  have : l.garbled.val.length * v.val.length ≤ 11 * 13710 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  simp [hj, hi, l1, l3, lv]

end Refine.Frazil.Proof
