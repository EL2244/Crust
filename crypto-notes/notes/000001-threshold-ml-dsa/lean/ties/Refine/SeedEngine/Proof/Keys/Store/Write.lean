import Refine.SeedEngine.Proof.Keys.Store.Form
import Refine.SeedEngine.Proof.Hash
/-! # Keys are written in the stored form -/
noncomputable section
namespace Refine.SeedEngine.Proof.Store
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine

theorem sizes {k : keys.Keys} (h : Fit k) : k.terms.n.val ≤ 31 ∧ k.seeds.val.length ≤ 2 ^ 22 ∧ k.covers.val.length ≤ 2 ^ 31 := by
  have n := h.valid.2.2.1
  obtain ⟨c1, c2⟩ := counts h
  exact ⟨n, c1 ▸ h.valid.2.2.2.1, c2 ▸ (coversOf_length ..).trans (Nat.pow_le_pow_right (by norm_num) n)⟩

theorem stored_bytes_spec' (W : Words64) {on} (k : keys.Keys) (h : FitBy on k) :
    keys.Keys.stored_bytes k ⦃ r => r.val = (stored k).length ⦄ := by
  have := usize_max W
  have := sizes' h
  have := h.me
  have tail : keys.TAIL.val = 193 := by unfold keys.TAIL; rfl
  unfold keys.Keys.stored_bytes sealed.Keys.sealed
  simp only [h.plain, bind_tc_ok, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  step as ⟨g, hg⟩
  rw [stored_length' h]
  scalar_tac
theorem stored_bytes_spec (W : Words64) (k : keys.Keys) (h : Fit k) : keys.Keys.stored_bytes k ⦃ r => r.val = (stored k).length ⦄ :=
  stored_bytes_spec' W k h.by

theorem flattened (s : Slice Key) (h : 32 * s.val.length ≤ Usize.max) :
    core.slice.SliceArray.as_flattened s ⦃ r => r.val = flat s.val ⦄ := by
  unfold core.slice.SliceArray.as_flattened
  have l : (s.val.flatMap (·.val)).length ≤ Usize.max := (flat_length s.val).trans_le h
  rw [dif_pos l, spec_ok, Slice.from_val]
  rfl

theorem written_loop_spec (W : Words64) (n me : Usize) (v : alloc.vec.Vec Key) (out : zeroize.Zeroizing (alloc.vec.Vec U8))
    (hn : n.val ≤ 31) (hv : v.val.length = n.val) (ho : out.val.val.length = 132) :
    keys.Keys.written_loop ⟨0#usize, n⟩ me v out ⦃ r => r.val.val = out.val.val ++ flat (v.val.eraseIdx me.val) ⦄ := by
  have := usize_max W
  unfold keys.Keys.written_loop
  refine index_loop _ (fun k (r : zeroize.Zeroizing (alloc.vec.Vec U8)) =>
    r.val.val = out.val.val ++ flat ((v.val.take k).eraseIdx me.val)) _ _ _ _ (by simp) (by simp [flat]) ?_ ?_
  · intro l it it' x hl e h
    simp only [keys.Keys.written_loop.body, e, bind_tc_ok, uncurry_apply_pair,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift]
    have next := erase_next v.val l.val me.val (by omega)
    split
    · have ne : l.val ≠ me.val := by scalar_tac
      step as ⟨a, ha⟩
      have len : x.val.val.length ≤ 132 + 32 * 31 := by
        have := List.length_eraseIdx_le (v.val.take l.val) me.val
        rw [h, List.length_append, flat_length]
        rw [List.length_take] at this
        omega
      step with extend_spec x.val a.to_slice (by simp; omega) as ⟨y, hy⟩
      exact ⟨_, rfl, by rw [next, if_neg ne, flat_append, flat_one, ← List.append_assoc, ← h, ← ha, hy, to_slice_val]⟩
    · have : l.val = me.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by rw [next, if_pos this, List.append_nil, h]⟩
  · intro it it' x e h
    simp only [keys.Keys.written_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le hv.le] at h⟩

theorem number_spec (me : Usize) (on : Bool) (h : me.val < 128) : keys.number me on ⦃ r => r.val = me.val + if on then 128 else 0 ⦄ := by
  unfold keys.number
  simp only [lift, bind_tc_ok]
  step as ⟨x, hx⟩
  have e : (UScalar.cast .U8 me).val = me.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (show me.val < 2 ^ UScalarTy.U8.numBits from (by omega : _ < 2 ^ 8))]
  rw [UScalar.val_or, e, hx]
  cases on
  · rw [show (UScalar.cast_fromBool .U8 false).val = 0 from rfl]; simp
  · rw [show (UScalar.cast_fromBool .U8 true).val = 1 from rfl, show 1 <<< 7 % U8.size = 2 ^ 7 by simp [U8.size, U8.numBits],
      Nat.or_two_pow_eq_add_of_lt h]; rfl
theorem whole {N : Usize} (a : Array U8 N) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := by
  simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice]
theorem sealed_spec (a b : Slice U8) : keys.sealed a b ⦃ r => bytes r.val.val = digest "seed-engine/stored" (bytes a.val ++ bytes b.val) ⦄ := by
  unfold keys.sealed
  simp only [lift, bind_tc_ok]
  step with digest_spec "seed-engine/stored" _ (by unfold Label; decide +kernel) as ⟨x, hx⟩
  simp only [zeroize.Zeroizing.new, spec_ok]
  rw [hx]
  simp [joined, Rust.parts]

theorem origin_encode_spec (o : keys.Origin) : keys.Origin.encode o ⦃ r => bytes r.val = originBytes o ⦄ := by
  unfold keys.Origin.encode
  cases o with
  | Run => exact (spec_ok _).2 rfl
  | Dealt d =>
    step as ⟨a, ha⟩
    unfold core.array.Array.index_mut
    have la : a.val = 1#u8 :: List.replicate 64 0#u8 := by rw [ha]; rfl
    obtain ⟨⟨s, back⟩, e, hs, ls, hb⟩ := spec_imp_exists
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨1#usize⟩ a.to_slice (by simp))
    simp only [core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut, Array.to_slice_mut, e, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨y, hy⟩
    subst hy
    have := hb d.to_slice
    dsimp only at this
    rw [Array.from_slice_val _ _ (by rw [this]; simp), this, to_slice_val, to_slice_val, la, originBytes]
    simp [List.setSlice!]
    rfl
open Classical in
theorem origin_eq (a b : keys.Origin) : keys.Origin.Insts.CoreCmpPartialEqOrigin.eq a b = ok (decide (a = b)) := by
  unfold keys.Origin.Insts.CoreCmpPartialEqOrigin.eq
  rcases a with _ | a <;> rcases b with _ | b
  · simp
  · exact (if_neg (show ¬ (0#isize : Isize) = 1#isize by scalar_tac)).trans (by simp)
  · exact (if_neg (show ¬ (1#isize : Isize) = 0#isize by scalar_tac)).trans (by simp)
  · exact (if_pos rfl).trans (by simp [array_eq])
open Classical in
theorem origin_ne (a b : keys.Origin) :
    core.cmp.PartialEq.ne.trait_default keys.Origin.Insts.CoreCmpPartialEqOrigin a b = ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, keys.Origin.Insts.CoreCmpPartialEqOrigin, origin_eq]
theorem report_of_spec (k kid tr) (p : Slice U8) (o) : keys.Report.of k kid tr p o ⦃ r =>
    r.kid = kid ∧ r.tr = tr ∧ r.profile.val = p.val ∧ r.holders = k.terms.holders ∧ r.setup = k.«name» ∧ r.keys = k.origin ∧ r.shares = o ⦄ := by
  unfold keys.Report.of
  simp [to_vec_eq]
theorem report_encode_spec (r : keys.Report) (h : r.profile.val.length < 2 ^ 31) : keys.Report.encode r ⦃ x => bytes x.val = reportBytes r ⦄ := by
  have := @usize_big
  unfold keys.Report.encode
  simp only [lift, bind_tc_ok, to_vec_eq]
  step with extend_spec ⟨r.kid.to_slice⟩ r.tr.to_slice (by simp; omega) as ⟨a, ha⟩
  step with extend_spec a r.holders.to_slice (by simp [ha]; omega) as ⟨b, hb⟩
  step with extend_spec b r.setup.to_slice (by simp [hb, ha]; omega) as ⟨c, hc⟩
  step with origin_encode_spec as ⟨o, ho⟩
  step with extend_spec c o.to_slice (by simp [hc, hb, ha]; omega) as ⟨d, hd⟩
  step with origin_encode_spec as ⟨p, hp⟩
  step with extend_spec d p.to_slice (by simp [hd, hc, hb, ha]; omega) as ⟨e, he⟩
  step with extend_spec e r.profile.deref (by simp [he, hd, hc, hb, ha]; omega) as ⟨g, hg⟩
  rw [reportBytes, hg, he, hd, hc, hb, ha, ← ho, ← hp]
  simp

open Classical in
theorem terms_eq (a b : keys.Terms) : keys.Terms.Insts.CoreCmpPartialEqTerms.eq a b = ok (decide (a = b)) := by
  obtain ⟨n, f, h, l, s⟩ := a
  obtain ⟨n', f', h', l', s'⟩ := b
  have e : keys.Long.Insts.CoreCmpPartialEqLong.eq l l' = ok (decide (l = l')) := by
    cases l <;> cases l' <;> simp [keys.Long.Insts.CoreCmpPartialEqLong.eq, read_discriminant, keys.Long.read_discriminant]
  simp only [keys.Terms.Insts.CoreCmpPartialEqTerms.eq, array_eq, e, bind_tc_ok, keys.Terms.mk.injEq]
  split_ifs <;> simp_all
theorem written_spec (W : Words64) {on} (k : keys.Keys) (id : Id) (h : FitBy on k) :
    keys.Keys.written k id ⦃ r => bytes r.val.val = laidOut k (bytes id.val) ⦄ := by
  have := usize_max W
  have := sizes' h
  have := h.me
  unfold keys.Keys.written
  step with stored_bytes_spec' W k h as ⟨size, _⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair]
  step with encodeTerms_spec k.terms h.valid as ⟨t, ht⟩
  have lt : t.val.length = 67 := by rw [← bytes_length, ht, termBytes_length]
  step with extend_spec (alloc.vec.Vec.with_capacity U8 size) t.deref (by simp) as ⟨a, ha⟩
  rw [with_capacity_val, List.nil_append, deref_val] at ha
  have em : alloc.vec.Vec.is_empty Global k.tag.digest = ok (decide (k.tag.digest.val = [])) := by
    simp only [alloc.vec.Vec.is_empty]
    cases k.tag.digest.val <;> rfl
  rw [em]
  simp only [bind_tc_ok]
  step with number_spec k.me _ (by omega) as ⟨x, hx⟩
  step with alloc.vec.Vec.push_spec a _ (by rw [ha]; omega) as ⟨b, hb⟩
  step with extend_spec b id.to_slice (by simp [hb, ha]; omega) as ⟨c, hc⟩
  have lc : c.val.length = 132 := by simp [hc, hb, ha, lt]
  step with written_loop_spec W k.terms.n k.me k.pairs ⟨c⟩ (by omega) h.pairs lc as ⟨d, hd⟩
  have ld : d.val.val.length ≤ 132 + 32 * 31 := by
    have := List.length_eraseIdx_le k.pairs.val k.me.val
    have := h.pairs
    rw [hd, List.length_append, flat_length]
    omega
  step with flattened k.seeds.deref (by rw [deref_val]; omega) as ⟨s, hs⟩
  rw [deref_val] at hs
  step with extend_spec d.val s (by rw [hs, flat_length]; omega) as ⟨e, he⟩
  step with flattened k.covers.deref (by rw [deref_val]; omega) as ⟨u, hu⟩
  rw [deref_val] at hu
  step with extend_spec e u (by rw [he, List.length_append, hs, hu, flat_length, flat_length]; omega) as ⟨r, hr⟩
  have me : le 1 (mark k) = [byte x] := by
    rw [← le_one, hx, mark]
    by_cases c : k.tag.digest.val = [] <;> simp [c]
  rw [laid_eq, head, hr, he, hd, hs, hu, me, ← ht]
  simp [hc, hb, ha]
theorem body_spec (W : Words64) {on} (k : keys.Keys) (h : FitBy on k) : keys.Keys.body k ⦃ r => bytes r.val.val = storedBody k ⦄ := by
  have := usize_max W
  have := sizes' h
  unfold keys.Keys.body
  step with written_spec W k k.«name» h as ⟨a, ha⟩
  have la := laid_length h k.«name»
  rw [← ha, bytes_length] at la
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  step with origin_encode_spec as ⟨o, ho⟩
  step with extend_spec a.val o.to_slice (by simp; omega) as ⟨b, hb⟩
  step with extend_spec b k.salt.to_slice (by simp [hb]; omega) as ⟨c, hc⟩
  rw [storedBody, hc, hb, ← ha, ← ho]
  simp
theorem digest_spec' (W : Words64) {on} (k : keys.Keys) (h : FitBy on k) : keys.Keys.digest k ⦃ r => bytes r.val.val = sealOf k ⦄ := by
  unfold keys.Keys.digest
  simp only [h.plain]
  step with body_spec W k h as ⟨a, ha⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_mono (sealed_spec _ _) fun r hr => ?_
  rw [hr, deref_val, deref_val, ha, sealOf]
theorem encode_spec' (W : Words64) {on} (k : keys.Keys) (h : FitBy on k) : keys.Keys.encode k ⦃ r => bytes r.val.val = stored k ⦄ := by
  have := usize_max W
  have := sizes' h
  unfold keys.Keys.encode
  step with body_spec W k h as ⟨a, ha⟩
  have la := body_length h
  rw [← ha, bytes_length] at la
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok,
    uncurry_apply_pair]
  step with sealed_spec as ⟨z, hz⟩
  simp only [whole, bind_tc_ok]
  step with extend_spec a.val z.val.to_slice (by simp; omega) as ⟨b, hb⟩
  simp only [sealed.append, h.plain, bind_tc_ok, spec_ok]
  rw [stored, sealOf, hb, bytes_append, to_slice_val, hz, deref_val, deref_val, ha]
theorem encode_spec (W : Words64) (k : keys.Keys) (h : Fit k) : keys.Keys.encode k ⦃ r => bytes r.val.val = stored k ⦄ := encode_spec' W k h.by
theorem digest_spec (W : Words64) (k : keys.Keys) (h : Fit k) : keys.Keys.digest k ⦃ r => bytes r.val.val = sealOf k ⦄ := digest_spec' W k h.by

end Refine.SeedEngine.Proof.Store
