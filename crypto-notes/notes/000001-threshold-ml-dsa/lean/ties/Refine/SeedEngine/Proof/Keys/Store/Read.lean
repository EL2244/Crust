import Refine.SeedEngine.Proof.Keys.Store.Write
import Refine.SeedEngine.Proof.Keys.Deal
/-! # Keys are read from the stored form -/
noncomputable section
namespace Refine.SeedEngine.Proof.Store
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine

theorem flattened_mut (s : Slice Key) (h : 32 * s.val.length ≤ Usize.max) :
    core.slice.SliceArray.as_flattened_mut s ⦃ r back => r.val.length = 32 * s.val.length ∧
      ∀ y : Slice U8, y.val.length = 32 * s.val.length → (back y).val.length = s.val.length ∧ flat (back y).val = y.val ⦄ := by
  unfold core.slice.SliceArray.as_flattened_mut
  step with flattened s h as ⟨r, hr⟩
  refine ⟨by rw [hr, flat_length], fun y hy => ⟨by simp, flat_chunks _ _ (by simpa using hy) fun i hi => ?_⟩⟩
  have hi' : i < s.val.length := by simpa using hi
  have l : ((y.val.drop (32 * i)).take 32).length = 32 := by rw [List.length_take, List.length_drop]; omega
  simp only [Slice.from_val, List.getElem_mapIdx]
  split
  · simp
  · exact absurd l ‹_›

theorem read_loop_spec (b : Slice U8) (n me : Usize) (v : alloc.vec.Vec Key) (hm : me.val < n.val) (hv : v.val.length = n.val)
    (hb : 132 + 32 * (n.val - 1) ≤ b.val.length) :
    keys.Keys.read_loop0 ⟨0#usize, n⟩ b me v 132#usize ⦃ r p => r.val.length = n.val ∧ r.val[me.val]? = v.val[me.val]? ∧
      p.val = 132 + 32 * (n.val - 1) ∧ flat (r.val.eraseIdx me.val) = (b.val.drop 132).take (32 * (n.val - 1)) ⦄ := by
  have := b.property
  unfold keys.Keys.read_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec Key × Usize) => x.1.val.length = n.val ∧ x.1.val[me.val]? = v.val[me.val]? ∧ ∃ c,
    c + (if me.val < k then 1 else 0) = k ∧ x.2.val = 132 + 32 * c ∧ flat ((x.1.val.take k).eraseIdx me.val) = (b.val.drop 132).take (32 * c))
    _ _ _ _ (by simp) ⟨hv, rfl, 0, by simp, by simp, by simp [flat]⟩ ?_ ?_
  · rintro l it it' ⟨x, p⟩ hl e ⟨h1, h2, c, h3, h4, h5⟩
    dsimp only at h1 h2 h4 h5
    simp only [keys.Keys.read_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, Array.to_slice_mut]
    split
    · have ne : l.val ≠ me.val := by scalar_tac
      have room : c + 1 ≤ n.val - 1 := by split at h3 <;> omega
      step as ⟨a, back, ha, hback⟩
      step as ⟨q, hq⟩
      step as ⟨s, hs, ls⟩
      have ls : s.val.length = 32 := by scalar_tac
      step as ⟨s', es⟩
      step as ⟨q', hq'⟩
      subst s' back
      refine ⟨_, rfl, by simp [h1], ?_, c + 1, by split at h3 <;> split <;> omega, by dsimp only; omega, ?_⟩
      · simp [List.getElem?_set_ne ne, h2]
      · dsimp only
        rw [erase_next _ _ _ (by simp; omega), if_neg ne, flat_append, flat_one]
        simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self, List.take_set_of_le (Nat.le_refl _)]
        rw [h5, Array.from_slice_val _ _ ls, hs, List.slice, hq, h4, Nat.mul_add, List.take_add, List.drop_drop]
        simp
    · have : l.val = me.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, h1, h2, c, by split at h3 <;> split <;> omega, h4, ?_⟩
      rw [erase_next _ _ _ (by dsimp only; omega), if_pos this, List.append_nil, h5]
  · rintro it it' ⟨x, p⟩ e ⟨h1, h2, c, h3, h4, h5⟩
    simp only [keys.Keys.read_loop0.body, e, bind_tc_ok]
    obtain rfl : c = n.val - 1 := by rw [if_pos hm] at h3; omega
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h4, by rwa [List.take_of_length_le h1.le] at h5⟩

theorem zero_keys (n : Usize) : alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) (Array.repeat 32#usize 0#u8) n
    ⦃ v => v.val = List.replicate n.val (Array.repeat 32#usize 0#u8) ∧ v.val.length = n.val ⦄ :=
  alloc.vec.from_elem_spec _ _ n (array_clone _)

theorem cut (l : List U8) (h : 132 ≤ l.length) :
    l = [l[0]] ++ [l[1]] ++ [l[2]] ++ l.slice 3 67 ++ [l[67]] ++ l.slice 68 132 ++ l.drop 132 := by
  have a : l.drop 3 = (l.drop 3).take 64 ++ l.drop 67 := by
    rw [show l.drop 67 = (l.drop 3).drop 64 by rw [List.drop_drop], List.take_append_drop]
  have b : l.drop 68 = (l.drop 68).take 64 ++ l.drop 132 := by
    rw [show l.drop 132 = (l.drop 68).drop 64 by rw [List.drop_drop], List.take_append_drop]
  simp only [List.slice, List.append_assoc, List.cons_append, List.nil_append, Nat.reduceSub]
  rw [← b, ← List.drop_eq_getElem_cons, ← a, ← List.drop_eq_getElem_cons, ← List.drop_eq_getElem_cons, ← List.drop_eq_getElem_cons,
    List.drop_zero]

set_option maxHeartbeats 800000 in
open Classical in
theorem read_spec (W : Words64) (on) (kin : ∀ F ∈ on, Kin.Ok F) (b : Slice U8) : keys.Keys.read b on ⦃ r => match r with
    | .Ok k => FitBy on k ∧ k.origin = .Run ∧ laidOut k (bytes k.«name».val) = bytes b.val
    | .Err e => e = .Malformed ∧ ¬ ∃ k, ∃ id : Id, FitBy on k ∧ laidOut k (bytes id.val) = bytes b.val ⦄ := by
  have big := usize_max W
  unfold keys.Keys.read
  dsimp only
  split
  · refine (spec_ok _).2 ⟨rfl, fun ⟨k, id, h, e⟩ => ?_⟩
    have := laid_length h id
    rw [e, bytes_length] at this
    scalar_tac
  have hb : 132 ≤ b.val.length := by scalar_tac
  simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  step as ⟨m, hm⟩
  step as ⟨s1, hs1, l1⟩
  step as ⟨s2, e2⟩
  step as ⟨s4, hs4, l4⟩
  step as ⟨s5, e5⟩
  step as ⟨x, hx⟩
  subst s2 s5
  refine spec_bind (Pₘ := fun r : Id × Id × keys.Long => r.1.val = s1.val ∧ r.2.1.val = s4.val ∧
    (if r.2.2 = .Keccak then 1 else 0) = x.val % 2) ?_ ?_
  · have a1 := Array.from_slice_val (Array.repeat 64#usize 0#u8) s1 (by scalar_tac)
    have a4 := Array.from_slice_val (Array.repeat 64#usize 0#u8) s4 (by scalar_tac)
    have bit : (x &&& 1#u8).val = x.val % 2 := Rust.Scalar.and_low (k := 1) rfl
    split
    · exact (spec_ok _).2 ⟨a1, a4, by simp; scalar_tac⟩
    · exact (spec_ok _).2 ⟨a1, a4, by simp; scalar_tac⟩
  rintro ⟨holders, id, long⟩ ⟨eh, ei, el⟩
  dsimp only at eh ei el
  simp only [uncurry_apply_pair]
  step as ⟨x', hx'⟩
  step as ⟨y, hy⟩
  step as ⟨slots, hslots⟩
  step as ⟨f, hf⟩
  step as ⟨high, hhigh⟩
  rw [version_eq, bind_tc_ok]
  step as ⟨zero, hzero⟩
  obtain ⟨n, hn⟩ : ∃ n, n = b.val[0] := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, (⟨UScalar.cast .Usize n, UScalar.cast .Usize f, holders, long, slots⟩ : keys.Terms) = t := ⟨_, rfl⟩
  have tn : t.n = UScalar.cast .Usize n := by rw [← ht]
  have tf : t.f = UScalar.cast .Usize f := by rw [← ht]
  generalize hme : UScalar.cast .Usize (m &&& 127#u8) = me
  have em : me.val = m.val % 128 := by rw [← hme, U8.cast_Usize_val_eq]; exact Rust.Scalar.and_low (k := 7) rfl
  have hm2 : m.val < 2 ^ 8 := m.hBounds
  have hx2 : x.val < 2 ^ 8 := x.hBounds
  have ey : y.val = x.val / 2 := by rw [hy, hx', ← hx, Nat.shiftRight_eq_div_pow]
  have es : slots.val = x.val / 2 + 1 := by rw [hslots, U8.cast_Usize_val_eq, ey]
  have nt : Narrow t := by
    rw [← ht]
    refine ⟨?_, ?_, by dsimp only; omega, by dsimp only; omega⟩ <;> rw [U8.cast_Usize_val_eq]
    exacts [n.hBounds, f.hBounds]
  have top : bytes b.val = head t m.val id.val ++ bytes (b.val.drop 132) := by
    conv_lhs => rw [cut b.val hb]
    rw [head, termBytes_eq, ← ht]
    dsimp only
    rw [U8.cast_Usize_val_eq, U8.cast_Usize_val_eq, el, es, show x.val % 2 + 2 * (x.val / 2 + 1 - 1) = x.val by omega, le_one, le_one,
      le_one, le_one, eh, ei, hs1, hs4, hm, hx, hn, hf]
    simp only [bytes_append, bytes_cons, bytes_nil]
  have same : ∀ k (a : Id), FitBy on k → laidOut k (bytes a.val) = bytes b.val →
      k.terms = t ∧ k.me.val = me.val ∧ (me.val + if on.isSome then 128 else 0) = m.val := fun k a h e => by
    have := h.me
    have := h.valid.2.2.1
    rw [laid_eq, top, mark_eq h] at e
    obtain ⟨e1, e2, -⟩ := head_inj (narrow h.valid) nt (by split <;> omega) hm2 e
    refine ⟨e1, by split at e2 <;> omega, ?_⟩
    rw [← e2]
    split at e2 <;> omega
  clear em
  have ehigh : high.val = f.val / 16 := by rw [hhigh, Nat.shiftRight_eq_div_pow]
  split
  · rename_i c
    refine (spec_ok _).2 ⟨rfl, fun ⟨k, a, h, e⟩ => bne_iff_ne.1 c (UScalar.eq_of_val_eq ?_)⟩
    have v := h.valid
    rw [(same k a h e).1, Valid, tf, U8.cast_Usize_val_eq] at v
    omega
  rename_i first
  have first : high.val = zero.val := by simpa using first
  step as ⟨n', hn'⟩
  step as ⟨f', hf'⟩
  have low : f' &&& 15#u8 = f := UScalar.eq_of_val_eq (by
    rw [Rust.Scalar.and_low (k := 4) rfl, hf', ← hf]; omega)
  rw [low, hn', ← hn, ht, ← tn]
  clear low hn' hf' first ehigh
  step with keys_serves_spec W t on as ⟨v, hv⟩
  split
  swap
  · exact (spec_ok _).2 ⟨rfl, fun ⟨k, a, h, e⟩ => ‹¬ v = true› (hv.2 ((same k a h e).1 ▸ h.serves))⟩
  have S := hv.1 ‹_›
  have h := S.valid
  have ⟨h1, h2, h3, h4, _⟩ := h
  split
  · refine (spec_ok _).2 ⟨rfl, fun ⟨k, a, hk, e⟩ => ?_⟩
    have := hk.me
    rw [(same k a hk e).1, (same k a hk e).2.1] at this
    scalar_tac
  have lt : me.val < t.n.val := by scalar_tac
  step as ⟨m', hm'⟩
  step with number_spec me _ (by omega) as ⟨nb, hnb⟩
  have mm : m'.val = m.val := by rw [hm', hm]
  have hnb : (me.val + if on.isSome then 128 else 0) = nb.val := hnb.symm
  split
  · rename_i c
    refine (spec_ok _).2 ⟨rfl, fun ⟨k, a, hk, e⟩ => ?_⟩
    exact (bne_iff_ne.1 c) (UScalar.eq_of_val_eq (mm.trans ((same k a hk e).2.2.symm.trans hnb)))
  rename_i c0
  have marked : (me.val + if on.isSome then 128 else 0) = m.val := by
    rw [hnb, ← mm, show m'.val = nb.val by simpa using c0]
  clear hnb mm c0
  rw [show keys.Keys.read_loop1 = keys.Keys.read_loop0 from rfl]
  split
  on_goal 1 =>
    obtain rfl : on = none := Option.isNone_iff_eq_none.1 ‹_›
    step with seeds_spec W t (by omega) h3 as ⟨a2, e2⟩
    step as ⟨a3, e3⟩
    step as ⟨a4, e4⟩
    split
    · refine (spec_ok _).2 ⟨rfl, fun ⟨k, a, hk, e⟩ => ?_⟩
      have := laid_length hk a
      rw [e, bytes_length, (counts ((fit_iff k).2 hk)).1, (same k a hk e).1] at this
      scalar_tac
  all_goals
    refine spec_bind (lists_spec W t _ kin S me (by omega)) ?_
    rintro ⟨held, crews, tag⟩ ⟨hh, hc, htag⟩
    dsimp only at hh hc htag
    have few : crews.val.length ≤ 2 ^ 31 := by rw [← nats_length, hc]; exact (List.length_filter_le ..).trans (crewsOn_length S)
    have few' : held.val.length ≤ 2 ^ 31 := by rw [← nats_length, hh]; exact (List.length_filter_le ..).trans (setsOn_length kin S)
    step as ⟨b1, f1⟩
    step as ⟨b3, f3⟩
    step as ⟨b4, f4⟩
    step as ⟨b5, f5⟩
    step as ⟨a6, f6⟩
    have size : a6.val = 132 + 32 * (t.n.val - 1 + held.val.length + crews.val.length) := by scalar_tac
    split
    · refine (spec_ok _).2 ⟨rfl, fun ⟨k, a, hk, e⟩ => ?_⟩
      have := laid_length hk a
      rw [e, bytes_length, hk.seeds, hk.covers, ← nats_length k.sets.val, ← nats_length k.crews.val, hk.sets, hk.crews,
        (same k a hk e).1, (same k a hk e).2.1, ← hh, ← hc, nats_length, nats_length] at this
      scalar_tac
    have len : b.val.length = a6.val := by scalar_tac
    clear f1 f3 f4 f5 f6 same
    step with zero_keys t.n as ⟨z, hz, lz⟩
    step with zero_keys held.len as ⟨zs, _, ls⟩
    step with read_loop_spec b t.n me z lt lz (by omega) as ⟨pairs, p, p1, p2, p3, p4⟩
    step with zero_keys crews.len as ⟨zc, _, lz⟩
    have ls : zs.slice.val.length = held.val.length := ls.trans (vec_len_val _)
    have lz : zc.slice.val.length = crews.val.length := lz.trans (vec_len_val _)
    step as ⟨d, hd⟩
    have ed : d.val = 32 * held.val.length := by rw [hd, vec_len_val]; exact congrArg _ ls
    step as ⟨q, hq⟩
    simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step with flattened_mut zs.slice (by omega) as ⟨s7, back, l7, hback⟩
    step as ⟨s8, hs8, l8⟩
    have l8 : s8.val.length = 32 * zs.slice.val.length := by scalar_tac
    step as ⟨s9, e9⟩
    step with flattened_mut zc.slice (by omega) as ⟨s11, back', l11, hback'⟩
    step as ⟨s12, hs12, l12⟩
    have l12 : s12.val.length = 32 * zc.slice.val.length := by scalar_tac
    step as ⟨s13, e13⟩
    subst s9 s13
    obtain ⟨k1, k2⟩ := hback s8 l8
    obtain ⟨k3, k4⟩ := hback' s12 l12
    have fit := FitBy.mk (k := ⟨t, me, id, pairs, held, ⟨back s8⟩, crews, ⟨back' s12⟩, tag, .Run, Array.repeat 64#usize 0#u8, none⟩) kin S lt p1
      (by simp [keyList, p2, hz, lt, bytes]; rfl) hh (k1.trans ls) hc (k3.trans lz) htag (run_named rfl rfl) rfl
    refine ⟨fit, ?_⟩
    · rw [laid_eq, top, mark_eq fit, ← marked]
      dsimp only
      rw [p4, vec_mk_val (back s8), vec_mk_val (back' s12), k2, k4, hs8, hs12, List.slice, hq, Nat.add_sub_cancel_left, ← List.drop_drop (i := d.val) (j := p.val),
        List.append_assoc, List.take_append_drop, p3, ← List.drop_drop, List.take_append_drop]

theorem origin_decode_spec (b : Slice U8) : keys.Origin.decode b ⦃ r => match r with
    | .Ok o => originBytes o = bytes b.val
    | .Err e => e = .Malformed ∧ ¬ ∃ o, originBytes o = bytes b.val ⦄ := by
  unfold keys.Origin.decode
  dsimp only
  split
  · refine (spec_ok _).2 ⟨rfl, fun ⟨o, e⟩ => ?_⟩
    have := originBytes_length o
    rw [e, bytes_length] at this
    scalar_tac
  have lb : b.val.length = 65 := by scalar_tac
  simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  step as ⟨s1, hs1, l1⟩
  step as ⟨s2, e2⟩
  step as ⟨x, hx⟩
  subst s2
  have cut : bytes b.val = byte x :: bytes s1.val := by
    rw [hx, hs1, ← bytes_cons, ← List.drop_eq_getElem_cons, List.drop_zero]
  refine spec_bind (Pₘ := fun o => ∀ o', originBytes o' = bytes b.val → o' = o) ?_ fun o ho => ?_
  · have a1 := Array.from_slice_val (Array.repeat 64#usize 0#u8) s1 (by scalar_tac)
    split
    · rename_i c
      refine (spec_ok _).2 fun o' e => originBytes_inj ?_
      rw [e, cut, originBytes, a1, c]; rfl
    · rename_i c
      refine (spec_ok _).2 ?_
      rintro (_ | d) e
      · rfl
      · rw [cut] at e
        exact absurd (List.cons.inj (bytes_injective (a₁ := [x]) (a₂ := [1#u8]) (by rw [bytes_cons, ← (List.cons.inj e).1]; rfl))).1 c
  step with origin_encode_spec as ⟨a, ha⟩
  have full : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice U8) b () = ok b := by
    simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice]
  simp only [whole, full, slice_eq, bind_tc_ok, to_slice_val]
  split
  · exact (spec_ok _).2 (ha.symm.trans (congrArg bytes (of_decide_eq_true ‹_›)))
  · exact (spec_ok _).2 ⟨rfl, fun ⟨o', e⟩ => ‹¬ _› (decide_eq_true (bytes_injective (by rw [ha, ← ho o' e, e])))⟩

theorem named_spec (k : keys.Keys) (h : Valid k.terms) : keys.Keys.named k ⦃ r => (r = true ↔ NameFits k) ⦄ := by
  unfold keys.Keys.named NameFits
  cases k.origin with
  | Run =>
    simp only [array_eq, spec_ok, decide_eq_true_eq]
    have z : bytes (Array.repeat 64#usize 0#u8).val = List.replicate 64 0 := by simp [bytes]; rfl
    exact ⟨fun e => by rw [e, z], fun e => Aeneas.Std.Array.ext _ _ (bytes_injective (e.trans z.symm))⟩
  | Dealt d =>
    step with dealt_name_spec d k.salt k.terms h as ⟨a, ha⟩
    simp only [array_eq, spec_ok, decide_eq_true_eq]
    rw [deref_val] at ha
    exact ⟨fun e => by rw [e, ha], fun e => Aeneas.Std.Array.ext _ _ (bytes_injective (e.trans ha.symm))⟩
theorem FitBy.renamed {on k} (h : FitBy on k) {id o s} (n : NameFits { k with «name» := id, origin := o, salt := s }) :
    FitBy on { k with «name» := id, origin := o, salt := s } :=
  ⟨h.kin, h.serves, h.me, h.pairs, h.own, h.sets, h.seeds, h.crews, h.covers, h.tag, n, h.plain⟩

theorem stored_spec (W : Words64) (on) (kin : ∀ F ∈ on, Kin.Ok F) (b : Slice U8) : keys.Keys.stored b on ⦃ ReadsStored (FitBy on) b ⦄ := by
  have big := usize_max W
  have tail : keys.TAIL.val = 193 := by unfold keys.TAIL; rfl
  unfold keys.Keys.stored
  step as ⟨i1, h1⟩
  split
  · refine (spec_ok _).2 ⟨rfl, fun ⟨k, h, e⟩ => ?_⟩
    have := stored_length' h
    rw [e, bytes_length] at this
    scalar_tac
  have lb : 325 ≤ b.val.length := by scalar_tac
  step as ⟨e, he⟩
  step as ⟨l, hl⟩
  have he : e.val = b.val.length - 193 := by scalar_tac
  have hl : l.val = b.val.length - 64 := by scalar_tac
  have cut : b.val.take e.val ++ b.val.slice e.val (e.val + 65) ++ b.val.slice (e.val + 65) l.val ++ b.val.drop l.val = b.val ∧
      b.val.take e.val ++ b.val.slice e.val (e.val + 65) ++ b.val.slice (e.val + 65) l.val = b.val.take l.val := by
    have a : b.val.take l.val = b.val.take e.val ++ b.val.slice e.val (e.val + 65) ++ b.val.slice (e.val + 65) l.val := by
      simp only [List.slice]
      rw [← List.take_add, show e.val + (e.val + 65 - e.val) = e.val + 65 by omega, ← List.take_add]
      congr 1; omega
    exact ⟨by rw [← a, List.take_append_drop], a.symm⟩
  have parts : ∀ k, FitBy on k → stored k = bytes b.val → laidOut k (bytes k.«name».val) = bytes (b.val.take e.val) ∧
      originBytes k.origin = bytes (b.val.slice e.val (e.val + 65)) ∧ k.salt.val = b.val.slice (e.val + 65) l.val ∧
      sealOf k = bytes (b.val.drop l.val) ∧ storedBody k = bytes (b.val.take l.val) := fun k _ c => by
    rw [← cut.1, bytes_append, stored] at c
    obtain ⟨c0, c4⟩ := List.append_inj' c (by rw [sealOf_length, bytes_length, List.length_drop]; omega)
    have c := c0
    rw [storedBody, bytes_append, bytes_append] at c
    obtain ⟨c, c3⟩ := List.append_inj' c (by simp [List.slice]; omega)
    obtain ⟨c1, c2⟩ := List.append_inj' c (by rw [originBytes_length]; simp [List.slice]; omega)
    exact ⟨c1, c2, bytes_injective c3, c4, by rw [c0, cut.2]⟩
  step as ⟨s, hs, _⟩
  have hs : s.val = b.val.take e.val := hs.trans (by simp [List.slice])
  step with read_spec W on kin s as ⟨r, hr⟩
  rw [hs] at hr
  rcases r with k | err
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 ⟨hr.1, fun ⟨k, h, c⟩ => hr.2 ⟨k, _, h, (parts k h c).1⟩⟩
  obtain ⟨F, -, laid⟩ := hr
  have tags : ∀ k', FitBy on k' → bytes k'.tag.digest.val = bytes k.tag.digest.val := fun k' h => h.tag.1.trans F.tag.1.symm
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨s1, hs1, _⟩
  step as ⟨s3, hs3, _⟩
  have hs3 : s3.val = b.val.take l.val := hs3.trans (by simp [List.slice])
  step with sealed_spec as ⟨z, hz⟩
  rw [deref_val, hs3] at hz
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, whole, bind_tc_ok]
  step as ⟨b1, hb1⟩
  rw [hs1, to_slice_val] at hb1
  split
  swap
  · refine (spec_ok _).2 ⟨rfl, fun ⟨k', h, c⟩ => ‹¬ _› (hb1.2 (bytes_injective ?_))⟩
    obtain ⟨-, -, -, c4, c5⟩ := parts k' h c
    rw [← c4, hz, sealOf, tags k' h, c5]
  have sealed := hb1.1 ‹_›
  step as ⟨i4, h4⟩
  step as ⟨s5, hs5, _⟩
  step with origin_decode_spec s5 as ⟨r1, hr1⟩
  rw [hs5, h4] at hr1
  rcases r1 with o | err
  swap
  · simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 ⟨hr1.1, fun ⟨k', h, c⟩ => hr1.2 ⟨_, (parts k' h c).2.1⟩⟩
  simp only [bind_tc_ok, lift, Array.to_slice_mut, uncurry_apply_pair]
  step as ⟨i5, h5⟩
  step as ⟨s7, hs7, l7⟩
  step as ⟨s8, e8⟩
  subst s8
  have salt : (k.salt.from_slice s7).val = b.val.slice (e.val + 65) l.val := by
    rw [Array.from_slice_val _ _ (by scalar_tac), hs7, h5]
  step with named_spec { k with origin := o, salt := k.salt.from_slice s7 } F.valid as ⟨b2, hb2⟩
  split
  · refine (spec_ok _).2 ⟨FitBy.renamed F (id := k.«name») (hb2.1 ‹_›), ?_⟩
    have body : storedBody { k with origin := o, salt := k.salt.from_slice s7 } = bytes (b.val.take l.val) := by
      rw [← cut.2, bytes_append, bytes_append, ← laid, ← hr1, ← salt]; rfl
    rw [stored, sealOf, body]
    dsimp only
    rw [← hz, ← sealed, ← bytes_append, List.take_append_drop]
  · refine (spec_ok _).2 ⟨rfl, fun ⟨k', h, c⟩ => ‹¬ _› (hb2.2 ?_)⟩
    obtain ⟨c1, c2, c3, -⟩ := parts k' h c
    obtain ⟨n, e'⟩ := laid_inj F h (laid.trans c1.symm)
    have := h.named
    rwa [e', ← n, originBytes_inj (c2.trans hr1.symm), Aeneas.Std.Array.ext _ _ (c3.trans salt.symm)] at this
theorem decode_spec (W : Words64) (b : Slice U8) : keys.Keys.decode b ⦃ ReadsStored Fit b ⦄ := by
  rw [show Fit = FitBy none from funext fun k => propext (fit_iff k)]
  exact stored_spec W none (by simp) b

end Refine.SeedEngine.Proof.Store
