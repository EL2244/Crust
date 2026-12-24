import Refine.Freshet.Proof.Finalization.Sift
import Refine.Freshet.Proof.Finalization.Choices
import Refine.Freshet.Proof.Decode
/-! # The steps that read the shares in clear -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical ControlFlow
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers shuffled blend inner subVals)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open Refine.RangeKeys (upto_succ mem_upto get_set! nats_get rowsOf_row fq_get vidx sidx vget sget vmut vpush sto times less more vfill
  push_loop list_ext! put_values_spec inner_spec cast_inj fq_take red_of_get fq_eq_map)
variable [Lock]

theorem final_shown_spec (hs : s.Ok) {y : finalization.Shares} (hy : SharesGood O s y) (round : U8) :
    y.shown round ⦃ r => bytes r.val = le 1 round.val ++ ((sharesOf y).inClear s).flatMap
      (fun i => le 1 i ++ pack (sharesOf y).values[i - 1]!) ∧ Short r.val ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, g3, -⟩ := hs.sizes
  have n128 := hs.2
  have big := usize_big
  have lc := hy.clear
  have lv := hy.values
  unfold finalization.Shares.shown finalization.Shares.shown_loop
  apply spec_bind (vpush _ round (by simp; omega))
  rintro o ⟨o1, o2⟩
  let I (k : ℕ) (u : alloc.vec.Vec U8) : Prop := bytes u.val = le 1 round.val ++
    ((List.range' 1 k).filter (y.clear.val[· - 1]!)).flatMap (fun i => le 1 i ++ pack (sharesOf y).values[i - 1]!) ∧
    u.val.length ≤ 1 + 2209 * k
  refine spec_mono (index_loop _ I (I s.n) 0#usize y.clear.len o (by simp) ⟨by simp [o1, le_one], by simp [o1]⟩ ?_ ?_) ?_
  · rintro i it it' u hi e ⟨u1, u2⟩
    have li : i.val < s.n := by simpa [lc] using hi
    unfold finalization.Shares.shown_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, vget y.clear rfl (by omega : i.val < _), lift, I, upto_succ, List.filter_append,
      List.flatMap_append, List.filter_singleton, Nat.add_sub_cancel, ← List.append_assoc, ← u1,
      vget y.values rfl (by omega : i.val < _)]
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, by simp [Bool.eq_false_iff.2 ‹_›], by omega⟩
    rename_i c
    obtain ⟨v1, v2⟩ := hy.share (hy.fits _ li c).has
    rw [Nat.add_sub_cancel] at v1 v2
    have ci : (UScalar.cast .U8 i).val = i.val := by scalar_tac
    step as ⟨j, hj⟩
    apply spec_bind (vpush u j (by omega))
    rintro u' ⟨p1, p2⟩
    have lp : Refine.RangeKeys.Spec.packedLen (y.values.val[i.val]!).val.length ≤ 2208 := by
      rw [v2]; unfold Refine.RangeKeys.Spec.packedLen Setting.width; omega
    apply spec_bind (put_values_spec u' _ (by rwa [deref_val]) (by rw [deref_val]; omega))
    intro r hr
    have lr := congrArg List.length hr
    rw [deref_val] at hr lr
    simp only [bytes_length, List.length_append, Refine.RangeKeys.pack_length, Refine.RangeKeys.fq_length] at lr
    refine (spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
    have ej : i.val + 1 = j.val := by omega
    rw [hr, p1, c, cond_true, List.flatMap_singleton, Nat.add_sub_cancel, ej, le_one, bytes_append, List.append_assoc,
      ← rowsOf_row]
    rfl
  · intro it it' u e h
    unfold finalization.Shares.shown_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lc] using h⟩
  · rintro r ⟨r1, r2⟩
    exact ⟨r1, by unfold Short; omega⟩

/-- The words m hold f at each party in clear. -/
def Mixes (s : Setting) (y : Shares) (m : List U32) (f : ℕ → Fq) : Prop :=
  m.length = s.n ∧ Red m ∧ ∀ i ∈ y.inClear s, ((m[i - 1]!).val : Fq) = f i
omit [Lock] in
theorem inner_take (a b : Vals) {n : ℕ} (h : a.length ≤ n) : inner a (b.take n) = inner a b :=
  Finset.sum_congr rfl fun k hk => by
    have := Finset.mem_range.1 hk
    simp [List.getElem!_eq_getElem?_getD, show k < n by omega]

theorem mixed_spec (h : SettingIs x s) {y : finalization.Shares} (hy : SharesGood O s y) (w : Slice U32) (hw : Red w.val)
    (hl : s.width ≤ w.val.length) :
    y.mixed x w ⦃ r => Mixes s (sharesOf y) r.val fun i => inner (sharesOf y).values[i - 1]! (fq w.val) ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, g3, -⟩ := h.ok.sizes
  have hg := h.groups
  have hn := h.n
  have big := usize_big
  have lc := hy.clear
  have lv := hy.values
  obtain ⟨a, ea, ha⟩ := times 256#usize 256 x.groups (by omega)
  have ha' : a.val = s.width := by rw [ha, hg]; rfl
  unfold finalization.Shares.mixed finalization.Shares.mixed_loop
  apply spec_bind (vfill _ 0#u32 x.n rfl)
  intro o ho
  let I (k : ℕ) (u : alloc.vec.Vec U32) : Prop := u.val.length = s.n ∧ Red u.val ∧
    ∀ i < k, y.clear.val[i]! = true → ((u.val[i]!).val : Fq) = inner (sharesOf y).values[i]! (fq w.val)
  refine spec_mono (index_loop _ I (I s.n) 0#usize x.n o (by simp)
    ⟨by simp [ho, hn], fun b hb => by rw [ho] at hb; rw [List.eq_of_mem_replicate hb]; decide, by simp⟩ ?_ ?_) ?_
  · rintro i it it' u hi e ⟨u1, u2, u3⟩
    unfold finalization.Shares.mixed_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, vget y.clear rfl (by omega : i.val < _), ea,
      vget y.values rfl (by omega : i.val < _)]
    split
    swap
    · refine (spec_ok _).2 ⟨_, rfl, u1, u2, fun j hj c => u3 j ?_ c⟩
      exact lt_of_le_of_ne (by omega) fun e => ‹¬ _› (e ▸ c)
    rename_i c
    obtain ⟨v1, v2⟩ := hy.share (hy.fits _ (by omega) c).has
    rw [Nat.add_sub_cancel] at v1 v2
    apply spec_bind (sto w a (by omega))
    rintro b ⟨b1, b2⟩
    apply spec_bind (inner_spec _ b (by rwa [deref_val]) (b1 ▸ hw.take _) (by rw [deref_val]; omega)
      (by rw [deref_val, v2]; unfold Setting.width; omega))
    rintro r ⟨r1, r2⟩
    apply spec_bind (vmut u i (by omega))
    rintro ⟨d, back⟩ ⟨-, hb⟩
    refine (spec_ok _).2 ⟨_, rfl, by simp [hb, u1], hb r ▸ u2.set _ r1, fun j hj c' => ?_⟩
    rw [hb, get_set! _ _ _ _ (by omega)]
    split
    · rw [r2, deref_val, b1, fq_take, inner_take _ _ (by rw [Refine.RangeKeys.fq_length]; omega), ‹j = _›, ← rowsOf_row]; rfl
    · exact u3 j (by omega) c'
  · intro it it' u e h
    unfold finalization.Shares.mixed_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩
  · rintro r ⟨r1, r2, r3⟩
    refine ⟨r1, r2, fun i hi => ?_⟩
    obtain ⟨i1, i2⟩ := mem_inClear.1 hi
    exact r3 _ (by have := mem_upto.1 i1; omega) i2

theorem fitting_spec (hs : s.Ok) (p : Slice U32) (clear : Slice Bool) (m : Slice U32) {y : Shares} {f : ℕ → Fq} (hp : Red p.val)
    (hc : clear.val = y.clear) (hl : y.clear.length = s.n) (hm : Mixes s y m.val f) : finalization.fitting p clear m ⦃ r =>
      nats r.val = (y.inClear s).filter fun i : ℕ => (polyOf p.val).eval (i : Fq) = f i ⦄ := by
  have n128 := hs.2
  have big := usize_big
  obtain ⟨m1, m2, m3⟩ := hm
  have lc : clear.val.length = s.n := hc ▸ hl
  unfold finalization.fitting finalization.fitting_loop
  refine spec_mono (sift_loop _ (fun i : ℕ => decide ((polyOf p.val).eval (i : Fq) = f i) && y.clear[i - 1]!) clear.len _ ?_ ?_) ?_
  · intro i it it' u hi e hu
    have li : i.val < s.n := by simpa [lc] using hi
    obtain ⟨j, ej, hj⟩ := place_word i (by omega)
    unfold finalization.fitting_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget clear rfl (by omega : i.val < _), lift, ej, Nat.add_sub_cancel, ← hc,
      sget m rfl (by omega : i.val < _)]
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, by simp [Bool.eq_false_iff.2 ‹_›]⟩
    rename_i c
    apply spec_bind (evaluate_spec p j hp (by rw [hj]; exact lt_of_le_of_lt (li.trans_le n128) (by decide)))
    rintro v ⟨v1, v2⟩
    have := m3 (i.val + 1) (mem_inClear.2 ⟨mem_upto.2 (by omega), hc ▸ c⟩)
    rw [Nat.add_sub_cancel] at this
    rw [← this, ← hj, ← v2, c, Bool.and_true]
    simp only [cast_inj v1 (m2.get _)]
    split
    · apply spec_bind (vpush u j (by simp at hu; omega))
      rintro u' ⟨p1, -⟩
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos (decide_eq_true (congrArg _ ‹_›)), p1, nats_append]; rfl⟩
    · exact (spec_ok _).2 ⟨_, rfl, by
        rw [if_neg fun c => ‹¬ _› (UScalar.eq_of_val_eq (of_decide_eq_true c)), List.append_nil]⟩
  · intro it it' u e
    unfold finalization.fitting_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  · intro r hr
    rw [hr, Shares.inClear, List.filter_filter, Slice.len_val, Slice.length, lc]; rfl

theorem final_decode_spec (h : SettingIs x s) (y : finalization.Shares) (hl : y.clear.val.length = s.n) (kept m : Slice U32)
    {f : ℕ → Fq} (hn : (nats kept.val).Nodup) (hk : nats kept.val ⊆ (sharesOf y).inClear s) (hm : Mixes s (sharesOf y) m.val f)
    (hd : y.decodings.val < Usize.max) : y.decode x kept m ⦃ r z => nats r.val = (sharesOf y).decode s (nats kept.val) f ∧
      ∃ d : Usize, d.val = y.decodings.val + (if nats kept.val = [] then 0 else 1) ∧ z = { y with decodings := d } ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, d1, -⟩ := h.ok.sizes
  have hP : nats kept.val ⊆ s.parties := fun i hi => (mem_inClear.1 (hk hi)).1
  have lk : kept.val.length ≤ 128 := by
    have := (hn.subperm hP).length_le
    rw [parties_length, nats_length] at this
    exact this.trans h.ok.2
  have big := usize_big
  unfold finalization.Shares.decode finalization.Shares.decode_loop Shares.decode
  step as ⟨b, hb⟩
  split
  · have c : nats kept.val = [] := by simpa [nats, *] using hb
    exact (spec_ok _).2 ⟨by rw [if_pos c]; rfl, y.decodings, by rw [if_pos c]; rfl, rfl⟩
  have c : nats kept.val ≠ [] := by simpa [nats, Bool.eq_false_iff.2 ‹_›] using hb
  rw [if_neg c, if_neg c]
  apply spec_bind (push_loop _ (fun k (v : U32) => v.val < q ∧ (v.val : Fq) = f (kept.val[k]!).val) kept.len _ rfl ?_ ?_)
  rotate_left
  · intro k it it' u hi e lu
    have lk' : k.val < kept.val.length := by simpa using hi
    obtain ⟨p1, p2⟩ := mem_upto.1 (hP (word_mem lk'))
    obtain ⟨j, ej, hj⟩ := word_place _ p1
    unfold finalization.Shares.decode_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget kept rfl lk', lift, ej, sget m hj (by have := hm.1; omega)]
    apply spec_bind (vpush u _ (by omega))
    rintro u' ⟨p1, -⟩
    exact (spec_ok _).2 ⟨_, _, ⟨hm.2.1.get _, hm.2.2 _ (hk (word_mem lk'))⟩, p1, rfl⟩
  · intro it it' u e
    unfold finalization.Shares.decode_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  rintro v ⟨v1, v2⟩
  rw [Slice.len_val, Slice.length] at v1 v2
  obtain ⟨d, ed, hd'⟩ := more y.decodings hd
  have ev : fq v.val = (nats kept.val).map f := list_ext! (by simp [v1]) fun i hi => by
    have hi' : i < kept.val.length := by simpa [v1] using hi
    rw [fq_get, (v2 i hi').2]; simp [nats, hi']
  rw [ed, bind_tc_ok]
  apply spec_bind (nearest_spec h kept v.deref x.degree hn hP (by rw [deref_val, v1])
    (by rw [deref_val]; exact red_of_get fun i hi => (v2 i (v1 ▸ hi)).1) (by have := h.degree; unfold Setting.t at d1; omega))
  rintro (_ | p) ⟨n1, n2⟩ <;> rw [deref_val, ev, h.degree] at n1 <;> rw [← n1]
  · exact (spec_ok _).2 ⟨rfl, d, hd', rfl⟩
  apply spec_bind (fitting_spec h.ok _ _ m (y := sharesOf y) (by rw [deref_val]; exact (n2 p rfl).1) (deref_val _) hl hm)
  intro r hr
  exact (spec_ok _).2 ⟨by rw [hr, deref_val]; rfl, d, hd', rfl⟩

omit [Lock] in
theorem tried_spec (y : finalization.Shares) (hy : ∀ J ∈ y.failed.val, (nats J.val).Pairwise (· < ·)) (fit : Slice U32)
    (hf : (nats fit.val).Pairwise (· < ·)) :
    y.tried fit ⦃ b => b = true ↔ ∃ J ∈ y.failed.val.map fun J => nats J.val, J ⊆ nats fit.val ⦄ := by
  unfold finalization.Shares.tried finalization.Shares.tried_loop
  let I (k : ℕ) (b : Bool) : Prop := b = true ↔ ∃ j < k, nats (y.failed.val[j]!).val ⊆ nats fit.val
  refine spec_mono (index_loop _ I (I y.failed.val.length) 0#usize y.failed.len false (by simp) (by simp [I]) ?_ ?_) ?_
  · intro k it it' b hk e h
    have lk : k.val < y.failed.val.length := by simpa using hk
    unfold finalization.Shares.tried_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, vget y.failed rfl lk]
    apply spec_bind (covers_spec fit _ hf (by rw [deref_val, getElem!_pos y.failed.val _ lk]; exact hy _ (List.getElem_mem _)))
    intro c hc
    rw [deref_val] at hc
    split
    · exact (spec_ok _).2 ⟨_, rfl, iff_of_true rfl ⟨k.val, by omega, hc.1 ‹_›⟩⟩
    · refine (spec_ok _).2 ⟨_, rfl, h.trans ⟨fun ⟨j, j1, j2⟩ => ⟨j, by omega, j2⟩, fun ⟨j, j1, j2⟩ => ⟨j, ?_, j2⟩⟩⟩
      exact lt_of_le_of_ne (by omega) fun e => ‹¬ _› (hc.2 (e ▸ j2))
  · intro it it' b e h
    unfold finalization.Shares.tried_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  · intro b h
    refine h.trans ⟨fun ⟨j, j1, j2⟩ => ⟨_, List.mem_map_of_mem (List.getElem_mem j1), by rwa [getElem!_pos y.failed.val _ j1] at j2⟩, ?_⟩
    rintro ⟨_, hJ, h2⟩
    obtain ⟨J, hJ', rfl⟩ := List.mem_map.1 hJ
    obtain ⟨j, j1, rfl⟩ := List.getElem_of_mem hJ'
    exact ⟨j, j1, by rwa [getElem!_pos y.failed.val _ j1]⟩

theorem outside_spec (hs : s.Ok) (y : finalization.Shares) (lc : y.clear.val.length = s.n) (fit : Slice U32)
    (hf : nats fit.val ⊆ s.parties) :
    y.outside fit ⦃ r => nats r.val = ((sharesOf y).inClear s).filter (· ∉ nats fit.val) ⦄ := by
  have n128 := hs.2
  have big := usize_big
  unfold finalization.Shares.outside finalization.Shares.outside_loop0 finalization.Shares.outside_loop1
  rw [clone_vec _ fun _ => rfl, bind_tc_ok]
  let I (k : ℕ) (l : alloc.vec.Vec Bool) : Prop := l.val.length = s.n ∧
    ∀ i < s.n, l.val[i]! = true ↔ y.clear.val[i]! = true ∧ i + 1 ∉ (nats fit.val).take k
  apply spec_bind (index_loop _ I (I fit.val.length) 0#usize fit.len y.clear (by simp) ⟨lc, by simp⟩ ?_ ?_)
  rotate_left
  · rintro k it it' l hk e ⟨l1, l2⟩
    have lk : k.val < fit.val.length := by simpa using hk
    obtain ⟨p1, p2⟩ := mem_upto.1 (hf (word_mem lk))
    obtain ⟨j, ej, hj⟩ := word_place _ p1
    unfold finalization.Shares.outside_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget fit rfl lk, lift, ej]
    apply spec_bind (vmut l j (by omega))
    rintro ⟨b, back⟩ ⟨-, hb⟩
    refine (spec_ok _).2 ⟨_, rfl, by simp [hb, l1], fun i hi => ?_⟩
    rw [hb, hj, get_set! _ _ _ _ (by omega), take_word lk, List.mem_append, List.mem_singleton]
    generalize (fit.val[k.val]!).val = a at *
    split
    · simp [show i + 1 = a by omega]
    · rw [l2 i hi]; simp [show i + 1 ≠ a by omega]
  · intro it it' l e h
    unfold finalization.Shares.outside_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  rintro l ⟨l1, l2⟩
  rw [List.take_of_length_le (by simp)] at l2
  refine spec_mono (sift_loop _ (fun i => l.val[i - 1]!) l.len _ ?_ ?_) ?_
  · intro i it it' u hi e hu
    have li : i.val < s.n := by simpa [l1] using hi
    obtain ⟨j, ej, hj⟩ := more i (by omega)
    unfold finalization.Shares.outside_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, vget l rfl (by omega : i.val < _), ej, Nat.add_sub_cancel]
    split
    · apply spec_bind (vpush u j (by simp at hu; omega))
      rintro u' ⟨p1, -⟩
      exact (spec_ok _).2 ⟨_, rfl, by rw [p1, nats_append, ← hj]; rfl⟩
    · exact (spec_ok _).2 ⟨_, rfl, (List.append_nil _).symm⟩
  · intro it it' u e
    unfold finalization.Shares.outside_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  · intro r hr
    rw [hr, Shares.inClear, List.filter_filter, vec_len_val, l1]
    refine List.filter_congr fun i hi => ?_
    obtain ⟨p1, p2⟩ := mem_upto.1 hi
    have := l2 (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at this
    rw [Bool.eq_iff_iff, this, Bool.and_eq_true, decide_eq_true_eq, and_comm]; rfl

end Refine.Freshet
