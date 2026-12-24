import Refine.Pingo.Proof.Rests.Sums
import Refine.Pingo.Proof.Memory
/-! # The pieces, kept by polynomial -/
noncomputable section
namespace Refine.Pingo.Rs
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo Result
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Finset

open Coin (Row)
abbrev Shorts := zeroize.Zeroizing (alloc.vec.Vec I16)
instance : Inhabited Shorts := ⟨⟨alloc.vec.Vec.new _⟩⟩
def at' (v : alloc.vec.Vec Shorts) (j k : ℕ) : ℤ := ((v.val[j]!).val.val[k]!).val
def cell (R : ramp.rests.Rests) (wide : Prop) (j k : ℕ) : ℤ := at' R.low j k + if wide then at' R.high j k * 2 ^ 16 else 0
/-- The buffers of the polynomials in js have room for n pieces. -/
def Room (R : ramp.rests.Rests) (wide : Prop) (n : ℕ) (js : ℕ → Prop) : Prop := R.low.length = 11 ∧ R.high.length = 11 ∧
  ∀ j < 11, js j → (R.low.val[j]!).val.length = 256 * n ∧ (R.high.val[j]!).val.length = if wide then 256 * n else 0

export Mem (room_spec)

theorem halves_spec (n : Usize) (hn : n.val < 2 ^ 21) (hw : Words64) (wide : Bool) : ramp.rests.halves n wide ⦃ r => ∃ lo hi, r = .Ok (lo, hi) ∧
    lo.length = 11 ∧ hi.length = 11 ∧ (∀ v ∈ lo.val, v.val.length = 256 * n.val) ∧ ∀ v ∈ hi.val, v.val.length = if wide then 256 * n.val else 0 ⦄ := by
  have big := hw.max
  simp only [ramp.rests.halves, bind_tc_ok, Dr.L_eq, Dr.K_eq, Dr.eleven]
  unfold ramp.rests.halves_loop
  refine index_loop _ (fun k (x : Bool × alloc.vec.Vec Shorts × alloc.vec.Vec Shorts) => x.1 = wide ∧ x.2.1.length = k ∧
    x.2.2.length = k ∧ (∀ v ∈ x.2.1.val, v.val.length = 256 * n.val) ∧ ∀ v ∈ x.2.2.val, v.val.length = if x.1 then 256 * n.val else 0)
    _ _ _ _ (by simp) ⟨rfl, by simp, by simp, by simp, by simp⟩ ?_ ?_
  · rintro k it it' ⟨w, lo, hi⟩ hk e ⟨h1, h2, h3, h4, h5⟩
    simp only [ramp.rests.halves_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    dsimp only at h1 h2 h3 h4 h5
    have : k.val < 11 := hk
    simp only [alloc.vec.Vec.length] at h2 h3
    step as ⟨c, hc⟩
    step with room_spec core.clone.CloneI16 _ c 0#i16 rfl as ⟨v, _, ev, hv⟩
    simp only [ev, branch_ok, bind_tc_ok]
    step as ⟨lo', hlo⟩
    have k4 : ∀ u ∈ lo'.val, u.val.length = 256 * n.val := by
      simp only [hlo, List.mem_append, List.mem_singleton]; rintro u (m | rfl); exacts [h4 u m, by simp [hv, hc]]
    split
    · next b =>
      subst b
      step as ⟨c', hc'⟩
      step with room_spec core.clone.CloneI16 _ c' 0#i16 rfl as ⟨v', _, ev', hv'⟩
      simp only [ev', branch_ok, bind_tc_ok]
      step as ⟨hi', hhi⟩
      refine ⟨(_, _, _), rfl, h1, by simp [hlo, h2], by simp [hhi, h3], k4, ?_⟩
      simp only [hhi, List.mem_append, List.mem_singleton]; rintro u (m | rfl); exacts [h5 u m, by simp [hv', hc']]
    · next b =>
      simp only [Bool.not_eq_true] at b
      subst b
      step with room_spec core.clone.CloneI16 _ 0#usize 0#i16 rfl as ⟨v', _, ev', hv'⟩
      simp only [ev', branch_ok, bind_tc_ok]
      step as ⟨hi', hhi⟩
      refine ⟨(_, _, _), rfl, h1, by simp [hlo, h2], by simp [hhi, h3], k4, ?_⟩
      simp only [hhi, List.mem_append, List.mem_singleton]; rintro u (m | rfl); exacts [h5 u m, by simp [hv']]
  · rintro it it' ⟨w, lo, hi⟩ e ⟨h1, h2, h3, h4, h5⟩
    simp only [ramp.rests.halves_loop.body, e, bind_tc_ok]
    dsimp only at h1 h2 h3 h4 h5
    exact (spec_ok _).2 ⟨_, rfl, _, _, rfl, h2, h3, h4, h1 ▸ h5⟩

theorem new_spec {d ρ g} (h : OnRow d ρ) (hg : ramp.Ramp.new d.row = ok (some g)) (i : Fin ρ.N) (p : Usize) (hp : p.val = i) (held : Slice U64)
    (hn : held.length < 2 ^ 21) (hw : Words64) (hh : ∀ x ∈ held.val, #(bits ρ.N x.val ∩ (others i).toFinset) ≤ Ramp.holders ρ - 1) :
    ramp.rests.Rests.new g p held ⦃ r => ∃ R, r = .Ok R ∧ R.sums.party = p ∧
      IsSums R.sums ρ.N (Ramp.holders ρ - 1) ((rampOf ρ).s - 1) (diff (onPiece ρ ·) · 0) (diff (onNoise ρ ·) · 0) ∧ R.scale.val = scaleOf ρ ∧
      nats R.at.val = held.val.map (fun x => pos (others i) (Ramp.holders ρ - 1) (bits ρ.N x.val)) ∧ R.outside.val.val = 0 ∧
      Room R (2 ^ 20 < (rampOf ρ).piece.1) held.length fun _ => True ⦄ := by
  have r := is_ramp h hg
  have big := hw.max
  unfold ramp.rests.Rests.new
  step with sums_spec h hg p (hp ▸ i.2) as ⟨s, sp, hs⟩
  step as ⟨y, hy⟩
  have ey : y.val = (rampOf ρ).piece.1 := by rw [← (size_at r).2, hy, getElem!_pos _ _ (by simp)]
  obtain ⟨nw, e, hnw⟩ : ∃ x, ramp.rests.NARROW = ok x ∧ x.val = 2 ^ 20 := by
    refine spec_imp_exists ?_
    unfold ramp.rests.NARROW; step as ⟨x, hx, _⟩; rw [hx]; simp [U64.size, U64.numBits]
  simp only [e, bind_tc_ok, ramp.rests.Sums.lines_of, Mem.space_eq, branch_ok, bind_assoc]
  have one : ramp.rests.Sums.lines_of_loop ⟨0#usize, held.len⟩ s held (alloc.vec.Vec.with_capacity Usize held.len) ⦃ a =>
      nats a.val = held.val.map fun x => pos (others i) (Ramp.holders ρ - 1) (bits ρ.N x.val) ⦄ := by
    unfold ramp.rests.Sums.lines_of_loop
    refine index_loop _ (fun k (a : alloc.vec.Vec Usize) => nats a.val = (held.val.take k).map fun x => pos (others i) (Ramp.holders ρ - 1) (bits ρ.N x.val))
      _ _ _ _ (by simp) (by simp [nats, alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro k it it' a hk e ha
      simp only [ramp.rests.Sums.lines_of_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      have hk : k.val < held.val.length := by simpa using hk
      have la : a.val.length = k.val := by have := congrArg List.length ha; simp [nats] at this; omega
      step as ⟨x, hx⟩
      step with line_spec hs i (by rw [sp, hp]) x s.idle hs.sizes.2.1.le (by rw [hs.sizes.2.1, hx]; exact hh _ (List.getElem_mem hk)) as ⟨o, ho⟩
      step as ⟨a', ha'⟩
      refine ⟨_, rfl, ?_⟩
      rw [ha', List.take_succ_eq_append_getElem hk, List.map_append, ← ha, ← hx]; simp [nats, ho, hs.sizes.2.1]
    · intro it it' a e ha
      simp only [ramp.rests.Sums.lines_of_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using ha⟩
  step with one as ⟨a, ha⟩
  step with halves_spec held.len hn hw (decide (y > nw)) as ⟨lo, hi, _, eh, h2, h3, h4, h5⟩
  simp only [eh, branch_ok, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.new]
  step with scale_spec h hg as ⟨D, hD⟩
  refine ⟨_, rfl, sp, hs, hD, ha, rfl, h2, h3, fun j hj _ => ?_⟩
  dsimp only
  rw [getElem!_pos lo.val _ (by simp at h2; omega), getElem!_pos hi.val _ (by simp at h3; omega), h4 _ (List.getElem_mem _), h5 _ (List.getElem_mem _)]
  simp [← ey, ← hnw]

theorem cast16 (x : I32) : (IScalar.cast .I16 x).val = x.val.bmod (2 ^ 16) := IScalar.cast_val_eq _ _
theorem widen16 (x : I16) : (IScalar.cast .I32 x).val = x.val := by
  rw [IScalar.cast_val_eq]; exact Int.bmod_eq_of_le (by show -(2 ^ 15 : ℤ) ≤ _; scalar_tac) (by show _ < (2 ^ 15 : ℤ); scalar_tac)
theorem low_loop (piece : Slice (Std.Array I32 256#usize)) (j : Usize) (hj : j.val < piece.length) (low : Slice I16) (hl : low.length = 256) :
    ramp.rests.Rests.put_loop0_loop0 ⟨0#usize, 256#usize⟩ piece j low 0#i32 ⦃ y lost => y.length = 256 ∧
      (∀ t < 256, (y.val[t]!).val = ((piece.val[j.val]!).val[t]!).val.bmod (2 ^ 16)) ∧
      ((∀ t < 256, |((piece.val[j.val]!).val[t]!).val| < 2 ^ 15) → lost.val = 0) ⦄ := by
  unfold ramp.rests.Rests.put_loop0_loop0
  refine index_loop _ (fun k (x : Slice I16 × I32) => x.1.length = 256 ∧ (∀ t < k, (x.1.val[t]!).val = ((piece.val[j.val]!).val[t]!).val.bmod (2 ^ 16)) ∧
    ((∀ t < 256, |((piece.val[j.val]!).val[t]!).val| < 2 ^ 15) → x.2.val = 0)) _ _ _ _ (by simp) ⟨hl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨y, lost⟩ hi e ⟨h1, h2, h3⟩
    simp only [ramp.rests.Rests.put_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    dsimp only at h1 h2 h3
    have : i.val < 256 := hi
    step as ⟨a, ha⟩; step as ⟨v, hv⟩; step as ⟨y', hy⟩; step as ⟨a', ha'⟩; step as ⟨v', hv'⟩; step as ⟨u, hu⟩
    have ev : v = (piece.val[j.val]!).val[i.val]! := by rw [getElem!_pos piece.val _ hj, ← ha, hv, getElem!_pos _ _ (by simpa)]
    have ev' : v' = v := by rw [hv', hv]; simp only [ha, ha']
    have eu : u = IScalar.cast .I16 v := by simp [hu, hy]
    refine ⟨(_, _), rfl, by simpa [hy] using h1, fun t ht => ?_, fun b => ?_⟩
    · by_cases et : t = i.val
      · subst et; simp only [hy, Slice.set_val_eq]
        rw [getElem!_pos _ _ (by simp at h1 ⊢; omega), List.getElem_set_self, cast16, ev]
      · simpa [hy, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm et)] using h2 t (by omega)
    · have b1 := abs_lt.1 (ev ▸ b i this)
      have : IScalar.cast .I32 u = v' := by
        rw [IScalar.eq_equiv, widen16, eu, cast16, ev']; exact Int.bmod_eq_of_le (by omega) (by omega)
      rw [this, (Sq.zero_or (h3 b) _).1]
      show (v'.bv ^^^ v'.bv).toInt = 0; simp
  · rintro it it' ⟨y, lost⟩ e q
    simp only [ramp.rests.Rests.put_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, q⟩

theorem high_loop (v : alloc.vec.Vec Shorts) (m : Usize) (piece : Slice (Std.Array I32 256#usize)) (j : Usize) (hj : j.val < piece.length) (jv : j.val < v.length)
    (low : Slice I16) (hl : low.length = 256) (n : ℕ) (hm : m.val < n) (hn : n < 2 ^ 21) (hw : Words64) (lv : (v.val[j.val]!).val.length = 256 * n)
    (hb : ∀ t < 256, |((piece.val[j.val]!).val[t]!).val| < 2 ^ 20) (h : ∀ t < 256, (low.val[t]!).val = ((piece.val[j.val]!).val[t]!).val.bmod (2 ^ 16)) :
    ramp.rests.Rests.put_loop0_loop1 ⟨0#usize, 256#usize⟩ v m piece j low ⦃ y => ∃ u : Shorts, y.val = v.val.set j.val u ∧ u.val.length = 256 * n ∧
      ∀ k, if 256 * m.val ≤ k ∧ k < 256 * m.val + 256 then (low.val[k - 256 * m.val]!).val + (u.val.val[k]!).val * 2 ^ 16 =
        ((piece.val[j.val]!).val[k - 256 * m.val]!).val else u.val.val[k]! = (v.val[j.val]!).val.val[k]! ⦄ := by
  have big := hw.max
  unfold ramp.rests.Rests.put_loop0_loop1
  refine index_loop _ (fun c (y : alloc.vec.Vec Shorts) => ∃ u : Shorts, y.val = v.val.set j.val u ∧ u.val.length = 256 * n ∧
      ∀ k, if 256 * m.val ≤ k ∧ k < 256 * m.val + c then (low.val[k - 256 * m.val]!).val + (u.val.val[k]!).val * 2 ^ 16 =
        ((piece.val[j.val]!).val[k - 256 * m.val]!).val else u.val.val[k]! = (v.val[j.val]!).val.val[k]!) _ _ _ _ (by simp)
    ⟨v.val[j.val]!, by simp [jv], lv, fun k => by rw [if_neg (by simp)]⟩ ?_ ?_
  · rintro i it it' y hi e ⟨u, h1, h2, h3⟩
    simp only [ramp.rests.Rests.put_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    have : i.val < 256 := hi
    have ly : j.val < y.val.length := by simpa [h1] using jv
    simp only [alloc.vec.Vec.length] at h2
    step as ⟨a, ha⟩; step as ⟨x, hx⟩; step as ⟨w, hw'⟩; step as ⟨q, hq, _⟩; step as ⟨u', back, hu, hback⟩
    have eu : u' = u := by rw [hu]; simp only [h1, List.getElem_set_self]
    subst eu
    step as ⟨o, ho⟩; step as ⟨o', ho'⟩; step as ⟨_, back', _, hback'⟩
    have ex : x = (piece.val[j.val]!).val[i.val]! := by rw [getElem!_pos piece.val _ hj, ← ha, hx, getElem!_pos _ _ (by simpa)]
    have ew : w = low.val[i.val]! := by rw [hw', getElem!_pos _ _ (by simp at hl; omega)]
    refine ⟨_, rfl, ⟨u'.val.set o' (IScalar.cast .I16 q)⟩, by simp [hback, hback', h1], by simpa using h2, fun k => ?_⟩
    by_cases ek : k = o'.val
    · rw [if_pos (by omega), ek, show o'.val - 256 * m.val = i.val by omega, ← ex, ← ew]
      simp only [alloc.vec.Vec.set_val_eq]
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, cast16, hq, core.num.I32.wrapping_sub_val_eq, widen16]
      have b1 := abs_lt.1 (ex ▸ hb i this); have b2 := h i this
      rw [← ex, ← ew] at b2
      simp only [Int.bmod_def, Int.shiftRight_eq_div_pow, IScalar.size, IScalarTy.numBits] at b2 ⊢
      omega
    · have := h3 k
      simp only [alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ek)] at this ⊢
      simpa only [show k < 256 * m.val + (i.val + 1) ↔ k < 256 * m.val + i.val by omega] using this
  · rintro it it' y e q
    simp only [ramp.rests.Rests.put_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, q⟩

theorem put_spec (hw : Words64) (R : ramp.rests.Rests) (wide : Prop) (n : ℕ) (hn : n < 2 ^ 21) (hr : Room R wide n fun _ => True) (m : Usize) (hm : m.val < n)
    (piece : Slice (Std.Array I32 256#usize)) (lp : piece.length = 11) (ho : R.outside.val.val = 0)
    (hb : ∀ j < 11, ∀ t < 256, |((piece.val[j]!).val[t]!).val| < 2 ^ 20 ∧ (¬ wide → |((piece.val[j]!).val[t]!).val| < 2 ^ 15)) :
    ramp.rests.Rests.put R m piece ⦃ R' => R'.sums = R.sums ∧ R'.scale = R.scale ∧ R'.at = R.at ∧ R'.outside.val.val = 0 ∧ Room R' wide n (fun _ => True) ∧
      ∀ j < 11, ∀ k, cell R' wide j k = if 256 * m.val ≤ k ∧ k < 256 * m.val + 256 then ((piece.val[j]!).val[k - 256 * m.val]!).val else cell R wide j k ⦄ := by
  have big := hw.max
  simp only [ramp.rests.Rests.put, Dr.L_eq, Dr.K_eq, Dr.eleven, bind_tc_ok]
  unfold ramp.rests.Rests.put_loop0
  refine index_loop _ (fun c (R' : ramp.rests.Rests) => R'.sums = R.sums ∧ R'.scale = R.scale ∧ R'.at = R.at ∧ R'.outside.val.val = 0 ∧
    Room R' wide n (fun _ => True) ∧ ∀ j < 11, ∀ k, cell R' wide j k =
      if j < c ∧ 256 * m.val ≤ k ∧ k < 256 * m.val + 256 then ((piece.val[j]!).val[k - 256 * m.val]!).val else cell R wide j k) _ _ _ _ (by simp)
    ⟨rfl, rfl, rfl, ho, hr, by simp⟩ ?_ ?_
  · rintro j it it' S hj e ⟨h1, h2, h3, h4, ⟨l1, l2, l3⟩, h5⟩
    simp only [ramp.rests.Rests.put_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.is_empty]
    have hj : j.val < 11 := hj
    obtain ⟨r1, r2⟩ := l3 j hj trivial
    simp only [alloc.vec.Vec.length] at l1 l2
    step as ⟨u, back, hu, hback⟩
    have eu : u = S.low.val[j.val]! := by rw [hu, getElem!_pos _ _ (by omega)]
    rw [← eu] at r1
    step as ⟨a, ha⟩; step as ⟨a', ha'⟩; step as ⟨b, hb'⟩
    simp only [alloc.vec.Vec.index_mut, bind_assoc]
    refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ u.val.slice (by scalar_tac) (by show b.val ≤ u.val.length; omega)) ?_
    rintro ⟨low, bk⟩ ⟨-, c2, c3⟩
    simp only [uncurry_apply_pair, pure, bind_tc_ok]
    step with low_loop piece j (by omega) low (by simp only [c2]; omega) as ⟨y, lost, y1, y2, y3⟩
    step as ⟨w, hw'⟩
    have ew : w = S.high.val[j.val]! := by rw [hw', getElem!_pos _ _ (by omega)]
    rw [← ew] at r2
    have lowv : (bk y).val = u.val.val.setSlice! a.val y.val := by rw [c3, Slice.setSlice!_val]; rfl
    have lowc (j' k : ℕ) : at' (back ⟨⟨bk y⟩⟩) j' k =
        if j' = j.val ∧ 256 * m.val ≤ k ∧ k < 256 * m.val + 256 then (y.val[k - 256 * m.val]!).val else at' S.low j' k := by
      simp only [at', hback, alloc.vec.Vec.set_val_eq]
      by_cases ej : j' = j.val
      · rw [ej, getElem!_pos (S.low.val.set _ _) _ (by simp; omega), List.getElem_set_self, ← eu]
        show ((bk y).val[k]!).val = _
        simp only [alloc.vec.Vec.length, Slice.length] at r1 y1
        rw [lowv]; split
        · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), ha]
        · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega)]
      · simp [ej, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ej)]
    have lowr : (back ⟨⟨bk y⟩⟩).length = 11 ∧ ∀ j' < 11, ((back ⟨⟨bk y⟩⟩).val[j']!).val.length = 256 * n := by
      refine ⟨by simpa [hback] using l1, fun j' hj' => ?_⟩
      simp only [hback, alloc.vec.Vec.set_val_eq]
      by_cases ej : j' = j.val
      · rw [ej, getElem!_pos (S.low.val.set _ _) _ (by simp; omega), List.getElem_set_self]
        show (bk y).val.length = _
        rw [lowv]; simpa using r1
      · simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ej)] using (l3 j' hj' trivial).1
    split
    · next c =>
      have nw : ¬ wide := fun x => by rw [if_pos x] at r2; simp at c r2; rw [c] at r2; simp at r2; omega
      have l0 := y3 fun t ht => (hb j hj t ht).2 nw
      have e0 : lost = 0#i32 := by rw [IScalar.eq_equiv, l0]; rfl
      simp only [core.num.I32.wrapping_neg, bind_tc_ok, e0]
      refine (spec_ok _).2 ⟨_, rfl, h1, h2, h3, by rw [(Sq.zero_or h4 _).1]; rfl, ⟨lowr.1, l2, fun j' hj' _ => ⟨lowr.2 j' hj', (l3 j' hj' trivial).2⟩⟩,
        fun j' hj' k => ?_⟩
      have := h5 j' hj' k
      simp only [cell, if_neg nw, add_zero, lowc] at this ⊢
      by_cases ej : j' = j.val
      · subst ej
        split
        · next x =>
          have := abs_lt.1 ((hb j hj (k - 256 * m.val) (by omega)).2 nw)
          rw [if_pos ⟨by omega, x.2⟩, y2 _ (by omega)]; exact Int.bmod_eq_of_le (by omega) (by omega)
        · rw [this, if_neg (by omega), if_neg (by omega)]
      · rw [if_neg (by omega), this]; simp only [show j' < j.val + 1 ↔ j' < j.val by omega]
    · next c =>
      have wd : wide := by_contra fun x => c (by rw [if_neg x] at r2; simpa using r2)
      rw [if_pos wd] at r2
      step with high_loop S.high m piece j (by omega) (by simpa [l2] using hj) y y1 n hm hn hw (ew ▸ r2) (fun t ht => (hb j hj t ht).1) y2 as ⟨u', v, v1, v2, v3⟩
      have hic (j' : ℕ) : v.val[j']! = if j' = j.val then u' else S.high.val[j']! := by
        rw [v1]; split
        · next x => rw [x, getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
        · next x => simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm x)]
      refine ⟨_, rfl, h1, h2, h3, h4, ⟨lowr.1, by simpa [v1] using l2, fun j' hj' _ => ⟨lowr.2 j' hj', ?_⟩⟩, fun j' hj' k => ?_⟩
      · dsimp only; rw [hic, if_pos wd]; split
        · exact v2
        · simpa only [if_pos wd] using (l3 j' hj' trivial).2
      · have := h5 j' hj' k
        have q := v3 k
        simp only [cell, if_pos wd, lowc] at this ⊢
        simp only [at', hic] at this ⊢
        by_cases ej : j' = j.val
        · subst ej
          simp only [true_and, if_true, lt_self_iff_false, false_and, if_false, Nat.lt_succ_self] at this ⊢
          split
          · next x => rwa [if_pos x] at q
          · next x => rw [if_neg x] at q; rw [q, this]
        · rw [if_neg (by omega), if_neg ej, this]; simp only [show j' < j.val + 1 ↔ j' < j.val by omega]
  · rintro it it' S e ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [ramp.rests.Rests.put_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3, h4, h5, fun j hj k => by simpa [hj] using h6 j hj k⟩

end Refine.Pingo.Rs
