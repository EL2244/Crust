import Refine.PingoHelped.Proof.Dealt.Provers
import Refine.PingoHelped.Proof.Dealt.Small
/-! # The point of a checker on a link -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open Rust.Scalar Finset ControlFlow
namespace Pr

theorem take_get {α : Type} [Inhabited α] (l : List α) {n i : ℕ} (h : i < n) : (l.take n)[i]! = l[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt h]
theorem cut_spec (v : alloc.vec.Vec U8) (a b : Usize) (n : ℕ) (h : b.val = a.val + n) (l : b.val ≤ v.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v { start := a, «end» := b } ⦃ r =>
      bytes r.val = ((bytes v.val).drop a.val).take n ∧ r.length = n ⦄ := by
  step as ⟨r, hr, lr⟩
  exact ⟨by rw [hr, List.slice, bytes_take, bytes_drop, h, Nat.add_sub_cancel_left], by omega⟩
theorem to_spec {α : Type} (s : Slice α) (i : Usize) (h : i.val ≤ s.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) s { «end» := i } ⦃ r => r.val = s.val.take i.val ⦄ := by
  step as ⟨r, hr, _⟩
  simpa [List.slice] using hr

variable (hw : Words64)
include hw
theorem less_halves (hv : Slice fp.Fp) {H} (hh : AreFp hv.val H) (w t : Usize) (bw : w.val ≤ 20) (ht : t.val < 160) (l : H.length = 160 * w.val) {g x} (hg : IsFp g x) :
    link.Body.gaps_loop0_loop0 ⟨0#usize, w⟩ hv w t g ⦃ r => IsFp r (x - ∑ u ∈ range w.val, 2 ^ (u + 1) * H[t.val * w.val + u]!) ⦄ := by
  unfold link.Body.gaps_loop0_loop0
  have := hw.max
  have lh := hh.length
  have b : t.val * w.val + w.val ≤ 160 * w.val := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
  refine index_loop _ (fun k r => IsFp r (x - ∑ u ∈ range k, 2 ^ (u + 1) * H[t.val * w.val + u]!)) _ _ _ _ (by simp) (by simpa using hg) ?_ ?_
  · intro u it it' r hu e h
    simp only [link.Body.gaps_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha, _⟩
    have va : a.val = 2 ^ (u.val + 1) := by
      have : 2 ^ u.val ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [ha, Nat.shiftLeft_eq, pow_succ']; exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega)
    step with small_spec a as ⟨c, hc⟩
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step with Pt.slice_get hh j (t.val * w.val + u.val) (by omega) (by omega) as ⟨y, hy⟩
    step with mul_spec hc hy as ⟨z, hz⟩
    step with sub_spec h hz as ⟨o, ho⟩
    exact ⟨_, rfl, Pt.IsFp.eq ho (by rw [sum_range_succ, va]; push_cast; ring)⟩
  · intro it it' r e h
    simp only [link.Body.gaps_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

variable {S st m b y} (hm : m < 2 ^ 20) (hS : IsLink S st) (hb : IsLinkBody m b y)
include hm hS hb
theorem odd_spec (tw hv : Slice fp.Fp) {T H} (ht : AreFp tw.val T) (lt : T.length = m + 160) (hh : AreFp hv.val H) (l : H.length = 160 * width m) :
    link.Body.gaps b st tw hv ⦃ r => AreFp r.val.val ((List.range 160).map fun t => T[m + t]! + ∑ s ∈ picked S.tr S.party m t, T[s]! -
      (if parity y t then 1 else 0) - ∑ u ∈ range (width m), 2 ^ (u + 1) * H[t * width m + u]!) ⦄ := by
  obtain rfl := hb.1
  obtain ⟨s1, -, -, -, -, b1, -⟩ := Pt.link_sizes hw b.m hm
  have n := tests_count
  have := hw.max
  have l1 := ht.length
  unfold link.Body.gaps link.Body.gaps_loop0
  step with s1 as ⟨w, ew⟩
  step with Pt.tests_new st.tr st.party b.m as ⟨ts, h0⟩
  rw [hS.1, hS.2.1] at h0
  step as ⟨row, hrow⟩
  refine spec_bind (to_spec tw b.m (by simp only [Slice.length]; omega)) fun s es => ?_
  step with Pt.halves_new (show AreFp s.val (T.take b.m.val) by rw [es]; exact ht.take _) as ⟨hs, eh⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  rw [← ew] at l ⊢
  refine index_loop _ (fun k (r : link.Tests × alloc.vec.Vec I32 × Kept) => Pt.Tested r.1 S.tr S.party b.m.val k ∧ r.2.1.length = b.m.val ∧
    AreFp r.2.2.val.val ((List.range k).map fun t => T[b.m.val + t]! + ∑ s ∈ picked S.tr S.party b.m.val t, T[s]! - (if parity y t then 1 else 0) -
      ∑ u ∈ range w.val, 2 ^ (u + 1) * H[t * w.val + u]!)) _ _ _ _ (by simp) ⟨h0, by simp [hrow], .nil⟩ ?_ ?_
  · rintro t it it' ⟨ts, row, o⟩ hk e ⟨g1, g2, g3⟩
    rw [n] at hk
    dsimp only at g1 g2 g3
    obtain ⟨s0, back, e0, e1, e2⟩ := mut_vec row
    simp only [link.Body.gaps_loop0.body, e, bind_tc_ok, uncurry_apply_pair, Std.lift, e0, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with Pt.tests_row g1 s0 (by simpa [e1] using g2) as ⟨ts', r, k1, k2⟩
    have lr : r.val.length = b.m.val := by simpa [ints] using congrArg List.length k2
    have er : ints (back r).deref.val = ints r.val := by rw [deref_val, e2]
    step as ⟨i, hi⟩
    step with Pt.slice_get ht i (b.m.val + t.val) hi (by omega) as ⟨a, ha⟩
    step with Pt.halves_sum hw eh (back r).deref (by simp [e2, lr]; omega) (by simp; omega) (by
      rw [er, k2]; intro v hv; obtain ⟨s, -, rfl⟩ := List.mem_map.1 hv; split <;> norm_num) as ⟨c, hc⟩
    have vc : dot (ints (back r).deref.val) (T.take b.m.val) = ∑ s ∈ picked S.tr S.party b.m.val t.val, T[s]! := by
      have lT : (T.take b.m.val).length = b.m.val := by simp; omega
      rw [er, k2, Pt.dot_sum _ _ (by simp; omega), lT, show picked S.tr S.party b.m.val t.val =
        (range b.m.val).filter (· ∈ picked S.tr S.party b.m.val t.val) by ext s; simp [picked], sum_filter]
      refine sum_congr rfl fun s hs => ?_
      have hs := mem_range.1 hs
      rw [take_get _ hs, getElem!_pos (List.map _ _) _ (by simpa using hs), List.getElem_map, List.getElem_range]
      simp only [mem_filter, mem_range, hs, true_and]
      split <;> simp
    rw [vc] at hc
    step with add_spec ha hc as ⟨d, hd⟩
    step with Gf.parity_spec hb t hk as ⟨q, hq⟩
    step with small_spec (UScalar.cast .U64 q) as ⟨u, hu⟩
    rw [show (UScalar.cast .U64 q).val = q.val by simp, hq, show (((parity y t.val).toNat : ℕ) : Fp) = if parity y t.val then 1 else 0 by
      cases parity y t.val <;> simp] at hu
    step with sub_spec hd hu as ⟨g, hg⟩
    step with less_halves hw hv hh w t (by omega) hk l hg as ⟨z, hz⟩
    step with Pt.vec_push g3 hz (by simp; omega) as ⟨o', ho⟩
    exact ⟨_, rfl, k1, by simpa [e2] using lr, by rw [List.range_succ, List.map_append]; exact ho⟩
  · rintro it it' ⟨ts, row, o⟩ e ⟨-, -, g⟩
    simp only [link.Body.gaps_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, n ▸ g⟩

set_option maxHeartbeats 1600000 in
theorem link_point (μ κ tw : Slice fp.Fp) {u k t} (hu : AreFp μ.val u) (hk : AreFp κ.val k) (ht : AreFp tw.val t) (lk : k.length = 128)
    (lu : u.length = sharings m) (lt : t.length = m + 160) : Runs (link.point st b μ κ tw) (linkPoint S m y u k t) IsK := by
  have odd := @odd_spec hw S st m b y hm hS hb
  obtain ⟨rfl, e1, e2, e3, e4, e5⟩ := hb
  obtain ⟨f1, f2, f3, f4, -⟩ := body_facts e5
  obtain ⟨-, s2, s3, s4, s5, b1, b2, b3⟩ := Pt.link_sizes hw b.m hm
  have n := tests_count; have r := rows_count; have y10 := bytes_val
  have := hw.max
  have su : sharings b.m.val = entries b.m.val + 3 * (2 * levels b.m.val + 1) := rfl
  have eu : entries b.m.val = 160 * width b.m.val + 96 := rfl
  have tu : tested b.m.val = b.m.val + 160 + 160 * width b.m.val := rfl
  have l1 := e2.length; have l2 := hu.length
  have lb : b.bytes.length = y.bytes.length := by rw [← e1, bytes_length]
  replace f1 : y.bytes.length = 20 + 10 * entries b.m.val + 312 + 30 * (2 * levels b.m.val + 1) := f1
  unfold link.point linkPoint link.Body.points link.Body.impl.sums link.Body.fold
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, bind_assoc, uncurry_apply_pair]
  refine Runs.step (spec_mono s4 fun c hc => Runs.step ?_)
  step as ⟨a, ha⟩
  have pts : link.Body.points_loop ⟨0#usize, c⟩ b.masked μ ⟨alloc.vec.Vec.with_capacity fp.Fp c⟩ ⦃ x => AreFp x.val.val (List.zipWith (· + ·) y.masked u) ⦄ := by
    unfold link.Body.points_loop
    refine spec_mono (push_loop _ (fun i => y.masked[i]! + u[i]!) c _ [] .nil ?_ ?_) fun x h => ?_
    · intro i it it' x w hi e hx lw
      simp only [link.Body.points_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      step with Pt.vec_get e2 i _ rfl (by omega) as ⟨p, hp⟩
      step with Pt.slice_get hu i _ rfl (by omega) as ⟨q, hq⟩
      step with add_spec hp hq as ⟨s, hs⟩
      step with Pt.vec_push hx hs (by simp at lw; omega) as ⟨o, ho⟩
      exact ⟨_, rfl, ho⟩
    · intro it it' x e
      simp only [link.Body.points_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    · rwa [List.nil_append, show (List.range c.val).map _ = List.zipWith (· + ·) y.masked u from List.ext_getElem (by simp; omega) fun i h1 h2 => by
        simp at h1 h2; simp [h2]] at h
  refine Runs.step (spec_mono pts fun x hx => ?_)
  have lX : (List.zipWith (· + ·) y.masked u).length = entries b.m.val := by simp; omega
  generalize List.zipWith (· + ·) y.masked u = X at hx lX ⊢
  have lx := hx.length
  refine Runs.step ?_
  step as ⟨i1, k1⟩
  refine Runs.step ?_
  step as ⟨i2, k2⟩
  refine Runs.step ?_
  have := k2; rw [y10] at this
  step as ⟨i3, k3⟩
  refine Runs.step ?_
  step as ⟨i4, k4⟩
  refine Runs.step ?_
  step as ⟨i5, k5⟩
  rw [y10] at k2 k4
  refine Runs.step ?_
  step as ⟨p1, q1, _⟩
  have v1 : bytes p1.val = y.bytes.take 20 := by rw [q1, List.slice, List.drop_zero, bytes_take, e1, show a.val - 0 = 20 by omega]
  refine Runs.step (spec_mono (cut_spec b.bytes a i3 (10 * (160 * width b.m.val)) (by omega) (by omega)) fun p2 ⟨v2, w2⟩ => ?_)
  refine Runs.step (spec_mono (Pt.link_opening_spec hS p1 p2 (by simp only [Short, Slice.length]; rw [← bytes_length, v1]; simp) (by simp only [Short]; omega))
    fun fixed hf => ?_)
  refine Runs.step (spec_mono (cut_spec b.bytes i3 i5 960 (by omega) (by omega)) fun p3 ⟨v3, w3⟩ => Runs.step ?_)
  step as ⟨i6, k6⟩
  refine Runs.step ?_
  step as ⟨p4, v4, _⟩
  rw [v1, v2, e1, show a.val = 20 by omega] at hf
  have := Pt.gaps_runs hw hf p3 (by omega) b.sums.deref hk (show AreFp p4.val (X.drop (160 * width b.m.val)) by
    rw [v4, show i6.val = 160 * width b.m.val by omega]; exact hx.drop _) (by omega) (by simp; omega) (by simpa [ints, ← e3] using f3.ge)
  rw [v3, e1, deref_val, e3, show i3.val = 20 + 10 * (160 * width b.m.val) by omega] at this
  refine Runs.bind this ?_
  rintro ⟨h, gs⟩ g - ⟨j1, j2, j3⟩
  simp only [uncurry_apply_pair, bind_tc_ok]
  refine Runs.step ?_
  step as ⟨a1, ha1⟩
  refine Runs.step (spec_mono s4 fun c1 hc1 => Runs.step ?_)
  step as ⟨a2, ha2⟩
  rw [y10] at ha2
  refine Runs.step ?_
  step as ⟨a3, ha3⟩
  refine Runs.step (spec_mono (scale_len_spec link_scale) fun a4 (ha4 : a4.val = 312) => Runs.step ?_)
  step as ⟨a5, ha5⟩
  refine Runs.step (spec_mono (cut_spec b.bytes a3 a5 312 (by omega) (by omega)) fun p5 ⟨v5, w5⟩ => ?_)
  have := Pt.link_weights hw b.m hm h p5 (by simp only [Short]; omega)
  rw [v5, e1, show bytes h.val = g.1 from j1, show a3.val = 20 + 10 * entries b.m.val by omega] at this
  refine Runs.bind this ?_
  rintro ⟨h1, bs⟩ γ - ⟨m1, m2, m3⟩
  simp only [uncurry_apply_pair]
  have lxd : x.val.deref.len.val = entries b.m.val := by simp; omega
  have lγ := m2.length_eq
  refine Runs.step ?_
  step as ⟨d1, n1⟩
  refine Runs.step (spec_mono (to_spec x.val.deref d1 (by simp; omega)) fun hv ev => ?_)
  have hH : AreFp hv.val (X.take (160 * width b.m.val)) := by rw [ev, deref_val, show d1.val = 160 * width b.m.val by omega]; exact hx.take _
  have lH : (X.take (160 * width b.m.val)).length = 160 * width b.m.val := by simp; omega
  refine Runs.step (spec_mono s5 fun d2 n2 => Runs.step ?_)
  step as ⟨d3, n3⟩
  refine Runs.step (spec_mono (Pt.kat hw hu d3 (sharings b.m.val - 3) (by omega) (by omega)) fun e he => ?_)
  have hγ : AreK bs.deref.val γ.2 := (deref_val bs).symm ▸ m2
  refine Runs.step (spec_mono (Pt.link_claim_spec hw b.m hm hγ ht hH he (by omega) (by omega)) fun c0 q0 => ?_)
  refine Runs.step (spec_mono s2 fun d4 n4 => Runs.step (spec_mono (from_spec bs.deref d4 (by simp at lγ ⊢; omega)) fun γ1 u1 => ?_))
  refine Runs.step (spec_mono (odd tw hv ht lt hH lH) fun z hz => ?_)
  refine Runs.step (spec_mono (Pt.less_spec hw q0 (show AreK γ1.val (γ.2.drop (tested b.m.val)) by rw [u1, n4]; exact List.forall₂_drop _ hγ)
    ((deref_val z.val).symm ▸ hz : AreFp z.val.deref.val _) (by simp; omega)) fun c1 q1 => ?_)
  refine Runs.step (spec_mono s2 fun d5 n5 => Runs.step ?_)
  step as ⟨d6, n6⟩
  refine Runs.step (spec_mono (from_spec bs.deref d6 (by simp at lγ ⊢; omega)) fun γ2 u2 => ?_)
  refine Runs.step (spec_mono (Pt.less_spec hw q1 (show AreK γ2.val (γ.2.drop (tested b.m.val + 160)) by
    rw [u2, show d6.val = tested b.m.val + 160 by omega]; exact List.forall₂_drop _ hγ) ((deref_val gs.val).symm ▸ j2 : AreFp gs.val.deref.val g.2)
    (by simp; omega)) fun c2 q2 => ?_)
  refine Runs.step (spec_mono s3 fun d7 n7 => Runs.step (spec_mono s4 fun d8 n8 => ?_))
  refine Runs.step (spec_mono (from_spec μ d8 (by simp only [Slice.length]; omega)) fun μ' u3 => ?_)
  have same : ∀ i ∈ List.range 160, ∑ v ∈ range (width b.m.val), 2 ^ (v + 1) * (X.take (160 * width b.m.val))[i * width b.m.val + v]! =
      ∑ v ∈ range (width b.m.val), 2 ^ (v + 1) * X[i * width b.m.val + v]! := fun i hi => sum_congr rfl fun v hv => by
    have : (i + 1) * width b.m.val ≤ 160 * width b.m.val := Nat.mul_le_mul_right _ (List.mem_range.1 hi)
    rw [take_get _ (by have := mem_range.1 hv; rw [Nat.succ_mul] at *; omega)]
  rw [List.map_congr_left fun i hi => by rw [same i hi]] at q2
  rw [← n7, ← show bytes h1.val = γ.1 from m1]
  exact (folds' hw _ _ named_fold.2 d7 c2 _ h1 μ' (u.drop (entries b.m.val)) (by omega) q2 (by rw [u3, n8]; exact hu.drop _) (by simp; omega)
    (by simp [Claim.less, linkClaim, Claim.on, bitPlaces]; rw [n7]; omega) (by simp [Claim.less, linkClaim, Claim.on, bitPlaces]; rw [n7]; omega)).2
    b.folding.deref y.folding _ _ _ ((deref_val b.folding).symm ▸ e4) (by omega) rfl

end Pr
end Refine.PingoHelped.Dealt
