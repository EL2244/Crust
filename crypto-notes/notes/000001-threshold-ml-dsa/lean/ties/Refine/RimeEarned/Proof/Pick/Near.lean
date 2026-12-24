import Refine.RimeEarned.Proof.Pick.Base
import Refine.RimeEarned.Proof.Math.Near
/-! # The places that may move, and the moved high bits -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Choice
open Basics ControlFlow Picks
theorem largest_spec (keys : Slice U32) (h : 1 ≤ keys.val.length) : pick.largest keys ⦃ r => r.val < keys.val.length ∧
    (∀ j < keys.val.length, (keys.val[j]!).val ≤ (keys.val[r.val]!).val) ∧ ∀ j < r.val, (keys.val[j]!).val < (keys.val[r.val]!).val ⦄ := by
  unfold pick.largest pick.largest_loop
  refine index_loop _ (fun k (r : Usize) => r.val < k ∧ (∀ j < k, (keys.val[j]!).val ≤ (keys.val[r.val]!).val) ∧
    ∀ j < r.val, (keys.val[j]!).val < (keys.val[r.val]!).val) _ _ _ _ (by simpa using h) ⟨by simp, by simp, by simp⟩ ?_ ?_
  · rintro i it it' b hi e ⟨h1, h2, h3⟩
    have hi : i.val < keys.val.length := by simpa using hi
    simp only [pick.largest_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_index keys i hi) fun y ey => spec_bind (slice_index keys b (by omega)) fun z ez => ?_
    split
    · next c =>
      have c : z.val < y.val := c
      rw [ey, ez] at c
      refine (spec_ok _).2 ⟨_, rfl, by omega, fun j hj => ?_, fun j hj => (h2 j hj).trans_lt c⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with d | rfl
      exacts [(h2 j d).trans c.le, le_rfl]
    · next c =>
      have c : ¬ z.val < y.val := c
      rw [ey, ez] at c
      refine (spec_ok _).2 ⟨_, rfl, by omega, fun j hj => ?_, h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with d | rfl
      exacts [h2 j d, not_lt.1 c]
  · rintro it it' b e h
    simp only [pick.largest_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem keys_spec {u I} (hρ : ρ.Sizes) (hu : IsPlaces ρ u I) (v : Slice I32) {X} (hv : IsCentred ρ v.val X) (keys : alloc.vec.Vec U32)
    (hk : keys.val = []) : pick.near_loop0 ⟨0#usize, u.at.len⟩ v u.m u.at keys
      ⦃ r => r.val.length = ρ.nR ∧ ∀ j < ρ.nR, (r.val[j]!).val = key X I [] j ⦄ := by
  have big := @usize_big
  have ul := hu.length
  have zR := hρ.nR
  unfold pick.near_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => r.val.length = k ∧ ∀ j < k, (r.val[j]!).val = key X I [] j) _ _ _ _ (by simp)
    ⟨by simp [hk], by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < ρ.nR := by simpa [ul] using hi
    simp only [pick.near_loop0.body, e, bind_tc_ok]
    refine spec_bind (places_place_spec hρ hu i hi) fun p ⟨e1, _, e2⟩ => ?_
    refine spec_bind (slice_index v p (by rw [hv.1]; exact e2)) fun y ey => ?_
    obtain ⟨e3, e4⟩ := hv.2 _ e2
    rw [← ey] at e3
    rw [abs_le] at e4
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    simp only [core.num.I32.unsigned_abs, bind_tc_ok]
    have ec := u32_mk_val b.val.natAbs (by omega)
    step as ⟨r', er⟩
    refine ⟨_, rfl, by rw [er]; simp [h1], fun j hj => ?_⟩
    rw [er, get_concat]
    split
    · next d => rw [d, h1, key, if_neg (by simp), ← e1, ← e3, ec, eb, ea]
    · exact h2 j (by omega)
  · rintro it it' r e h
    simp only [pick.near_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [ul] using h⟩
theorem near_spec {u I} (hρ : ρ.Sizes) (hu : IsPlaces ρ u I) (v : Slice I32) {X} (hv : IsCentred ρ v.val X) :
    pick.near v u ⦃ (IsNear ρ · (Group.near X I)) ⦄ := by
  have n16 := near_val
  have zR := hρ.nR
  obtain ⟨nd, sc⟩ := places_scored hρ hu
  have Il := hu.2.2.1
  unfold pick.near
  refine spec_bind (keys_spec hρ hu v hv _ rfl) fun keys hk => ?_
  unfold pick.near_loop1
  refine index_loop _ (fun k (s : alloc.vec.Vec U32 × Array Usize 16#usize) => let l := nearTo X I k
    (s.1.val.length = ρ.nR ∧ ∀ j < ρ.nR, (s.1.val[j]!).val = key X I l j) ∧
      (∀ i < k, (s.2.val[i]!).val = l[i]! ∧ l[i]! < ρ.nP) ∧ l.length = k ∧ l.Nodup) _ _ _ _ (by simp) ⟨hk, by simp, rfl, List.nodup_nil⟩ ?_ ?_
  · rintro a it it' ⟨ks, out⟩ ha e ⟨⟨h1, h2⟩, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    have ha : a.val < 16 := n16 ▸ ha
    simp only [pick.near_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
    refine spec_bind (largest_spec _ (by rw [deref_val]; omega)) fun r ⟨r1, r2, r3⟩ => ?_
    rw [deref_val] at r1 r2 r3
    rw [h1] at r1 r2
    obtain ⟨g1, g2⟩ := nearTo_succ (x := X) hu.2.2.2.1 (k := a.val) (r := r.val) (by omega) (by omega)
      (fun j hj => by rw [← h2 j (by omega), ← h2 _ r1]; exact r2 j (by omega))
      (fun j hj => by rw [← h2 j (by omega), ← h2 _ r1]; exact r3 j hj)
    refine spec_bind (places_place_spec hρ hu r r1) fun p ⟨e1, _, e2⟩ => ?_
    step as ⟨out', eo⟩
    refine spec_bind (vec_mut ks r (by omega)) fun ⟨_, back⟩ ⟨_, hback⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    dsimp only
    rw [g2, hback, eo, Array.set_val_eq]
    refine ⟨by simpa using h1, fun j hj => ?_, fun i hi => ?_, by simp [h4], ?_⟩
    · rw [get_set _ _ _ _ (by omega), key_concat nd _ (by omega) (by omega)]
      split
      exacts [rfl, h2 j hj]
    · rw [get_set _ _ _ _ (by simpa using ha), get_concat, h4]
      split
      exacts [⟨e1, e1 ▸ e2⟩, h3 i (by omega)]
    · exact List.nodup_append.2 ⟨h5, List.nodup_singleton _, fun y hy z hz c => g1 (List.mem_singleton.1 hz ▸ c ▸ hy)⟩
  · rintro it it' ⟨ks, out⟩ e ⟨-, h⟩
    simp only [pick.near_loop1.body, e, bind_tc_ok]
    rw [n16] at h
    exact (spec_ok _).2 ⟨_, rfl, near_eq X I ▸ h⟩
theorem moved_spec (w : Slice U8) (v : Slice I32) {W X N} (hw : IsHigh ρ w.val W) (hv : IsCentred ρ v.val X) {s} (hs : IsNear ρ s N)
    (n : U16) :
    pick.moved w v s n ⦃ r => IsHigh ρ r.val fun p => W p + move X N n.val p ⦄ := by
  have n16 := near_val
  unfold pick.moved
  step as ⟨out, eo⟩
  unfold pick.moved_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => IsHigh ρ r.val fun p => W p + moveTo X N n.val k p) _ _ _ _ (by simp)
    (by simpa only [eo, UScalar.ofNatCore_val_eq, moveTo_zero, add_zero] using hw) ?_ ?_
  · rintro a it it' r ha e ⟨h1, h2⟩
    have ha : a.val < 16 := n16 ▸ ha
    simp only [pick.moved_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.index_mut_slice_index]
    refine spec_bind (bit_spec n a ha) fun i ei => ?_
    split
    · next c =>
      have c := ei.1 c
      obtain ⟨s1, s2⟩ := hs.1 _ ha
      obtain ⟨m1, m2⟩ := moveTo_take X hs.2.2 (n := n.val) (k := a.val) (by rw [hs.2.1]; exact ha) c
      refine spec_bind (array_index s a ha) fun p ep => ?_
      rw [← ep] at s1
      rw [← s1] at s2 m1 m2
      refine spec_bind (vec_index r p (by omega)) fun y ey => ?_
      refine spec_bind (array_index s a ha) fun p' ep' => ?_
      obtain rfl : p = p' := ep.trans ep'.symm
      refine spec_bind (slice_index v p (by rw [hv.1]; exact s2)) fun z ez => ?_
      have vz : z.val = X p.val := by rw [ez]; exact (hv.2 _ s2).1
      have vy := h2 _ s2
      dsimp only at vy
      rw [← ey, m1, add_zero] at vy
      have hd : (if z > 0#i32 then ok 1#u8 else ok 15#u8 : Result U8) ⦃ d => d.val = if 0 < X p.val then 1 else 15 ⦄ := by
        rw [← vz]
        split_ifs with c1 c2 c2 <;> first | exact (spec_ok _).2 rfl | scalar_tac
      refine spec_bind hd fun d ed => ?_
      have d15 : d.val ≤ 15 := by rw [ed]; split <;> omega
      step as ⟨t, et⟩
      refine spec_bind (array_index s a ha) fun p' ep' => ?_
      obtain rfl : p = p' := ep.trans ep'.symm
      refine spec_bind (vec_mut r p (by omega)) fun ⟨_, back⟩ ⟨_, hback⟩ => ?_
      refine (spec_ok _).2 ⟨_, rfl, by rw [hback]; simpa using h1, fun j hj => ?_⟩
      rw [hback, get_set _ _ _ _ (by omega)]
      dsimp only
      split
      · next f =>
        have e15 : (t &&& 15#u8).val = t.val % 2 ^ 4 := Scalar.and_low (by rfl)
        rw [f, m2, e15, et, ed]
        split <;> omega
      · next f => rw [moveTo_skip X fun k => f (by rw [s1, k.2])]; exact h2 j hj
    · next c =>
      refine (spec_ok _).2 ⟨_, rfl, h1, fun j hj => ?_⟩
      dsimp only
      rw [moveTo_skip X fun k => c (ei.2 k.1)]; exact h2 j hj
  · rintro it it' r e h
    simp only [pick.moved_loop.body, e, bind_tc_ok]
    rw [n16] at h
    exact (spec_ok _).2 ⟨_, rfl, by simpa only [moveTo_all] using h⟩
end Choice
end Refine.RimeEarned
