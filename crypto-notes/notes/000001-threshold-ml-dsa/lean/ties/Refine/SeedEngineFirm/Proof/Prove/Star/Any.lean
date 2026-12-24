import Refine.SeedEngineFirm.Proof.Prove.Star.Base
import Refine.SeedEngine.Proof.Ring.StarAt
/-! # The rows of a star -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove.Stars
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Polys Refine.SeedEngine.Polys.Ring
open Finset hiding fold
variable {m : ℕ}

theorem star17 (W : Words64) {e : small.Small} (he : IsSmall e m) {x s : Slice U64} {a b} (ha : Points m x.val a) (hb : Points m s.val b)
    (h0 : 0 < b.length) (hd : 256 ∣ b.length) (hl : a.length = b.length) : lam.star e x s 17#usize ⦃ r => r.val.length = m * 256 ∧
      ∀ i < 256, laneAt (zetaL m 17) m 256 r.val i = (starOf 256 a b).getD i 0 ⦄ := by
  obtain ⟨p, hp⟩ := hd
  have e1 (count l i) : embedL he.1 (n := 17) (by omega) (laneG m 17 count l i) = laneAt (zetaL m 17) m count l i := by
    rw [laneG, embedL_along, lane_along]
  refine spec_mono (star_spec W e he 17#usize x s (p := p) (count := 256) (by omega) dvd_rfl (by rw [hb.1, hp]) (by rw [ha.1, hl, hp, Nat.mul_comm p]))
    fun r h => ⟨h.1, fun i hi => ?_⟩
  rw [← e1, h.2.2 17 (by simp [wordBits]) i hi, starAt_map, starOf, Check.Proof.getD_range_map, if_pos hi, hp, Nat.mul_div_cancel_left _ (by omega)]
  refine starAt_congr (G := 1) (by omega) (fun j hj => ?_) (fun j hj => ?_) _
  · rw [e1, ← ha.lane (by omega), hl, hp, Nat.mul_comm p]
  · rw [e1, ← hb.lane (by omega), hp]

theorem any_words (rows : alloc.vec.Vec U64) : check.prove.Star.any_loop1 ⟨0#usize, rows.len⟩ rows 0#u64 ⦃ r =>
    (r.val = 0 ↔ ∀ j < rows.val.length, (nats rows.val)[j]! % 2 ^ 17 = 0) ⦄ := by
  unfold check.prove.Star.any_loop1
  refine index_loop _ (fun k (r : U64) => r.val = 0 ↔ ∀ j < k, (nats rows.val)[j]! % 2 ^ 17 = 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi nx ho
    simp only [check.prove.Star.any_loop1.body, nx, bind_tc_ok]
    refine spec_bind (vec_at rows i (by simpa using hi)) fun a ha => spec_bind (Gr.mask_spec _ (by simp)) fun k hk => ?_
    simp only [lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have : (nats rows.val)[i.val]! = a.val := by rw [Gr.nats_at, List.getElem!_eq_getElem?_getD, show rows.val[i.val]? = _ from ha]; rfl
    rw [UScalar.val_or, Nat.or_eq_zero_iff, ho, Scalar.and_low (k := 17) (by simpa using hk), Nat.forall_lt_succ_right, this]
  · intro it it' o nx ho
    simp only [check.prove.Star.any_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ho⟩

theorem lanes_zero (hm : Degree m) {len : ℕ} (h0 : 0 < len) (l : List U64) :
    (∀ j < m * len, (nats l)[j]! % 2 ^ 17 = 0) ↔ ∀ p < len, laneAt (zetaL m 17) m len l p = 0 := by
  refine ⟨fun h p hp => sm_zero fun c hc => ?_, fun h j hj => ?_⟩
  · rw [rd_w64, ← cast_mod_pow (two_pow_L (n := 17) le_rfl), h _ (place_lt hc hp), Nat.cast_zero]
  · have := h _ (Nat.mod_lt j h0)
    rw [← lane_along] at this
    have := alongZ_inj hm (by omega) (g := fun _ => 0) (this.trans (by simp [along])) (i := j / len) (by rwa [Nat.div_lt_iff_lt_mul h0])
    rwa [Nat.div_add_mod'] at this

theorem _root_.Refine.SeedEngineFirm.Prove.star_any (W : Words64) {s : check.prove.Star} {y : Star} (h : IsStar s y) (fine : y.Ok)
    (_ : y.lin.length + y.rights.flatten.length + (y.lefts.map (·.2.2.length)).sum < cap) :
    check.prove.Star.any s ⦃ r => (r.val = 0 ↔ ∀ p < y.lin.length, y.value p = 0) ⦄ := by
  obtain ⟨hm, h0, -, f1, f2⟩ := fine
  unfold check.prove.Star.any check.prove.Star.any_loop0
  rw [clone_words, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => r.val.length = y.m * y.lin.length ∧ ∀ p < y.lin.length, laneAt (zetaL y.m 17) y.m y.lin.length r.val p = y.value p)
    (rel_loop h.2.2.1 _ (fun pre (r : alloc.vec.Vec U64) => r.val.length = y.m * y.lin.length ∧ ∀ p < y.lin.length,
      laneAt (zetaL y.m 17) y.m y.lin.length r.val p = Star.value { y with lefts := pre } p) _ _ (by simp) _
      ⟨h.2.1.1, fun p hp => by simp [Star.value, h.2.1.lane hp]⟩ ?_ ?_) fun rows hr => ?_
  · rintro i it it' x ⟨a, r, left⟩ b pre rest e - ha ⟨k1, k2, k3⟩ nx ⟨l1, l2⟩
    obtain ⟨g1, g2, g3⟩ := f2 b (by simp [e])
    have hq := at_get g2
    obtain ⟨c, hc, k4⟩ := rel_at h.2.2.2.flip hq
    rw [List.getD_eq_getElem _ _ g2] at g3
    have g4 := f1 _ (List.getElem_mem g2)
    simp only [check.prove.Star.any_loop0.body, nx, bind_tc_ok]
    refine vec_then ha (vec_then (k2 ▸ hc) (spec_bind (star17 W h.1 ((deref_val left).symm ▸ k3) ((deref_val c).symm ▸ k4) g4.1 g4.2 g3) fun star hs => ?_))
    refine spec_bind (lend_vec _) ?_
    rintro ⟨t, back⟩ ⟨ht, hback⟩
    refine spec_bind (lay_spec (root17 hm) h.1 t _ a h0 (ht ▸ l1) (by simpa using hs.1) (k1 ▸ g1)) fun u hu => ?_
    refine spec_bind (wipes64.vec _) fun _ _ => (spec_ok _).2 ⟨_, rfl, (hback u).symm ▸ hu.1, fun p hp => ?_⟩
    rw [hback, hu.2 p hp, ht, l2 p hp]
    simp only [Star.value, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, add_assoc, deref_val, ← k1]
    congr 2
    exact sum_congr rfl fun l hl => by rw [hs.2 l (by simpa using (mem_filter.1 hl).1), List.getD_eq_getElem y.rights _ g2]
  · intro it it' x nx hx
    simp only [check.prove.Star.any_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
  refine spec_bind (any_words rows) fun o ho => spec_bind (wipes64.vec _) fun _ _ => (spec_ok _).2 ?_
  rw [ho, hr.1, lanes_zero hm h0]
  exact forall₂_congr fun p hp => by rw [hr.2 p hp]

end Refine.SeedEngineFirm.Prove.Stars
