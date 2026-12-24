import Refine.LargeEngine.Proof.Power.Groups
/-! # Sums of groups, and runs -/
noncomputable section
namespace Refine.LargeEngine.Power
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Polys
open Refine.LargeEngine.Poly Refine.LargeEngine.Proof
open large_engine.base (Ring)
variable {Self : Type} {ty : UScalarTy} {ρ : Ring} {P : Parts Self ty}

namespace Kind
variable (K : Kind P ρ)
include K
theorem add_group_spec (s a b m e x g) (hs : (readPower ρ ty).sum s e) (ha : (readPower ρ ty).one a x) (hb : (readPower ρ ty).group b g)
    (hm : (readPower ρ ty).room m) :
    Form.add_group P s a b m ⦃ r m' => (readPower ρ ty).sum r (e + x • tensor ρ g) ∧ (readPower ρ ty).room m' ⦄ := by
  obtain ⟨t, et, ht⟩ := K.sum_iff.1 hs
  obtain ⟨n, l, v⟩ := K.group_iff.1 hb
  have lb : (alloc.vec.Vec.len b).val = g.count := by rw [← l]; simp
  unfold Form.add_group Form.add_group_loop
  dsimp only
  split
  · refine spec_bind (index_loop _ (fun k (r : alloc.vec.Vec (Array (Ln ty) 512#usize)) => ∃ u, r.val = [u] ∧ ∀ c < 8,
      ev (cell (wd _) c) (ex ρ) u = e c + x * sm (ex ρ) k (rd (cell (wd _) c) b.val)) (fun r => (readPower ρ ty).sum r (e + x • tensor ρ g)) _ _ _
      (by simp) ⟨t, et, fun c hc => by simp [ht c hc, sm]⟩ ?_ ?_) fun r h => (spec_ok _).2 ⟨h, hm⟩
    · rintro i it it' r hi e' ⟨u, eu, hu⟩
      simp only [Form.add_group_loop.body, e', bind_tc_ok]
      refine spec_bind (first_mut eu) ?_
      rintro ⟨_, back⟩ ⟨rfl, eb⟩
      step as ⟨j, ej⟩
      step with range_array_mut as ⟨w, back', lw, ew, eb'⟩
      step as ⟨p, ep⟩
      refine spec_bind (add_point_spec K.onR w a p (by omega)) fun y ⟨ly, hy⟩ => (spec_ok _).2 ⟨_, rfl, _, eb _, fun c hc => ?_⟩
      rw [sm_succ, mul_add, ← add_assoc, ← hu c hc, ← rd_get (by omega), ← ep, ← K.one_iff.1 ha, mul_comm (cell _ c p), mul_left_comm,
        mul_comm _ (cell _ c p), ev, ev, ev, ← sm_mul, ← sm_window (d := (512#usize).val) _ (by simp; omega), ← sm_add]
      refine sm_congr fun k hk => ?_
      rw [eb', rd_setSlice _ _ _ _ (by simp; omega), ly]
      split
      · rw [hy c hc _ (by omega), ew, rd_slice, if_pos (by omega), if_pos (by simp; omega)]
        congr 2; omega
      · rw [if_neg (by simp; omega), add_zero]
    · rintro it it' r e' ⟨u, eu, hu⟩
      simp only [Form.add_group_loop.body, e', bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, K.sum_iff.2 ⟨u, eu, fun c hc => ?_⟩⟩
      rw [hu c hc, lb, ← sm_cut n fun i h _ => rd_past (by omega), K.ev_tensor (v c hc) fun t _ => by
        split
        · rfl
        · exact rd_past (by omega)]
      rfl
  · refine spec_bind (K.copies_ev _ a x ha) fun u hu => spec_bind (to_mut _ _ (by simp; omega)) ?_
    rintro ⟨w, back⟩ ⟨lw, eb⟩
    refine spec_bind (copy_spec _ _ _ (by simpa using lw)) fun _ e1 => e1 ▸ spec_bind (from_mut _ _ (by simp; omega)) ?_
    rintro ⟨w', back'⟩ ⟨lw', eb'⟩
    refine spec_bind (zero_lanes K.onR) fun z hz => spec_bind (fill_spec _ z (clone_lanes K.onR z)) fun f ef => spec_bind (first_mut et) ?_
    rintro ⟨_, back''⟩ ⟨rfl, eb''⟩
    refine spec_bind (room_add K.onR (ex ρ) _ hm _ u _) ?_
    rintro ⟨m', r⟩ ⟨hm', hr⟩
    refine (spec_ok _).2 ⟨K.sum_iff.2 ⟨r, eb'' r, fun c hc => ?_⟩, hm'⟩
    rw [hr c hc, ht c hc, hu c hc, show ev _ _ (back' f) = _ from K.ev_tensor (v c hc) fun t ht => ?_]
    · rfl
    · have : (256#usize).val = 256 := rfl
      rw [eb', rd_setSlice _ _ _ _ (by rw [ef, List.length_replicate, len_array]; omega), ef, rd_replicate _ (hz c), List.length_replicate, eb,
        deref_val, rd_setSlice _ _ _ _ (by rw [len_array]; omega)]
      split_ifs <;> first | rfl | omega
theorem run_spec (x g) (a p : Usize) (hx : Holds ρ x g) (hg : g.planes = 8) (hp : p.val = 128 ∨ p.val = 256) (ha : a.val + p.val ≤ g.count) :
    Form.run P x a p ⦃ r => (readPower ρ ty).turns r (twice g a.val p.val) ⦄ := by
  have : p.val ≤ 256 := by omega
  unfold Form.run Form.run_loop
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  refine spec_bind (zero_lanes K.onZ) fun z hz => spec_bind (alloc.vec.Vec.resize_spec _ _ _ z (clone_lanes K.onZ z)) fun v ev => ?_
  refine spec_bind (index_loop _ (fun k (r : alloc.vec.Vec (Ln ty)) => r.val.length = 2 * p.val ∧ ∀ c < k, ∀ t < 2 * p.val,
    rd (cell (wd (ZMod (size ρ))) c) r.val t = (twice g a.val p.val).val c t) (fun r : alloc.vec.Vec (Ln ty) => r.val.length = 2 * p.val ∧ ∀ c < 8, ∀ t < 2 * p.val,
    rd (cell (wd (ZMod (size ρ))) c) r.val t = (twice g a.val p.val).val c t) _ _ _ (by simp) ⟨by simp [ev, e1], fun c hc => by simp at hc⟩ ?_ ?_)
    fun r h => K.turned_turns r _ (by simp only [twice]; omega) h.1 h.2
  · rintro c it it' t hc e ⟨lt, hI⟩
    have hc : c.val < 8 := hc
    simp only [Form.run_loop.body, e, bind_tc_ok]
    refine spec_bind (lend_vec t) ?_
    rintro ⟨s, back⟩ ⟨es, eb⟩
    refine K.plane_part hx c a p (by omega) ha fun u lu hu => spec_bind (lay_twice_spec K.onZ s c u hc lu (by rw [es, lt]))
      fun r ⟨lr, hr⟩ => (spec_ok _).2 ⟨_, rfl, by rw [eb, lr], fun d hd j hj => ?_⟩
    rw [eb, hr d j hj, es]
    split
    · subst d
      simp only [twice]
      split
      · exact hu j ‹_›
      · rw [hu _ (by omega), Int.cast_neg]
    · exact hI d (by omega) j hj
  · rintro it it' t e hI
    simp only [Form.run_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
theorem factors_spec (b v) (hb : AreValues ρ b v) (w : Array (Ln ty) 8#usize) :
    Form.add_run_loop0 P ⟨0#usize, 8#usize⟩ b w ⦃ r => ∀ d < 8, ∀ c < 8, rd (cell (wd (Chk ρ)) d) r.val c = v c ⦄ := by
  refine spec_all (by norm_num) fun d hd => ?_
  unfold Form.add_run_loop0
  refine spec_mono (put_loop (cell (wd (Chk ρ)) d) (·.val) _ 0 (rd (w64 (Chk ρ)) b.val) _ _ _ (by simp) (by simp) ?_ ?_) fun r h c hc => ?_
  · intro i it it' s _ hi e _ _
    simp only [Form.add_run_loop0.body, e, bind_tc_ok]
    step with get_array (w64 (Chk ρ)) as ⟨u, hu⟩
    step with of_word K.onR as ⟨y, hy⟩
    step as ⟨s', es⟩
    exact ⟨_, Array.repeat 8#usize y, rfl, by simp [es], by rw [cell_repeat _ hd, hy, hu]⟩
  · intro it it' s e
    simp [Form.add_run_loop0.body, e]
  · rw [h.2, if_pos (by simpa using hc), Nat.sub_zero, K.values_at hb hc]
theorem add_run_spec (a f u h) (i p : Usize) (b v) (ha : (readPower ρ ty).ten a f) (hu : (readPower ρ ty).turns u h)
    (hp : p.val = 128 ∨ p.val = 256) (hh : h.count = 2 * p.val) (hi : i.val ≤ p.val) (hb : AreValues ρ b v) :
    Form.add_run P a u i p b ⦃ r => (readPower ρ ty).ten r (f + tensor ρ ((h.part i.val p.val).times ρ (elem ρ v))) ⦄ := by
  obtain ⟨-, lu, vu⟩ := K.turns_iff.1 hu
  rw [hh] at lu vu
  unfold Form.add_run
  refine spec_bind (zero_lanes K.onR) fun z _ => spec_bind (K.factors_spec b v hb _) fun w hw => ?_
  refine spec_mono (spec_all (n := 8) (P := fun d r => ev (cell (wd _) d) (ex ρ) r =
    (f + tensor ρ ((h.part i.val p.val).times ρ (elem ρ v))) d) (by norm_num) fun d hd => ?_) fun _ h => K.ten_iff.2 h
  unfold Form.add_run_loop1
  refine spec_mono (put_loop (cell (wd (Chk ρ)) d) (·.val) _ 0 (fun t => rd (cell (wd _) d) a.val t +
    (((h.part i.val p.val).times ρ (elem ρ v)).val d t : Chk ρ)) _ _ _ (by simp) (by simp; omega) ?_ ?_) fun r hr => ?_
  · intro t it it' s _ ht e _ old
    simp only [Form.add_run_loop1.body, e, bind_tc_ok]
    step with get_array (cell (wd (Chk ρ)) d) as ⟨l, hl⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (add_turns_spec K.onR l _ i1 i2 w (by rw [deref_val]; omega)) fun y hy => ?_
    step as ⟨s', es⟩
    refine ⟨_, y, rfl, by simp [es], ?_⟩
    have := congrArg K.up (K.turned_sum h (i.val + t.val) d v)
    simp only [map_intCast, map_sum, map_mul] at this
    rw [hy d hd, hl, old _ (by omega), deref_val, show ((h.part i.val p.val).times ρ (elem ρ v)).val d t.val =
      coord ρ (h.point ρ 0 (i.val + t.val) * elem ρ v) d from rfl, this]
    refine congrArg _ (sum_congr rfl fun c hc => ?_)
    rw [hw d hd c (mem_range.1 hc), e2, e1, mul_comm _ c, ← K.rd_up, vu c (mem_range.1 hc) d hd _ (by omega), map_intCast]
  · intro it it' s e
    simp [Form.add_run_loop1.body, e]
  · rw [Pi.add_apply, ← K.ten_iff.1 ha d hd, K.tensor_sm, ev, ev, show (256#usize).val = 256 from rfl, ← sm_add]
    refine sm_congr fun t _ => ?_
    rw [hr.2, show ((h.part i.val p.val).times ρ (elem ρ v)).count = p.val from rfl]
    by_cases c : t < p.val <;> simp [c]
theorem run_at_spec (u h) (i p : Usize) (hu : (readPower ρ ty).turns u h) (hp : p.val = 128 ∨ p.val = 256) (hh : h.count = 2 * p.val)
    (hi : i.val ≤ p.val) : Form.run_at P u i p ⦃ r => (readPower ρ ty).ten r (tensor ρ (h.part i.val p.val)) ⦄ := by
  obtain ⟨-, lu, vu⟩ := K.turns_iff.1 hu
  unfold Form.run_at
  refine spec_bind (to_mut _ _ (by simp; omega)) ?_
  rintro ⟨s, back⟩ ⟨ls, eb⟩
  step as ⟨j, ej⟩
  refine spec_bind (alloc.vec.Vec.index_Range_spec u ⟨i, j⟩ (by scalar_tac) (by scalar_tac)) fun w ⟨ew, lw⟩ => ?_
  have lw : w.val.length = p.val := by scalar_tac
  refine spec_bind (copy_spec _ _ _ (ls.trans lw.symm)) fun _ e => (spec_ok _).2 (K.ten_iff.2 fun c hc =>
    K.ev_tensor (a := w.val) (fun t ht => ?_) fun t _ => ?_)
  · have ht : t < p.val := ht
    have := vu 0 (by norm_num) c hc (i.val + t) (by omega)
    rw [zero_mul, zero_add, K.turned_zero _ _ hc] at this
    rw [ew, rd_slice, if_pos (by dsimp only; omega), this]; rfl
  · rw [e, eb, rd_setSlice _ _ _ _ (by simp; omega), rd_none K.none, lw]
    exact if_congr (by simp [Grid.part]) rfl rfl
end Kind

end Refine.LargeEngine.Power
