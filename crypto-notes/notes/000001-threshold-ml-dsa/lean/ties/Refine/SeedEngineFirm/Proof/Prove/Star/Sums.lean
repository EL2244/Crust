import Refine.SeedEngineFirm.Proof.Prove.Star.Words
/-! # The linear parts of a star, and the differences of its left factors -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove.Stars
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Polys Refine.SeedEngine.Polys.Ring
open Finset hiding fold
open Refine.Mldsa (Gives)
variable (W : Words64) (I : Law) {s : check.prove.Star} {y : Star} (h : IsStar s y) (fine : y.Ok)
  (hs : y.lin.length + y.rights.flatten.length + (y.lefts.map (·.2.2.length)).sum < cap) {w : List (Lam 17)} {b : check.prove.Weights}
  (hb : Weighted y.m w b) (hw : w.length = 1 + upto y.lin.length 256)
include W h fine hs hb

theorem group_spec (a t : Usize) (hat : a.val ≤ t.val) (ht : t.val ≤ y.lin.length) (sums : Slice lam.Lam) (hl : sums.val.length = y.m) :
    check.prove.Star.group s b.powers.deref a t sums ⦃ r => r.val.length = y.m ∧ ∀ c < y.m, rd (elL 17) r.val c =
      ∑ p ∈ Ico a.val t.val, w.getD 0 0 ^ (p % 256) * rd (w64 _) s.lin.val (c * y.lin.length + p) ⦄ := by
  obtain ⟨em, m2, m8, -⟩ := small_facts h.1
  have lp : b.powers.val.length = 257 := by simpa using congrArg List.length hb.powers
  have ll := h.2.1.1
  have := s.lin.property
  unfold check.prove.Star.group check.prove.Star.group_loop0
  refine spec_bind (div_ok _ _ (by omega)) fun count ec => spec_bind (fill_spec sums _ rfl) fun u hu => ?_
  rw [vec_len_val, em, h.2.1.div (by omega)] at ec
  refine index_loop _ (fun k (r : Slice lam.Lam) => a.val ≤ k ∧ r.val.length = y.m ∧ ∀ c < y.m, rd (elL 17) r.val c =
    ∑ p ∈ Ico a.val k, w.getD 0 0 ^ (p % 256) * rd (w64 _) s.lin.val (c * y.lin.length + p)) _ _ _ _ hat
    ⟨le_rfl, by rw [hu, List.length_replicate, hl], fun c _ => by rw [hu, rd_replicate _ (lam_zero 17).2]; simp⟩ ?_ ?_
  · rintro p it it' x hp nx ⟨k1, k2, k3⟩
    simp only [check.prove.Star.group_loop0.body, nx, bind_tc_ok]
    unfold check.prove.Star.group_loop0_loop0
    refine spec_bind (put_loop (elL 17) (·.val) _ 0 (fun c => rd (elL 17) x.val c +
      w.getD 0 0 ^ (p.val % 256) * rd (w64 _) s.lin.val (c * y.lin.length + p.val)) _ _ x (by simp) (by simp; omega) ?_ ?_) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, by omega, hr.1.trans k2, fun c hc => by
        rw [hr.2, if_pos (by simp; omega), sum_Ico_succ_top k1, Nat.sub_zero, k3 c hc]⟩
    · intro c it it' v _ hc nx lv hv
      have := place_lt (em ▸ hc) (show p.val < y.lin.length by omega)
      simp only [check.prove.Star.group_loop0_loop0.body, nx, bind_tc_ok]
      refine spec_bind (slice_lend v c (by omega)) ?_
      rintro ⟨l, put⟩ ⟨hl, hput⟩
      refine spec_bind (lend_array l) ?_
      rintro ⟨q, back⟩ ⟨hq, hback⟩
      refine spec_bind (rem_ok _ _ (by simp)) fun i1 e1 => ?_
      have e1 : i1.val = p.val % 256 := by simpa using e1
      refine spec_bind (slice_at _ i1 (by simp; omega)) fun z hz => spec_bind (Usize.mul_spec (by rw [ec]; omega)) fun i2 e2 => ?_
      refine spec_bind (Usize.add_spec (by rw [ec] at e2; omega)) fun i3 e3 => ?_
      rw [e2, ec] at e3
      refine spec_bind (vec_at _ i3 (by omega)) fun o ho => spec_bind (add_scaled_spec (plain64.onL (n := 17) (by omega)) q z o
        (by rw [hq, len_array]; simp)) fun r hr => (spec_ok _).2 ⟨_, back r, rfl, by simpa using hput _, ?_⟩
      have e4 : elL 17 z = w.getD 0 0 ^ (p.val % 256) := by
        rw [← hz.rd (elL 17), deref_val, ← rd_getD, hb.powers, Check.Proof.getD_range_map, if_pos (by omega), e1]
      rw [← hv _ (.inr (by omega)), hl.rd, ← e4, ← e3, ho.rd, elL_ev, elL_ev, elL_ev]
      simp only [ev]
      rw [hback r (by rw [hr.1, hq, len_array]), mul_comm, ← sm_mul, ← sm_add]
      exact sm_congr fun i _ => by rw [hr.2, hq, mul_comm]
    · intro it it' v nx
      simp only [check.prove.Star.group_loop0_loop0.body, nx, bind_tc_ok]
      exact (spec_ok _).2 rfl
  · rintro it it' x nx ⟨-, k⟩
    simp only [check.prove.Star.group_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k⟩

include I hw
theorem linear_spec (z : lam.Lam) :
    check.prove.Star.linear s b z ⦃ r => elL 17 r = elL 17 z - ∑ p ∈ range y.lin.length, Star.point w p * y.lin.getD p 0 ⦄ := by
  obtain ⟨em, m2, m8, -⟩ := small_facts h.1
  have lz : b.z.val.length = y.m := by simpa using congrArg List.length hb.z
  have small := hs
  rw [cap] at small
  unfold check.prove.Star.linear check.prove.Star.linear_loop
  refine spec_bind (div_ok _ _ (by omega)) fun count ec => spec_bind (copies_ok _ _ rfl _) fun u hu => spec_bind (ceil_ok _ _ (by simp)) fun n en => ?_
  rw [vec_len_val, em, h.2.1.div (by omega)] at ec
  have en : n.val = (y.lin.length + 255) / 256 := by simpa [ec] using en
  refine spec_bind (Pₘ := fun r => elL 17 r.1 = elL 17 z - ∑ p ∈ range y.lin.length, Star.point w p * y.lin.getD p 0) (index_loop _
    (fun g (r : lam.Lam × alloc.vec.Vec lam.Lam) => r.2.val.length = y.m ∧
      elL 17 r.1 = elL 17 z - ∑ p ∈ range (min y.lin.length (256 * g)), Star.point w p * y.lin.getD p 0) _ _ _ _ (by simp)
    ⟨by simp [hu, em], by simp⟩ ?_ ?_) ?_
  · rintro g it it' ⟨z', sums⟩ hg nx ⟨k1, k2⟩
    simp only [check.prove.Star.linear_loop.body, nx, bind_tc_ok]
    refine spec_bind (add_ok W _ _ (by simp; omega)) fun i2 e2 => spec_bind (mul_ok W _ _ (by simp at e2 ⊢; omega)) fun i3 e3 => ?_
    have e3 : i3.val = 256 * (g.val + 1) := by simp at e2 e3; omega
    refine spec_bind (Pₘ := fun t : Usize => t.val = min y.lin.length (256 * (g.val + 1))) ?_ fun t et => ?_
    · split
      · next c => have : count.val < i3.val := c; rw [spec_ok]; omega
      · next c =>
        have : ¬ count.val < i3.val := c
        exact spec_bind (add_ok W _ _ (by simp; omega)) fun j ej => spec_mono (mul_ok W _ _ (by simp at ej ⊢; omega)) fun k ek => by
          simp at ej ek; omega
    refine spec_bind (mul_ok W _ _ (by simp; omega)) fun a ea => spec_bind (lend_vec _) ?_
    rintro ⟨q, back⟩ ⟨hq, hback⟩
    have ea : a.val = 256 * g.val := by simpa using ea
    refine spec_bind (group_spec W h fine hs hb a t (by omega) (by omega) q (hq ▸ k1)) fun r hr => spec_bind (add_ok W _ _ (by simp; omega)) fun j ej => ?_
    have ej : j.val = 1 + g.val := by simpa using ej
    refine spec_bind (vec_el hb.drawn j (by rw [hw, upto]; omega)) fun l hl => spec_bind (times_all_spec W _ l (by simp; omega)) fun v hv => ?_
    rw [deref_val, hb.z, List.map_map] at hv
    have lv : v.val.length = y.m := by simpa using congrArg List.length hv
    refine spec_bind (I.dot _ _ (by simp) (by simp) (by simp [hback, lv, hr.1])) fun d hd => spec_bind (minus17 _ _) fun o ho =>
      (spec_ok _).2 ⟨_, rfl, by simp [hback, hr.1], ?_⟩
    dsimp only at k2 ⊢
    rw [ho, k2, hd.2, ← et, show min y.lin.length (256 * g.val) = a.val by omega, ← sum_range_add_sum_Ico _ (show a.val ≤ t.val by omega), sub_sub,
      Check.Proof.dot_getD _ _ (n := y.m) (by simp [lv]), deref_val, deref_val, hback, hv]
    rw [sub_right_inj, add_right_inj]
    rw [sum_congr rfl fun c hc => by rw [Check.Proof.getD_range_map, if_pos (mem_range.1 hc), rd_getD, hr.2 c (mem_range.1 hc), mul_sum], sum_comm]
    refine sum_congr rfl fun p hp => ?_
    have hp := mem_Ico.1 hp
    rw [← h.2.1.lane (by omega), laneAt, sm, mul_sum, Star.point, show 1 + p / 256 = j.val by omega, ← hl]
    exact sum_congr rfl fun c _ => by simp only [Function.comp]; ring
  · rintro it it' ⟨z', sums⟩ nx ⟨k1, k2⟩
    simp only [check.prove.Star.linear_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [show min y.lin.length (256 * n.val) = y.lin.length by omega] at k2⟩
  rintro ⟨z', sums⟩ k
  exact spec_bind (I.wipe_vec _) fun _ _ => (spec_ok _).2 k

omit W I h fine hs hb hw in
theorem right_le {y : Star} {r : ℕ} {x} (hx : At y.rights r x) : x.length ≤ y.rights.flatten.length :=
  (List.sublist_flatten_of_mem hx.mem).length_le

/-- What the stars on the right side r add for lane j. -/
def stepped (y : Star) (w : List (Lam 17)) (r j : ℕ) : Lam 17 := (y.lefts.map fun a => ∑ i ∈ range 256,
  if a.2.1 = r then less (w.getD 0 0) (fun i => y.lane w (a.1 + i)) i * turned a.2.2 j i else 0).sum

omit I in
theorem steps_spec (r : Usize) {x} (hx : At y.rights r.val x) (sum : Slice (Ring.Poly U32)) (hl : sum.val.length = x.length) :
    check.prove.Star.steps s b r sum ⦃ u => u.val.length = x.length ∧ ∀ j < x.length, rd short u.val j = rd short sum.val j + stepped y w r.val j ⦄ := by
  obtain ⟨em, m2, m8, -⟩ := small_facts h.1
  obtain ⟨-, h0, f0, f1, f2⟩ := fine
  have lz : b.z.val.length = y.m := by simpa using congrArg List.length hb.z
  have ll := h.2.2.1.length_eq
  have := right_le hx
  have := Nat.mul_le_mul_right y.lin.length m8
  rw [cap] at hs f0
  unfold check.prove.Star.steps check.prove.Star.steps_loop
  refine spec_bind (div_ok _ _ (by omega)) fun count ec => spec_bind (mul_ok W _ _ (by simp; omega)) fun n en => ?_
  rw [vec_len_val, em, h.2.1.div (by omega)] at ec
  have en : n.val = 256 * y.lefts.length := by simpa [ll] using en
  refine index_loop _ (fun k (u : Slice (Ring.Poly U32)) => u.val.length = x.length ∧ ∀ j < x.length, rd short u.val j = rd short sum.val j +
    ∑ t ∈ range k, y.lefts[t / 256]?.elim 0 fun a =>
      if a.2.1 = r.val then less (w.getD 0 0) (fun i => y.lane w (a.1 + i)) (t % 256) * turned a.2.2 j (t % 256) else 0) _ _ _ _ (by simp)
    ⟨hl, by simp⟩ ?_ ?_
  · rintro k it it' u hk nx ⟨k1, k2⟩
    simp only [check.prove.Star.steps_loop.body, nx, bind_tc_ok]
    refine spec_bind (div_ok _ _ (by simp)) fun g eg => ?_
    have eg : g.val = k.val / 256 := by simpa using eg
    refine spec_bind (vec_at _ g (by omega)) ?_
    rintro ⟨a, r', left⟩ ha
    obtain ⟨c, hc, q1, q2, q3⟩ := rel_at h.2.2.1 ha
    obtain ⟨g1, g2, g3⟩ := f2 c hc.mem
    dsimp only at q1 q2 q3
    refine spec_bind (rem_ok _ _ (by simp)) fun i ei => ?_
    have ei : i.val = k.val % 256 := by simpa using ei
    refine spec_bind (add_ok W _ _ (by omega)) fun i2 e2 => spec_bind (rem_ok _ _ (by omega)) fun i3 e3 => ?_
    simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_tc_ok]
    have hc' : y.lefts[k.val / 256]? = some c := eg ▸ hc
    split
    · next t =>
      have t : c.2.1 = r.val := by simp only [Bool.and_eq_true, decide_eq_true_eq] at t; rw [← q2, t.1]
      rw [t, List.getD_eq_getElem?_getD, show y.rights[r.val]? = _ from hx, Option.getD_some] at g3
      refine spec_bind (step_spec W hb hw count a i ec h0 (by omega) (by omega) (by omega)) fun l hl => ?_
      refine spec_bind (times_all_spec W _ l (by simp; omega)) fun v hv => ?_
      rw [deref_val, hb.z] at hv
      have lv : v.val.length = y.m := by simpa using congrArg List.length hv
      refine spec_bind (narrow_spec W _ (by simp; omega)) fun v2 hv2 => ?_
      refine spec_bind (add_turned_spec W (by omega) u _ _ i (by rw [deref_val, hv2, deref_val, hv]) ((deref_val left).symm ▸ q3) (by omega)
        (g3 ▸ (f1 x hx.mem).2) (by omega) (by omega)) fun u' hu => (spec_ok _).2 ⟨_, rfl, hu.1.trans k1, fun j hj => ?_⟩
      rw [hu.2 j (by omega), k2 j hj, sum_range_succ, hc', Option.elim_some, if_pos t, hl, q1, ei, add_assoc]
    · next t =>
      refine (spec_ok _).2 ⟨_, rfl, k1, fun j hj => ?_⟩
      rw [k2 j hj, sum_range_succ, hc', Option.elim_some]
      split
      · next t' =>
        have t : i.val ≠ 0 ∧ i3.val % 256 ≠ 0 := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, nums.2.2.2.2.1, q2, t', true_and, not_or] at t
          simpa using t
        rw [e3, e2, ec, q1, show c.1 + i.val = c.1 + (i.val - 1) + 1 by omega] at t
        rw [← ei, less, if_neg t.1, ← lane_step y w t.2, show c.1 + (i.val - 1) + 1 = c.1 + i.val by omega]
        simp
      · rw [add_zero]
  · rintro it it' u nx ⟨k1, k2⟩
    simp only [check.prove.Star.steps_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, k1, fun j hj => ?_⟩
    rw [k2 j hj, en, stepped, ← sum_runs]

end Refine.SeedEngineFirm.Prove.Stars
