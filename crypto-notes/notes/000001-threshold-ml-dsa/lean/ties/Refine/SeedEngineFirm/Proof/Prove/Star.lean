import Refine.SeedEngineFirm.Proof.Prove.Star.Shape
import Refine.SeedEngineFirm.Proof.Prove.Star.Any
import Refine.SeedEngineFirm.Proof.Prove.Star.Side
import Refine.SeedEngineFirm.Proof.Slots.Lam
/-! # Stars -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove.Stars
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Polys Refine.SeedEngine.Polys.Ring
open Finset hiding fold
open Refine.Mldsa (Gives)

/-- On an element that is no unit the inverse is zero. -/
theorem inverse_zero (W : Words64) (a : lam.Lam) (u : ¬ IsUnit (elL 32 a)) :
    lam.inverse U64.Insts.Seed_engineLamWord a 32#usize ⦃ r => inL 32 UScalar.val r = 0 ⦄ := by
  have L := plain64.onL (n := 32) (by omega)
  unfold lam.inverse lam.inverse_loop
  refine spec_bind (low_spec plain64 a) fun k1 e1 => spec_bind (inverseK_spec _) fun k2 e2 => spec_bind (lift_spec L k2) fun r hr => ?_
  have z : elK k2 = elK k.K.ZERO := by
    rw [unit_L (by omega), not_not, elL_ev] at u
    rw [e2, e1 32 (by omega), show redL (by omega) (inL 32 UScalar.val a) = 0 from u, Ring.inverse_zero]
    exact (inK k1 k1 default default 0#usize).1.symm
  obtain rfl := elK_inj z
  have r0 : inL 32 UScalar.val r = 0 := by
    unfold inL ev sm
    refine sum_eq_zero fun i hi => ?_
    rw [hr i (mem_range.1 hi), bit, show wide k.K.ZERO.val = 0 by unfold k.K.ZERO; simp [wide, nats, Nat.ofDigits]]; simp
  refine spec_bind (Polys.steps_spec W 32#usize (by simp)) fun s hs => ?_
  refine index_loop _ (fun _ (r : Array U64 256#usize) => inL 32 UScalar.val r = 0) _ _ _ _ (by simp) r0 ?_ ?_
  · intro k it it' t _ e hI
    simp only [lam.inverse_loop.body, e, bind_tc_ok]
    step with sharpen_spec L (root_L _) as ⟨t', ht⟩
    exact ⟨_, rfl, ht.trans (mul_eq_zero_of_left hI _)⟩
  · intro it it' t e hI
    simp only [lam.inverse_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
theorem over_spec (W : Words64) (a : lam.Lam) {β : Type} {k : lam.Lam → Result β} {post : β → Prop}
    (h : ∀ o, elL 17 o * elL 17 a = (if IsUnit (elL 17 a) then 1 else 0) → k o ⦃ post ⦄) : (do
      let v ← lam.inverse U64.Insts.Seed_engineLamWord a check.prove.BITS
      let o ← lam.Lam.of U64.Insts.Seed_engineLamWord v check.prove.BITS
      k o) ⦃ post ⦄ := by
  have u' : IsUnit (elL 32 a) ↔ IsUnit (elL 17 a) := by
    rw [unit_L (by omega), ← red_down (n := 17) (by omega) (by omega), down_el, ← unit_L]
  rw [bits_eq]
  by_cases u : IsUnit (elL 17 a)
  swap
  · refine spec_bind (inverse_zero W a (mt u'.1 u)) fun v hv => spec_bind (lam_of_spec plain64 v 32#usize (by simp)) fun o ho => h o ?_
    rw [if_neg u, ← down_el o, show elL 32 o = 0 from ho.2.trans hv, map_zero, zero_mul]
  replace u' := u'.2 u
  refine spec_bind (inverse_spec plain64 W a 32#usize (by simp) (by simp) le_rfl (by rw [elL_ev] at u'; exact u')) fun v hv => ?_
  refine spec_bind (lam_of_spec plain64 v 32#usize (by simp)) fun o ho => h o ?_
  have e : elL 32 o = Ring.inverse (elL 32 a) := ho.2.trans (hv.trans (by rw [elL_ev]; rfl))
  rw [if_pos u, ← down_el, ← down_el, ← map_mul, e, Ring.inverse_mul_cancel _ u', map_one]

theorem powers17 (W : Words64) {e m} (he : IsSmall e m) :
    lam.Lam.powers e check.prove.BITS ⦃ z => z.val.map (elL 17) = (List.range m).map (zetaL m 17 ^ ·) ⦄ := by
  rw [bits_eq]
  refine spec_mono (lam_powers W e he 32#usize (by simp) (by simp)) fun z (hz : ArePowersL m 32 z.val) => List.ext_getElem (by simp [hz.1]) fun k h1 h2 => ?_
  rw [List.getElem_map, List.getElem_map, List.getElem_range, ← down_el, (hz.2 k _).2, map_pow, down_zeta he.1 (by omega)]

theorem _root_.Refine.SeedEngineFirm.Prove.star_weigh (W : Words64) {s : check.prove.Star} {y : Star} (h : IsStar s y) (fine : y.Ok)
    (hs : y.lin.length + y.rights.flatten.length + (y.lefts.map (·.2.2.length)).sum < cap)
    {c p st t i w j} (hc : IsPile (overTwo 17) c p) (hl : p.xw.length + y.rights.flatten.length < 2 ^ 39) (g : Gives st t i)
    (e : (overTwo 17).draw t (1 + upto y.lin.length 256) i = some (w, j)) (without : U64) :
    check.prove.Star.weigh s st c without ⦃ st' c' => IsPile (overTwo 17) c' (y.weigh w p) ∧ Gives st' t j ⦄ := by
  have I : Law := (Slots.levelsL W 2 (n := 17) (by omega) (by omega)).whole
  obtain ⟨em, m2, m8, -⟩ := small_facts h.1
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := hc
  have small := hs
  rw [cap] at small
  unfold check.prove.Star.weigh check.prove.Star.weigh_loop
  refine spec_bind (powers17 W h.1) fun z hz => spec_bind (div_ok _ _ (by omega)) fun count ec => ?_
  rw [vec_len_val, em, h.2.1.div (by omega)] at ec
  refine spec_bind (ceil_ok _ _ (by simp)) fun n en => spec_bind (add_ok W _ _ (by simp at en ⊢; omega)) fun k ek => ?_
  have ek : k.val = 1 + upto y.lin.length 256 := by simp at en ek; rw [ek, en, ec, upto]; omega
  refine spec_bind (I.draw st t i k _ w j (by rw [ek, upto]; omega) (by simp) g (ek ▸ e)) ?_
  rintro ⟨st', ω⟩ ⟨⟨v, ev, hv⟩, g'⟩
  have hω : ω.val.map (elL 17) = w := by simpa [ev] using hv.2
  have hw : w.length = 1 + upto y.lin.length 256 := (I.draws t 1 _ i w j e).1
  simp only [rule.ROW_WEIGHTS, rule.off]
  step
  simp only [Bool.false_eq_true, if_false, bind_tc_ok]
  refine spec_bind (vec_el hω _ (by simp; omega)) fun ζ hζ => spec_bind (powers_of_spec W I ζ) fun powers hp => ?_
  rw [show elL 17 ζ = w.getD 0 0 from hζ] at hp
  have hb : Weighted y.m w ⟨z, ω, powers⟩ := ⟨hz, hω, hp⟩
  refine spec_bind (vec_el hp _ (by simp)) fun a ha => spec_bind (vec_el hp _ (by simp)) fun a' ha' => spec_bind (plus17 _ _) fun q hq => ?_
  have hq : elL 17 q = 1 + w.getD 0 0 ^ 256 := by
    rw [hq, ha, ha', Check.Proof.getD_range_map, Check.Proof.getD_range_map, if_pos (by simp), if_pos (by simp), add_comm]; simp
  refine over_spec W q fun o ho => spec_bind (linear_spec W I h fine hs hb hw c.z) fun z' hz' => ?_
  rw [hq] at ho
  have l1 : c.x.val.length = p.xw.length := by simpa using congrArg List.length c3.2
  have l2 : c.y.val.length = p.yw.length := by simpa using congrArg List.length c4.2
  have count (l : List (List (Lam 17))) (n) : ((l.zipIdx n).flatMap fun r => (List.range r.1.length).map (unwound y w (elL 17 o) r.2)).length = l.flatten.length := by
    induction l generalizing n with
    | nil => rfl
    | cons a l ih => simp [ih]
  have ex : (y.weigh w p).xw = p.xw ++ y.rights.zipIdx.flatMap fun r => (List.range r.1.length).map (unwound y w (elL 17 o) r.2) := by
    refine congrArg _ (List.flatMap_congr fun r _ => List.map_congr_left fun b _ => ?_)
    rw [unwound, ho]
    split
    · rw [sub_self, zero_mul, zero_mul]; rfl
    · rw [sub_zero, one_mul]; rfl
  have ez : (y.weigh w p).z = p.z - ∑ k ∈ range y.lin.length, Star.point w k * y.lin.getD k 0 := rfl
  have ey : (y.weigh w p).yw = p.yw ++ y.rights.flatten := rfl
  refine spec_bind (Pₘ := fun r => IsPile (overTwo 17) r (y.weigh w p)) (rel_loop h.2.2.2 _ (fun pre (r : check.prove.Pile lam.Lam) =>
    r.x.val.map (elL 17) = p.xw ++ pre.zipIdx.flatMap (fun r => (List.range r.1.length).map (unwound y w (elL 17 o) r.2)) ∧
    r.y.val.map (elL 17) = p.yw ++ pre.flatten ∧ r.z = z') _ _ (by simp) _ ⟨c3.2.trans (by simp), c4.2.trans (by simp), rfl⟩ ?_ ?_)
    fun r hr => (spec_ok _).2 ⟨hr, g'⟩
  · rintro r it it' d a x pre rest e' lp - - nx ⟨k1, k2, k3⟩
    have l3 := congrArg List.length k1
    have l4 := congrArg List.length k2
    rw [List.length_map, List.length_append] at l3 l4
    rw [count] at l3
    have l5 : y.rights.flatten.length = pre.flatten.length + (x.length + rest.flatten.length) := by simp [e']
    simp only [check.prove.Star.weigh_loop.body, nx, bind_tc_ok]
    refine spec_bind (side_spec W I h fine hs hb hw o r (x := x) (by rw [e', ← lp]; simp [At]) d (by omega) (by omega)) fun d' hd =>
      (spec_ok _).2 ⟨_, rfl, ?_, by rw [hd.2.1, k2]; simp, hd.2.2.trans k3⟩
    rw [hd.1, k1, List.zipIdx_append, List.flatMap_append, List.append_assoc, ← lp]
    simp
  · rintro it it' d nx ⟨k1, k2, k3⟩
    simp only [check.prove.Star.weigh_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, c1, c2, ⟨fun _ _ => trivial, k1.trans ex.symm⟩, ⟨fun _ _ => trivial, k2⟩, ⟨trivial, ?_⟩, ?_, ?_⟩
    · rw [k3, ez, ← c5.2]; exact hz'
    · rw [ex, ey, List.length_append, List.length_append, count, c6]
    · rw [ex, List.length_append, count]; omega

end Refine.SeedEngineFirm.Prove.Stars
