import Refine.MoulinMajorityFull.Proof.AuditRowsSum
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.FieldKpAt
import Refine.MoulinMajorityFull.Proof.PackedCheckWeightsCode
import Rust.MoulinMajorityFull.Funs.PackedProducts
open Moulin MoulinMajority MoulinMajority.Check moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

def zZ : Check.Kp := ofCoords ![0, 1, 0, 0, 0, 0, 0, 0]

theorem mul_zZ (a : Fin 8 → Moulin.Fp) : ofCoords a * zZ = ofCoords ![7 * a 7, a 0, a 1, a 2, a 3, a 4, a 5, a 6] := by
  rw [zZ, Run.elem4_mul]; congr 1; funext i; fin_cases i <;> simp [Run.folded', Fin.sum_univ_eight, mul_comm]

theorem times_z_spec {x : field.Kp} {v : Check.Kp} (hx : Check.Is4 x v) (c : Usize) :
    packed.products.times_z x c ⦃ r => Check.Is4 r (zZ ^ c.val * v) ⦄ := by
  unfold packed.products.times_z packed.products.times_z_loop
  refine Check.span_loop _ (fun j (o : field.Kp) => Check.Is4 o (zZ ^ j * v)) _ _ _ _ (Nat.zero_le _)
    ⟨hx.1, by rw [hx.2]; simp⟩ ?_ ?_
  · rintro i it it' o - hlt e1 ho
    simp only [packed.products.times_z_loop.body, e1, bind_tc_ok]
    step as ⟨f, ef⟩
    simp only [field.Fp.residue, bind_tc_ok]
    have hs7 : FpOk 7#u64 := by unfold FpOk; simp [Moulin.P]
    step with fp_mul_spec f 7#u64 (ef ▸ kpok_get ho.1 7 (by decide)) hs7 as ⟨f2, hf2, ef2⟩
    step as ⟨a0, e0⟩; step as ⟨a1, e1⟩; step as ⟨a2, e2⟩; step as ⟨a3, e3⟩; step as ⟨a4, e4⟩; step as ⟨a5, e5⟩; step as ⟨a6, e6⟩
    subst e0 e1 e2 e3 e4 e5 e6
    refine ⟨_, rfl, kpok_make hf2 (kpok_get ho.1 0 (by decide)) (kpok_get ho.1 1 (by decide)) (kpok_get ho.1 2 (by decide))
      (kpok_get ho.1 3 (by decide)) (kpok_get ho.1 4 (by decide)) (kpok_get ho.1 5 (by decide)) (kpok_get ho.1 6 (by decide)), ?_⟩
    have hv : kpOf o = ofCoords (Check.coords (kpOf o)) := by simp [ofCoords]
    rw [kpOf_make, pow_succ zZ i.val, mul_right_comm, ← ho.2, hv, mul_zZ]
    have g3 : fpOf f = Check.coords (kpOf o) 7 := by rw [ef]; exact coords_idx o 7 (by decide)
    have g7 : fpOf 7#u64 = 7 := by unfold fpOf; rfl
    congr 1; funext j
    fin_cases j
    · show fpOf f2 = 7 * Check.coords (kpOf o) 7
      rw [ef2, g3, g7, mul_comm]
    all_goals exact coords_idx o _ (by decide)
  · rintro it it' o e1 ho
    simp only [packed.products.times_z_loop.body, e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
theorem tail_columns_spec (k2 a count : Usize) (hk : 0 < k2.val) (hb : a.val + count.val < 2 ^ 31) :
    packed.products.tail_columns k2 a count ⦃ v => v.val.map (·.val) = (List.range count.val).map fun i => (a.val + i) % k2.val ⦄ := by
  unfold packed.products.tail_columns packed.products.tail_columns_loop
  have hbig := Audit.usize_big
  refine Check.span_loop _ (fun j (v : alloc.vec.Vec Usize) => v.val.map (·.val) = (List.range j).map fun i => (a.val + i) % k2.val)
    _ _ _ _ (Nat.zero_le _) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro i it it' v - hlt e1 hv
    simp only [packed.products.tail_columns_loop.body, e1, bind_tc_ok]
    have hvl : v.val.length = i.val := by have := congrArg List.length hv; simpa using this
    step as ⟨i1, ei1⟩
    step as ⟨i2, ei2⟩
    step as ⟨v1, ev1⟩
    refine ⟨v1, rfl, ?_⟩
    rw [ev1, List.map_append, hv, List.range_succ, List.map_append]
    simp [ei2, ei1]
  · rintro it it' v e1 hv
    simp only [packed.products.tail_columns_loop.body, e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem sub_x_loop {x : Slice field.Kp} {columns : Slice Usize} {k1 k2 m : ℕ} {X : ℕ → Check.Kp} {col : ℕ → ℕ}
    (hx : Check.Tab Check.Is4 x.val (k1 * k2) X) (hc : columns.val.map (·.val) = (List.range m).map col)
    (hcol : ∀ o < m, col o < k2) {k2U widthU k1U : Usize} (hk2 : k2U.val = k2) (hw : widthU.val = m) (hk1 : k1U.val = k1)
    (hb : k1 * k2 < 2 ^ 31) (hm : k1 * m < 2 ^ 31) {xs0 : secret.Secret (alloc.vec.Vec field.Kp)}
    (h0 : (show alloc.vec.Vec field.Kp from xs0).val = []) :
    packed.products.sub_lists_loop0 ⟨0#usize, k1U⟩ x columns k2U widthU xs0 ⦃ xs =>
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from xs).val (k1 * m) fun p => X (k2 * (p / m) + col (p % m)) ⦄ := by
  have hbig := Audit.usize_big
  have hcl : columns.val.length = m := by have := congrArg List.length hc; simpa using this
  unfold packed.products.sub_lists_loop0
  refine Check.span_loop _ (fun j (xs : secret.Secret (alloc.vec.Vec field.Kp)) =>
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from xs).val (j * m) fun p => X (k2 * (p / m) + col (p % m))) _ _ _ _
    (Nat.zero_le _) (by rw [h0]; simpa using Check.Tab.nil (R := Check.Is4) _) ?_ ?_
  · rintro j it it' xs - hlt e1 hxs
    have hj : j.val < k1 := by omega
    simp only [packed.products.sub_lists_loop0.body, e1, bind_tc_ok]
    unfold packed.products.sub_lists_loop0_loop0
    refine spec_bind (Pₘ := fun xs' : secret.Secret (alloc.vec.Vec field.Kp) =>
        Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from xs').val ((j.val + 1) * m) fun p => X (k2 * (p / m) + col (p % m)))
      (Check.span_loop _ (fun o (ys : secret.Secret (alloc.vec.Vec field.Kp)) =>
        Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from ys).val (j.val * m + o) fun p => X (k2 * (p / m) + col (p % m)))
        _ _ _ _ (Nat.zero_le _) (by simpa using hxs) ?_ ?_) fun xs' h' => (spec_ok _).2 ⟨_, rfl, h'⟩
    · rintro o it2 it2' ys - hlt2 e2 hys
      have ho : o.val < m := by omega
      have hyl : ys.val.length = j.val * m + o.val := hys.len
      simp only [packed.products.sub_lists_loop0_loop0.body, e2, bind_tc_ok]
      have hcolo : (columns.val[o.val]'(by omega)).val = col o.val := by
        have := congrArg (·[o.val]?) hc
        simp [ho, hcl] at this
        exact this
      have hidx : k2 * j.val + col o.val < k1 * k2 := by
        have := hcol o.val ho
        have : k2 * j.val + k2 ≤ k1 * k2 := by nlinarith
        omega
      step as ⟨i, ei⟩
      step as ⟨i1, ei1⟩
      step as ⟨i2, ei2⟩
      step with Check.tab_slice x i2 hx (by rw [ei2, ei, ei1, hcolo, hk2]; exact hidx) as ⟨f, hf⟩
      have hjm : j.val * m + o.val < k1 * m := by nlinarith
      step with Audit.secret_push _ ys f (by omega) as ⟨ys1, eys1⟩
      refine ⟨ys1, rfl, ?_⟩
      show Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from ys1).val (j.val * m + (o.val + 1)) _
      rw [eys1, ← Nat.add_assoc]
      refine hys.push ⟨hf.1, ?_⟩
      rw [hf.2, ei2, ei, ei1, hcolo, hk2]
      have hm0 : 0 < m := by omega
      rw [show (j.val * m + o.val) / m = j.val by rw [mul_comm, Nat.mul_add_div hm0, Nat.div_eq_of_lt ho, add_zero],
        show (j.val * m + o.val) % m = o.val by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ho]]
    · rintro it2 it2' ys e2 hys
      simp only [packed.products.sub_lists_loop0_loop0.body, e2, bind_tc_ok]
      rw [hw] at hys
      exact (spec_ok _).2 ⟨_, rfl, by rw [Nat.add_mul, one_mul]; exact hys⟩
  · rintro it it' xs e1 hxs
    simp only [packed.products.sub_lists_loop0.body, e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hk1, mul_comm] at hxs; rw [mul_comm]; exact hxs⟩
theorem sub_y_loop {tail : Slice field.Kp} {k1 k2 m : ℕ} {T : ℕ → Check.Kp} (ht : Check.Tab Check.Is4 tail.val m T)
    {a k2U widthU c : Usize} (hk2 : k2U.val = k2) (hw : widthU.val = m) (hc : c.val < 8) (hk : 0 < k2)
    (hat : a.val + m ≤ k1 * k2) (hmk : m ≤ k2) (hb : k1 * k2 < 2 ^ 31) {ys0 : secret.Secret (alloc.vec.Vec field.Fp)}
    (h0 : Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from ys0).val (k1 * m) fun _ => 0) :
    packed.products.sub_lists_loop1 ⟨0#usize, tail.len⟩ a tail c k2U widthU ys0 ⦃ ys =>
      Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from ys).val (k1 * m) fun p =>
        if p / m = (a.val + p % m) / k2 then Check.coords (T (p % m)) ⟨c.val, hc⟩ else 0 ⦄ := by
  have hbig := Audit.usize_big
  have htl := ht.len
  have hm0 : m ≤ k1 * k2 := by omega
  unfold packed.products.sub_lists_loop1
  refine Check.span_loop _ (fun i (ys : secret.Secret (alloc.vec.Vec field.Fp)) =>
      Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from ys).val (k1 * m) fun p =>
        if p / m = (a.val + p % m) / k2 ∧ p % m < i then Check.coords (T (p % m)) ⟨c.val, hc⟩ else 0) _ _ _ _
    (Nat.zero_le _) (h0.congr fun p _ => by simp) ?_ ?_
  · rintro i it it' ys - hlt e1 hys
    have hi : i.val < m := by simpa [htl] using hlt
    have hmpos : 0 < m := by omega
    simp only [packed.products.sub_lists_loop1.body, e1, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨pl, epl⟩
    step with Check.tab_slice tail i ht hi as ⟨f, hf⟩
    step as ⟨f1, ef1⟩
    step as ⟨i1, ei1⟩
    have hpiece : i1.val < k1 := by
      rw [ei1, epl, hk2]; exact (Nat.div_lt_iff_lt_mul hk).2 (by omega)
    have hm1 : m ≤ k1 * k2 := by omega
    have hmk1 : m * k1 ≤ k1 * k2 := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hmk
    have hb2 : widthU.val * i1.val ≤ Usize.max := by
      rw [hw]; have : m * i1.val ≤ m * k1 := Nat.mul_le_mul_left _ hpiece.le
      omega
    step as ⟨i2, ei2⟩
    have hb3 : i2.val + i.val ≤ Usize.max := by
      rw [ei2, hw]; have : m * i1.val + m ≤ m * k1 := by nlinarith
      omega
    step as ⟨i3, ei3⟩
    have hi3 : i3.val = m * ((a.val + i.val) / k2) + i.val := by rw [ei3, ei2, ei1, epl, hw, hk2]
    have hi3l : i3.val < k1 * m := by
      rw [hi3]; have : m * ((a.val + i.val) / k2) + m ≤ k1 * m := by nlinarith
      omega
    step as ⟨old, back, eold, eback⟩
    refine ⟨back f1, rfl, ?_⟩
    rw [eback, alloc.vec.Vec.set_val_eq]
    have hdiv : i3.val / m = (a.val + i.val) / k2 := by rw [hi3, Nat.mul_add_div hmpos, Nat.div_eq_of_lt hi, add_zero]
    have hmod : i3.val % m = i.val := by rw [hi3, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    refine hys.set ⟨?_, ?_⟩ fun q _ hq => ?_
    · rw [ef1]; exact hf.1 ⟨c.val, by simpa [hf.1] using hc⟩
    · rw [hdiv, hmod, if_pos ⟨rfl, Nat.lt_succ_self _⟩, ef1, ← hf.2, coords_kpOf]; rfl
    · have hne : ¬ (q / m = (a.val + q % m) / k2 ∧ q % m = i.val) := fun ⟨e1, e2⟩ => hq (by
        calc q = m * (q / m) + q % m := (Nat.div_add_mod q m).symm
          _ = m * ((a.val + i.val) / k2) + i.val := by rw [e1, e2]
          _ = i3.val := hi3.symm)
      by_cases hq1 : q / m = (a.val + q % m) / k2 ∧ q % m < i.val
      · rw [if_pos hq1, if_pos ⟨hq1.1, by omega⟩]
      · rw [if_neg hq1, if_neg]
        rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | h2
        · exact hq1 ⟨h1, h2⟩
        · exact hne ⟨h1, h2⟩
  · rintro it it' ys e1 hys
    simp only [packed.products.sub_lists_loop1.body, e1, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hys.congr fun p hp => ?_⟩
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h] at hp
      · exact h
    simp only [Slice.len_val, htl, Nat.mod_lt _ hmpos, and_true]
end Refine.MoulinMajorityFull.Packed
