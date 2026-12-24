import Refine.MoulinMajorityFull.Proof.PackedGivenTable
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Finset Refine.MoulinMajorityFull
variable [X : Rust.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

omit [X : Rust.Ext] in
theorem table_outer_spec (L : Laws I m) (seats : Slice U8) (at' : Slice F) (f count width : Usize)
    (hc : count.val = seats.val.length) (hw : width.val = at'.val.length) (ha : Goods L at'.val)
    (hf : f.val ≤ seats.val.length) (hcm : count.val ≤ 256) (hwm : width.val ≤ 256) (seat_points : alloc.vec.Vec F)
    (hsp : seat_points.val.map L.val = numL (seats.val.map (·.val))) (gsp : Goods L seat_points.val)
    (weights : alloc.vec.Vec F) (gW : Goods L weights.val)
    (hWl : weights.val.length = count.val * count.val * width.val)
    (hN : count.val * count.val * width.val ≤ Usize.max)
    (hW : weights.val.map L.val = List.replicate (count.val * count.val * width.val) 0) :
    packed.given.GivenTable.new_loop0 I ⟨0#usize, count⟩ seats at' f count width seat_points weights
      ⦃ r => Goods L r.val ∧ r.val.map L.val = tableL (seats.val.map (·.val)) (at'.val.map L.val) f.val ⦄ := by
  unfold packed.given.GivenTable.new_loop0
  refine Turns.span_loop _ (fun p (r : alloc.vec.Vec F) => Goods L r.val ∧ r.val.length = count.val * count.val * width.val ∧
    r.val.map L.val = fillL (count.val * count.val * width.val) (width.val * (count.val * p))
      (tabEntry (seats.val.map (·.val)) (at'.val.map L.val) f.val)) _ _ _ _ (by simp)
    ⟨gW, hWl, by rw [hW]; unfold fillL; simp [List.map_const']⟩ ?_ ?_
  · intro g it it' r hg en ⟨I1, I2, I3⟩
    have hgc : g.val < count.val := hg
    simp only [packed.given.GivenTable.new_loop0.body, en, bind_tc_ok, alloc.vec.Vec.deref]
    obtain ⟨⟨p1⟩, ep1, hp1⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec I.coremarkerCopyInst.cloneInst at'
      fun x _ => L.clone x)
    simp only [ep1, bind_tc_ok]
    subst hp1
    step with zero_parties_spec seats f g (by omega) hf (by scalar_tac) as ⟨v, hv⟩
    step with points_numbers_spec L (Slice.from v.val (by scalar_tac)) as ⟨zs, gzs, hzs⟩
    step with vec_extend_spec I.coremarkerCopyInst.cloneInst L.clone ⟨at'⟩ (Slice.from zs.val (by scalar_tac))
      (by
        have h1 := congrArg List.length hzs; simp [numL, Slice.from_val] at h1
        have h2 : v.val.length ≤ seats.val.length := by rw [hv]; simp
        simp only [Slice.from_val]
        change at'.val.length + zs.val.length ≤ Usize.max
        scalar_tac)
      as ⟨p2, hp2⟩
    have gp2 : Goods L p2.val := by
      rw [hp2]; intro x hx; rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact ha x hx
      · exact gzs x (by simpa [Slice.from_val] using hx)
    have hp2v : p2.val.map L.val = at'.val.map L.val ++
        (((seats.val.map (·.val)).rotate g.val).take f.val).map (Nat.cast : ℕ → ZMod m) := by
      rw [hp2, List.map_append]
      have : zs.val.map L.val = numL ((v.val).map (·.val)) := by simpa [Slice.from_val] using hzs
      simp only [Slice.from_val] at this ⊢
      rw [this, hv, numL, List.map_take, List.map_rotate]; rfl
    step with denominators_code_spec L (Slice.from p2.val (by scalar_tac)) (by simpa [Slice.from_val] using gp2)
      as ⟨bl, gbl, hbl⟩
    simp only [Slice.from_val] at hbl
    step with table_middle_spec L seats at' f count width hc hw seat_points hsp gsp g hgc hcm p2 hp2v gp2 bl hbl gbl
      r I1 I2 hN (by simpa using I3) as ⟨r', g', l', e'⟩
    exact ⟨_, rfl, g', l', e'⟩
  · intro it it' r en ⟨I1, I2, I3⟩
    simp only [packed.given.GivenTable.new_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, I1, ?_⟩
    rw [I3, tableL_eq, ← fillL_all]
    simp only [List.length_map, hc, hw]
    congr 1; ring

omit [X : Rust.Ext] in
theorem table_new_code_spec (L : Laws I m) (seats : Slice U8) (at' : Slice F) (f : Usize)
    (ha : Goods L at'.val) (hf : f.val ≤ seats.val.length) (hm : seats.val.length ≤ 256) (hw : at'.val.length ≤ 256) :
    packed.given.GivenTable.new I seats at' f ⦃ T => T.count.val = seats.val.length ∧ T.width.val = at'.val.length ∧
      T.f = f ∧ Goods L T.weights.val ∧
      T.weights.val.map L.val = tableL (seats.val.map (·.val)) (at'.val.map L.val) f.val ⦄ := by
  unfold packed.given.GivenTable.new
  step with points_numbers_spec L seats as ⟨sp, gsp, hsp⟩
  have hcc : seats.val.length * seats.val.length ≤ 65536 := Nat.mul_le_mul hm hm |>.trans (by norm_num)
  have hccw : seats.val.length * seats.val.length * at'.val.length ≤ 16777216 :=
    (Nat.mul_le_mul hcc hw).trans (by norm_num)
  step as ⟨i, hi⟩
  have him : i.val * (Slice.len at').val ≤ Usize.max := by rw [hi]; simp; scalar_tac
  step as ⟨i1, hi1⟩
  obtain ⟨z, ez0, gz, ez⟩ := spec_imp_exists L.zero
  simp only [ez0, bind_tc_ok]
  step with alloc.vec.from_elem_spec _ z i1 (L.clone z) as ⟨w, hwv, hwl⟩
  have hi1' : i1.val = seats.val.length * seats.val.length * at'.val.length := by rw [hi1, hi]; simp
  step with table_outer_spec L seats at' f (Slice.len seats) (Slice.len at') (by simp) (by simp) ha hf (by simpa using hm)
    (by simpa using hw) sp hsp gsp w
    (fun x hx => by rw [hwv] at hx; rw [List.eq_of_mem_replicate hx]; exact gz)
    (by rw [hwv, List.length_replicate, hi1']; simp) (by simp; scalar_tac) (by rw [hwv, List.map_replicate, ez, hi1']; simp)
    as ⟨r, gr, er⟩
  exact ⟨by simp, by simp, gr, er⟩
end Refine.MoulinMajorityFull.Packed
