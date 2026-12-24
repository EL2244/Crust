import Refine.SeedEngine.Proof.Dot.Weigh
/-! # Further parts of a place -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

open Classical in
theorem ringNe_eq (a b : Ring) :
    core.cmp.PartialEq.ne.trait_default program.Ring.Insts.CoreCmpPartialEqRing a b = ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, ringEq_eq]
theorem degree_of (T : keys.Terms) : Degree (degreeOf T) := by
  unfold degreeOf degree Degree
  split_ifs <;> simp

theorem furthers_holds : Furthers := by
  intro W s t a w hc
  have M := umax W
  constructor
  · intro T panel j slot d y hw e hr hd ty z
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
    have hm := degree_of T
    unfold terms.further
    rcases hr with hr | hr
    · rw [hr] at hd
      obtain ⟨l, x, rfl, rfl, p⟩ := bits_of hd ty
      have hL := lies_weight hm panel j slot
      have row : Row (degreeOf T) (weightE T panel j slot) w.row := fun k hk => by rw [hw.row]; simp [hk]
      have em : w.m.val = degreeOf T := hw.place.2.2
      have := hm.bounds
      rw [cap_eq] at hc
      simp only [hr, ringNe_eq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, if_true, bind_tc_ok]
      step as ⟨n, hn⟩
      refine spec_bind (fromElem_spec _ _ rfl n) fun o ho => ?_
      have ho : o.slice.val = List.replicate n.val 0#u64 := ho
      have lo : o.slice.val.length = (t.count.val + 63) / 64 := by rw [ho, List.length_replicate]; omega
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      refine spec_bind (point_spec s a lt) fun d hd => ?_
      rw [hd, e]
      simp only [store.Data.words, bind_tc_ok]
      refine spec_bind (add_plain_spec o.slice l.deref w.row w.m (by omega) (by rw [deref_val, p.1, lo, em])) fun r ⟨g1, g2⟩ => ?_
      have lr : (alloc.vec.Vec.deref ⟨r⟩).val = r.val := deref_val _
      refine spec_bind (put_bits_spec W _ _ _ (by simp) (by rw [lr]; omega) (by omega)) fun b hb => ?_
      refine spec_bind (wipe_words _) fun _ _ => spec_ok _ |>.2 ?_
      refine ⟨by simpa using congrArg List.length hb, ?_⟩
      simp only [z, Vec.scale, Vec.low, Vec.ks, List.map_map, bitsOf]
      rw [p.eq, List.map_map]
      refine congrArg _ (List.map_congr_left fun i hi => ?_)
      have hi := List.mem_range.1 hi
      have := g2 i (by omega)
      rw [em, pr_plain hm hL row, lo, ho, bit_zeros, bitK_false, zero_add, deref_val] at this
      rw [hb, with_capacity_val, bytes_nil, List.nil_append, testBit_le (by omega), lr]
      exact this.symm
    · simp only [hr, ringNe_eq, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, if_true, if_false, bind_tc_ok]
      refine spec_bind (point_spec s a lt) fun d' hd' => ?_
      rw [hd', e]
      simp only [terms.weighed, ringEq_eq, reduceCtorEq, decide_false, Bool.false_eq_true, if_false, bind_tc_ok]
      rw [hr] at hd
      have := weigh_spec W (.inl rfl) hc hd ty (m' := 0) (n' := 0) (d' := .None) (v := .none) trivial (.inl ⟨rfl, rfl⟩) w.k w.residue
        (b := weightsAt T panel j slot) hw.k hw.residue
      exact this
  · rintro x L hr ⟨c, l, e, rl, rfl⟩ hw
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
    unfold terms.further
    simp only [hr, ringNe_eq, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, if_true, bind_tc_ok]
    refine spec_bind (point_spec s a lt) fun d' hd' => ?_
    rw [hd', e]
    simp only [terms.weighed, ringEq_eq, decide_true, if_true, bind_tc_ok]
    refine spec_mono (weighShort_spec W hw l (mask := .None) (by simpa using c) rl rfl) ?_
    rintro _ ⟨v, rfl, rv, ev⟩
    refine ⟨v, rfl, rv, ev.trans (List.ext_getElem (by simp) fun i h1 h2 => by simp)⟩

end Refine.SeedEngine.Batch.Proof.Dots
