import Refine.SeedEngine.Proof.Check.Values
import Refine.SeedEngine.Proof.Check.Facts
/-! # The tested wires -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Checks R} {good : T → Prop} {el : T → R}
variable {P : Plan} {f : Folds}

/-- After the last level the first entries are those of x and y. -/
theorem last_entry {c σ} (hf : All.Blocks C P f) (hc : Sides C P f good el f.blocks.val.length c σ) (h0 : f.blocks.val ≠ []) (x) :
    0 < c.x.val.length ∧ ((σ.main x).laid C 1).X () 0 = (c.x.val.map el).getD 0 0 ∧ ((σ.main x).laid C 1).Y () 0 = (c.y.val.map el).getD 0 0 ∧
      ((σ.main x).laid C 1).Z () = el c.z := by
  have w : ¬ Waits f f.blocks.val.length := fun w => by
    rcases w.2 with e | ⟨e, s⟩
    · exact h0 (List.eq_nil_of_length_eq_zero e)
    · have := ((hf.split s).2.2 h0).1; omega
  have e1 : c.groups.entries.val = [] := List.eq_nil_of_length_eq_zero (by simpa [w] using hc.grouped.2.1)
  have e2 : c.first.val = [] := List.eq_nil_of_length_eq_zero (by simpa [w] using hc.first)
  obtain ⟨x0, ex, ey, ez, e, -⟩ := hc.folded h0 x
  have := first_entry (C := C) (σ.main x) (by rw [(e e2).1, leftLanes, e1]; rfl)
  exact ⟨List.length_pos_iff.2 x0, ex ▸ this.1, ey ▸ this.2, ez⟩
theorem lines_lt (hP : Regular P) (hf : FoldsOk C P f) : f.small.val.length < cap ∧ f.whole.val.length < cap := by
  have := hP.lengths.2.2.2.1
  have a := hf.small.length_le.trans (List.length_filter_le ..)
  have b := hf.whole.length_le.trans (List.length_filter_le ..)
  rw [nats_length, List.length_range] at a b
  omega

theorem _root_.Refine.SeedEngine.Batch.Check.FoldsOk.places (hf : FoldsOk C P f) (hP : Regular P) : All.Places C P f where
  lengths := ⟨(lines_lt hP hf).1, (lines_lt hP hf).2, by have := hf.further.1; have := hP.slots_bounds; rw [cap_eq]; omega⟩
  last := by
    have := hf.last
    split <;> rename_i e <;> rw [e] at this
    · exact this
    · obtain ⟨h0, w, ⟨hp, kind, ring, count, -⟩, -⟩ := this
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, pub, -, -, -, k⟩ := hP.steps _ hp
      rw [kind] at k
      obtain ⟨u, eu⟩ := Option.isSome_iff_exists.1 k.1.2.2
      exact ⟨h0, w, hp, u, eu, ring ▸ count ▸ (pub u eu).1⟩

theorem tested_spec (W : Words64) {B : check.Big T} (h : LevelLaws C good el B) (hb : All.Blocks C P f) (hf : All.Places C P f) {s x} (hs : Stands P s x)
    {c σ} (hc : Sides C P f good el f.blocks.val.length c σ) (ho : OpenThere P f x) :
    check.Side.tested B c P f s ⦃ r => ∃ y, Are good el r.val y ∧ y.length = testedCount f ∧ Side.tested C P f σ x = C.wrap y ⦄ := by
  obtain ⟨gz, gx, gy, go, gf⟩ := hc.goods
  have I := h.whole
  have big := umax W
  have lo : c.others.val.length = f.further.val.length := by rw [← hc.others.2, ← List.length_map (f := el), hc.others.1, List.length_map]
  have := hf.lengths
  rw [cap_eq] at this
  have last := hf.last
  unfold check.Side.tested
  refine spec_bind (add_ok W _ _ (by simp; omega)) fun i1 _ => ?_
  split
  · next e =>
    rw [e] at last
    refine spec_bind (add_ok W _ _ (by simp; omega)) fun i4 e4 => ?_
    have lorder : (order f).length = i4.val := by rw [order, List.length_append, nats_length, nats_length]; simpa using e4.symm
    split
    · next k =>
      have k : order f ≠ [] := List.ne_nil_of_length_pos (by rw [lorder]; simpa using k)
      refine spec_bind (I.dot' (a := c.x.deref) (b := c.y.deref) (are_self (by simpa using gx)) (are_self (by simpa using gy))
        (by simpa using hc.lengths.1)) fun t ht => spec_bind (I.minus' ht ⟨gz, rfl⟩) fun t1 ht1 => ?_
      refine spec_bind (alloc.vec.Vec.push_spec _ t1 (by simp; omega)) fun o eo => ?_
      refine spec_mono (extend_spec' _ I.clone o c.others.deref (by simp [eo]; omega)) fun r er => ?_
      have m := hc.main x.points
      dsimp only at m
      rw [if_pos last] at m
      refine ⟨_, ?_, ?_, by simp only [Side.tested, e, if_neg k]; rfl⟩
      · rw [er, eo, List.map_cons, ← m, ← hc.others.1]
        simpa using (are_nil.push ht1).append (are_self go)
      · simp [testedCount, e, k, hc.others.2, Nat.add_comm]
    · next k =>
      have k : order f = [] := List.eq_nil_of_length_eq_zero (by rw [lorder]; simpa using k)
      exact (spec_ok _).2 ⟨[], are_nil, by simp [testedCount, e, k], by simp only [Side.tested, e, if_pos k]⟩
  · next a e =>
    obtain ⟨m, p⟩ := a
    rw [e] at last
    obtain ⟨h0, -, hp, u, eu, hu, ru, cu, np⟩ := last
    dsimp only at hp eu ⊢
    replace eu : (step P p.val).public = some u := eu
    rw [alloc.vec.Vec.index_slice_index]
    refine spec_bind (step_at p hp) fun st est => ?_
    subst est
    have there : (x.publics u.val).There := by have := ho _ e; rwa [shownAt, eu] at this
    obtain ⟨x0, eX, eY, eZ⟩ := last_entry hb hc h0 x.points
    have := hc.lengths.1
    simp only [eu]
    refine spec_bind (public_is hs u hu np) fun d hd => ?_
    rw [ru, cu] at hd
    refine spec_bind (I.of _ _ _ _ _ hd there) fun v hv => spec_bind (slice_is hv.1 0#usize (by simp [hv.2])) fun a ha => ?_
    refine spec_bind (vec_at (are_self (el := el) gx) 0#usize (by simpa using x0)) fun t ht => spec_bind (I.minus' ht ha) fun t1 ht1 => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ t1 (by simp; omega)) fun o eo => ?_
    refine spec_bind (vec_at (are_self (el := el) gy) 0#usize (by simp; omega)) fun t2 ht2 => spec_bind (I.times' ha ht2) fun t3 ht3 => ?_
    refine spec_bind (I.minus' ht3 ⟨gz, rfl⟩) fun t4 ht4 => ?_
    refine spec_mono (alloc.vec.Vec.push_spec _ t4 (by simp [eo]; omega)) fun r er => ?_
    refine ⟨_, by rw [er, eo]; exact (are_nil.push ht1).push ht4, by simp [testedCount, e], ?_⟩
    simp only [Side.tested, e, List.map_cons, List.map_nil, Triple.tested, if_true, eX, eY, eZ, shownAt, eu, Option.elim]
    rfl

end Refine.SeedEngine.Batch.Check.Proof
