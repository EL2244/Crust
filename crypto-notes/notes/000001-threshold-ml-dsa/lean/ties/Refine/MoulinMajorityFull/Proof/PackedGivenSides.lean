import Refine.MoulinMajorityFull.Proof.PackedGivenGaveLoops
import Refine.MoulinMajorityFull.Proof.PackedGivenSidesBase
open Rust Moulin MoulinMajority.Check
open moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Finset MoulinMajority Refine.MoulinMajorityFull
theorem sides_loop_spec (shows : Slice Reveal) (held : Slice (alloc.vec.Vec U8)) (k : Usize)
    (xs : List (List Fp)) (hxs : xs.length = shows.val.length) (hh : held.val.length = shows.val.length)
    (hpk : ∀ i (h1 : i < held.val.length) (h2 : i < xs.length),
      bytes (held.val[i]).val = pack [(false, (xs[i]).length)] (ofP fun y => (xs[i]).getD y 0))
    (hxl : ∀ i (h1 : i < shows.val.length) (h2 : i < xs.length), (xs[i]).length = k.val * (shows.val[i]).covers.val.length)
    (hmix : ∀ i (h1 : i < shows.val.length) (h2 : i < xs.length), (shows.val[i]).kind = .Mixed →
      (xs[i]).length % (ceilDiv 256 k.val * k.val) = 0)
    (hk : 2 ≤ k.val) (hk' : k.val ≤ 63) (hsum : (xs.map List.length).sum ≤ 2 ^ 23)
    (sides : Std.Array (alloc.vec.Vec field.Fp) 3#usize) (hs0 : SidesIs sides (sidesL k.val [] [])) :
    packed.given.given_sides_loop ⟨0#usize, Slice.len shows⟩ shows held k sides true ⦃ r =>
      SidesIs r.1 (sidesL k.val shows.val xs) ∧ (r.2 = true ↔ rootedL shows.val xs) ⦄ := by
  unfold packed.given.given_sides_loop
  have hU : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  refine Turns.span_loop _ (fun p (st : Std.Array (alloc.vec.Vec field.Fp) 3#usize × Bool) =>
    SidesIs st.1 (sidesL k.val (shows.val.take p) (xs.take p)) ∧ (st.2 = true ↔ rootedL (shows.val.take p) (xs.take p))) _ _ _ _ (by simp)
    ⟨by simpa using hs0, by simp [rootedL]⟩ ?_ ?_
  · rintro i it it' ⟨sides, rooted⟩ hi en ⟨I1, I2⟩
    dsimp only at I1 I2
    have hil : i.val < shows.val.length := by simpa using hi
    have hix : i.val < xs.length := by omega
    have hih : i.val < held.val.length := by omega
    have hSl := sidesL_len k.val shows.val xs hxs i.val (by omega)
    have hsumi : ((xs.take i.val).map List.length).sum ≤ (xs.map List.length).sum :=
      List.Sublist.sum_le_sum ((List.take_sublist _ _).map _) (by simp)
    have hnx := hxl i.val hil hix
    have hsn : (xs[i.val]).length ≤ 2 ^ 23 := le_trans (List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hix))) hsum
    simp only [packed.given.given_sides_loop.body, en, bind_tc_ok]
    step as ⟨v, hv⟩
    have hvb : bytes v.val = pack [(false, (xs[i.val]).length)] (ofP fun y => (xs[i.val]).getD y 0) := by rw [hv]; exact hpk _ hih hix
    have hvl : v.val.length = Form.size [(false, (xs[i.val]).length)] := by
      have := congrArg List.length hvb; rwa [bytes_length, pack_length_size] at this
    have hfs : Form.size [(false, (xs[i.val]).length)] ≤ 2 ^ 26 := by rw [Bits.size_one]; simp [width]; omega
    step with Bits.read_p (alloc.vec.Vec.deref v) (by simpa [Code.deref_val] using hvl) (by simp [Code.deref_val]; omega)
      as ⟨x, hx⟩
    rw [Code.deref_val, hvb, Bits.holdsP_pack] at hx
    obtain ⟨gx, ex⟩ := holdsP_vals hx
    have hxlen : x.val.length = (xs[i.val]).length := by have := congrArg List.length ex; simpa using this
    step as ⟨s1, hs1⟩
    have hs1' : s1 = shows.val[i.val] := hs1
    subst hs1'
    simp only [Reveal.len, bind_tc_ok]
    have hkl : k.val * (alloc.vec.Vec.len (shows.val[i.val]).covers).val ≤ Usize.max := by simp; rw [← hnx]; omega
    step as ⟨i2, hi2⟩
    have htr : alloc.vec.Vec.truncate Global x i2 = ok x := by
      unfold alloc.vec.Vec.truncate; simp [List.take_of_length_le (show x.val.length ≤ i2.val by rw [hi2, hxlen, hnx]; simp)]
    rw [htr, bind_tc_ok]
    step as ⟨s2, hs2⟩
    have hs2' : s2 = shows.val[i.val] := hs2
    subst hs2'
    rw [kind_eq_square, bind_tc_ok]
    have hsucc := sidesL_take_succ k.val shows.val xs i.val hil hix
    have rsucc := rootedL_take_succ shows.val xs i.val hil hix
    have hlsucc : ((xs.take (i.val + 1)).map List.length).sum = ((xs.take i.val).map List.length).sum + (xs[i.val]).length := by
      rw [List.take_add_one, List.getElem?_eq_getElem hix, Option.toList_some, List.map_append, List.sum_append]
      simp
    split
    · rename_i hsq
      have hkq : (shows.val[i.val]).kind = .Square := by
        revert hsq; cases (shows.val[i.val]).kind <;> simp [isSq]
      have hsl : sides.val.length = 3 := sides.property
      have e0 : (sides.val[0]'(by omega)).val.map fpOf = (sidesL k.val (shows.val.take i.val) (xs.take i.val)).1 := by
        have := congrArg (fun l => l.getD 0 []) I1.1
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < sides.val.length by omega)] using this
      have hv0l : (sides.val[0]'(by omega)).val.length ≤ 2 ^ 24 := by
        have := congrArg List.length e0; rw [List.length_map] at this; omega
      step as ⟨v1, hv1⟩
      step as ⟨v2, back, hv2, hback⟩
      have hxl2 : 2 * x.val.length ≤ 2 ^ 24 := by omega
      have h4 : 2 * (alloc.vec.Vec.len x).val ≤ Usize.max := by simp; omega
      step as ⟨i4, hi4⟩
      have h5 : (alloc.vec.Vec.len v1).val + i4.val ≤ Usize.max := by simp [hi4, hv1]; omega
      step as ⟨i5, hi5⟩
      step with alloc.vec.Vec.resize_spec field.Fp.Insts.CoreCloneClone v2 i5 field.Fp.ZERO rfl as ⟨v3, hv3⟩
      have hv3' : v3.val = v2.val ++ List.replicate (2 * x.val.length) field.Fp.ZERO := by
        rw [hv3, hi5, hi4, hv1, hv2]; simp [List.resize]
      step as ⟨v4, back1, hv4, hback1⟩
      have hv4' : v4 = v3 := by simp [hv4, hback]
      subst hv4'
      have hat : (alloc.vec.Vec.len v1).val ≤ v4.length := by
        show _ ≤ v4.val.length
        rw [hv3']; simp [hv1, hv2]
      step as ⟨s3, back2, hs3, hs3l, hback2⟩
      have hs3v : s3.val = List.replicate (2 * x.val.length) field.Fp.ZERO := by
        rw [hs3, hv3']; simp [hv1, hv2]
      have hxs3 : (alloc.vec.Vec.len x).val ≤ s3.length := by show _ ≤ s3.val.length; rw [hs3v]; simp; omega
      refine spec_bind (core.slice.Slice.split_at_mut.spec s3 _ hxs3) ?_
      rintro ⟨⟨low, ov⟩, sback⟩ ⟨r1, r2, r3, r4, r5⟩
      have hrl1 : low.val.length = (alloc.vec.Vec.deref x).val.length := by simp [Code.deref_val]; exact r1
      have hrl2 : ov.val.length = (alloc.vec.Vec.deref x).val.length := by
        show ov.length = _; rw [r2]; simp [Code.deref_val]; show s3.val.length - _ = _; rw [hs3v]; simp; omega
      refine spec_bind (roots_spec (alloc.vec.Vec.deref x) low ov hrl1 hrl2 (by simpa [Code.deref_val] using gx)) ?_
      rintro ⟨rr, low1, ov1⟩ ⟨q1, q2, q3, q4, q5⟩
      dsimp only at q1 q2 q3 q4 q5 ⊢
      have hxd : (alloc.vec.Vec.deref x).val = x.val := Code.deref_val x
      rw [hxd] at q1 q2 q3 q4 hrl1 hrl2
      have hs3len : s3.length = 2 * x.val.length := by show s3.val.length = _; rw [hs3v]; simp
      have hsb := (r5 low1 ov1 (by show low1.val.length = _; rw [q1]; simp) (by show ov1.val.length = _; rw [q2, hs3len]; simp; omega)).1
      have hlow : low1.val.map fpOf = (xs[i.val]).map rootOr := by
        rw [← ex]; apply List.ext_getElem (by simp [q1])
        intro y h1 h2; simp only [List.getElem_map]
        exact (q3 y (by simpa using h1) (by rw [q2]; simpa [q1] using h1) (by simpa [q1] using h1)).2.2.1
      have hov : ov1.val.map fpOf = (xs[i.val]).map invRootOr := by
        rw [← ex]; apply List.ext_getElem (by simp [q2])
        intro y h1 h2; simp only [List.getElem_map]
        exact (q3 y (by rw [q1]; simpa [q2] using h1) (by simpa using h1) (by simpa [q2] using h1)).2.2.2
      have hv12 : v1.val.length = v2.val.length := by rw [hv1, hv2]
      have hfin : (back2 (sback (low1, ov1))).val = v2.val ++ (low1.val ++ ov1.val) := by
        rw [hback2, hsb, hv3']
        have hlen : (low1.val ++ ov1.val).length = (List.replicate (2 * x.val.length) field.Fp.ZERO).length := by
          simp [q1, q2]; omega
        unfold List.setSlice!
        simp only [List.length_append, List.length_replicate] at hlen ⊢
        rw [show (alloc.vec.Vec.len v1).val = v2.val.length by simp [hv12]]
        simp [hlen]
      have good : ∀ w ∈ (back2 (sback (low1, ov1))).val, FpOk w := by
        intro w hw; rw [hfin, List.mem_append, List.mem_append] at hw
        rcases hw with hw | hw | hw
        · exact I1.2 _ (by rw [hv2]; exact List.getElem_mem _) w hw
        · obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem hw
          exact (q3 y hy (by rw [q2, ← q1]; exact hy) (by rw [← q1]; exact hy)).1
        · obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem hw
          exact (q3 y (by rw [q1, ← q2]; exact hy) hy (by rw [← q2]; exact hy)).2.1
      have hSfin : SidesIs (back1 (back2 (sback (low1, ov1)))) (sidesL k.val (shows.val.take (i.val + 1)) (xs.take (i.val + 1))) := by
        rw [hsucc, show contrib k.val (shows.val[i.val]).kind xs[i.val] = ((xs[i.val]).map rootOr ++ (xs[i.val]).map invRootOr, [], []) by
          rw [hkq]; rfl]
        have := sidesIs_set I1 0 (by omega) (back2 (sback (low1, ov1))) ((xs[i.val]).map rootOr ++ (xs[i.val]).map invRootOr)
          (by rw [hfin, List.map_append, List.map_append, hlow, hov, hv2, e0]; simp) good 0#usize rfl
        simp only at this
        have hval : (back1 (back2 (sback (low1, ov1)))).val = (sides.set 0#usize (back2 (sback (low1, ov1)))).val := by
          rw [hback1, hback]; simp [Std.Array.set_val_eq]
        exact ⟨by rw [hval]; exact this.1, by rw [hval]; exact this.2⟩
      have q4' : rr = .Ok () ↔ firstBad (xs[i.val]) = none := by rw [← ex]; exact q4
      show (do
        let holds1 ← core.result.Result.is_ok rr
        if rooted = true then ok (cont (it', back1 (back2 (sback (low1, ov1))), holds1))
        else ok (cont (it', back1 (back2 (sback (low1, ov1))), false))) ⦃ _ ⦄
      cases rr with
      | Ok u =>
        have hf : firstBad (xs[i.val]) = none := q4'.1 (by cases u; rfl)
        simp only [core.result.Result.is_ok, bind_tc_ok]
        split
        · rename_i hr
          refine (spec_ok _).2 ⟨_, rfl, hSfin, ?_⟩
          simp only [true_iff]; rw [rsucc]; exact ⟨I2.1 hr, fun _ => hf⟩
        · rename_i hr
          refine (spec_ok _).2 ⟨_, rfl, hSfin, ?_⟩
          simp only [Bool.false_eq_true, false_iff]; rw [rsucc]; intro h; exact hr (I2.2 h.1)
      | Err e =>
        have hf : firstBad (xs[i.val]) ≠ none := fun h => by have := q4'.2 h; cases this
        simp only [core.result.Result.is_ok, bind_tc_ok]
        split
        · refine (spec_ok _).2 ⟨_, rfl, hSfin, ?_⟩
          simp only [Bool.false_eq_true, false_iff]; rw [rsucc]; intro h; exact hf (h.2 hkq)
        · refine (spec_ok _).2 ⟨_, rfl, hSfin, ?_⟩
          simp only [Bool.false_eq_true, false_iff]; rw [rsucc]; intro h; exact hf (h.2 hkq)
    · rename_i hsq
      have hnsq : (shows.val[i.val]).kind ≠ .Square := by intro h; rw [h] at hsq; exact hsq rfl
      step as ⟨s3, hs3⟩
      have hs3' : s3 = shows.val[i.val] := hs3
      subst hs3'
      simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
      unfold packed.given.mix_if_mixed
      rw [kind_eq_mixed, bind_tc_ok]
      split
      · rename_i hmx
        have hkm : (shows.val[i.val]).kind = .Mixed := by
          revert hmx; cases (shows.val[i.val]).kind <;> simp [isMx]
        have one : FpOk field.Fp.ONE ∧ fpOf field.Fp.ONE = 1 := by unfold FpOk fpOf field.Fp.ONE; simp
        have hmod := hmix i.val hil hix hkm
        have hxs' : x.slice.val.length % (ceilDiv 256 k.val * k.val) = 0 := by
          show x.val.length % _ = 0; rw [hxlen]; exact hmod
        step with mix_units_spec k x.slice field.Fp.ONE hk (by omega) hxs'
          (by show x.val.length + 512 ≤ Usize.max; omega) gx one.1 as ⟨s5, m1, m2, m3⟩
        have hs5l : s5.val.length = (xs[i.val]).length := by rw [m1]; exact hxlen
        have hm : s5.val.map fpOf = mixUnitsL k.val (xs[i.val]) := by
          rw [← ex]
          exact mix_units_list k x.slice hk (by omega) hxs' s5.val m1
            (fun U p hU hp => by rw [m3 U p hU hp, one.2])
        step as ⟨s6, hs6⟩
        have hs6' : s6 = shows.val[i.val] := hs6
        subst hs6'
        simp only [Kind.side, hkm, bind_tc_ok]
        have hsl : sides.val.length = 3 := sides.property
        step as ⟨v1, back1, hv1, hback1⟩
        have e0 : (sides.val[0]'(by omega)).val.map fpOf = (sidesL k.val (shows.val.take i.val) (xs.take i.val)).1 := by
          have := congrArg (fun l => l.getD 0 []) I1.1
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < sides.val.length by omega)] using this
        have hv1l : v1.val.length ≤ 2 ^ 24 := by
          rw [hv1]; have := congrArg List.length e0; rw [List.length_map] at this; omega
        step with vec_extend_spec field.Fp.Insts.CoreCloneClone (fun _ => rfl) v1
          (alloc.vec.Vec.deref ⟨s5⟩) (by simp only [Code.deref_val, Code.vec_mk_val, hs5l]; omega) as ⟨v2, hv2⟩
        refine ⟨_, rfl, ?_, ?_⟩
        · rw [hback1, hsucc, show contrib k.val (shows.val[i.val]).kind xs[i.val] = (mixUnitsL k.val xs[i.val], [], []) by
            rw [hkm]; rfl]
          have := sidesIs_set I1 0 (by omega) v2 (mixUnitsL k.val xs[i.val]) (by
            rw [hv2, List.map_append, hv1]
            rw [e0]; simp only [Code.deref_val, Code.vec_mk_val, hm]; rfl)
            (by intro w hw; rw [hv2, List.mem_append] at hw
                rcases hw with hw | hw
                · exact I1.2 _ (by rw [hv1]; exact List.getElem_mem _) w hw
                · exact m2 w (by simpa [Code.deref_val, Code.vec_mk_val] using hw)) 0#usize rfl
          simpa using this
        · rw [rsucc, ← I2]; simp [hkm]
      · rename_i hmx
        rw [bind_tc_ok]
        step as ⟨s4, hs4⟩
        have hs4' : s4 = shows.val[i.val] := hs4
        subst hs4'
        have hsl : sides.val.length = 3 := sides.property
        have hxv : x.val.map fpOf = xs[i.val] := ex
        have hrs : rooted = true ↔ rootedL (shows.val.take (i.val + 1)) (xs.take (i.val + 1)) := by
          rw [rsucc, ← I2]; simp [hnsq]
        have hbd : ∀ d (hd : d < 3), (sides.val[d]'(by rw [hsl]; exact hd)).val.length + x.val.length ≤ Usize.max := by
          intro d hd
          have := congrArg (fun l => (l.getD d []).length) I1.1
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (show d < sides.val.length by omega),
            Option.map_some, Option.getD_some, List.length_map] at this
          rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> simp at this <;> omega
        have key : ∀ (d : Usize) (hd : d.val < 3), contrib k.val (shows.val[i.val]).kind xs[i.val] =
            (if d.val = 0 then (xs[i.val], [], []) else if d.val = 1 then ([], xs[i.val], []) else ([], [], xs[i.val])) →
            Kind.side (shows.val[i.val]).kind = ok d →
            ((do
              let i3 ← Kind.side (shows.val[i.val]).kind
              let (v1, index_mut_back) ← Array.index_mut_usize sides i3
              let s5 := alloc.vec.Vec.deref x
              let v2 ← alloc.vec.Vec.extend_from_slice field.Fp.Insts.CoreCloneClone v1 s5
              let a := index_mut_back v2
              ok (cont (it', a, rooted))) : Result (ControlFlow (core.ops.range.Range Usize × Std.Array (alloc.vec.Vec field.Fp) 3#usize × Bool)
                (Std.Array (alloc.vec.Vec field.Fp) 3#usize × Bool))) ⦃ r => ∃ s', r = cont (it', s') ∧
                SidesIs s'.1 (sidesL k.val (shows.val.take (i.val + 1)) (xs.take (i.val + 1))) ∧
                (s'.2 = true ↔ rootedL (shows.val.take (i.val + 1)) (xs.take (i.val + 1))) ⦄ := by
          intro d hd hc hs
          rw [hs, bind_tc_ok]
          step as ⟨v1, back1, hv1, hback1⟩
          step with vec_extend_spec field.Fp.Insts.CoreCloneClone (fun _ => rfl) v1 (alloc.vec.Vec.deref x)
            (by rw [hv1, Code.deref_val]; exact hbd d.val hd) as ⟨v2, hv2⟩
          refine ⟨_, rfl, ?_, hrs⟩
          rw [hback1, hsucc, hc]
          apply sidesIs_set I1 d.val hd v2 xs[i.val] _ _ d rfl
          · rw [hv2, List.map_append, hv1, Code.deref_val, hxv]
            congr 1
            have := congrArg (fun l => l.getD d.val []) I1.1
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show d.val < sides.val.length by omega)] using this
          · intro w hw; rw [hv2, List.mem_append] at hw
            rcases hw with hw | hw
            · exact I1.2 _ (by rw [hv1]; exact List.getElem_mem _) w hw
            · exact gx w (by simpa [Code.deref_val] using hw)
        have hcase : (shows.val[i.val]).kind = .Masked ∨ (shows.val[i.val]).kind = .Nx ∨
            (shows.val[i.val]).kind = .Tie ∨ (shows.val[i.val]).kind = .Good := by
          revert hnsq hmx; cases (shows.val[i.val]).kind <;> simp [isMx]
        rcases hcase with hkd | hkd | hkd | hkd
        · exact key 0#usize (by simp) (by rw [hkd]; rfl) (by rw [hkd]; rfl)
        · exact key 1#usize (by simp) (by rw [hkd]; rfl) (by rw [hkd]; rfl)
        · exact key 2#usize (by simp) (by rw [hkd]; rfl) (by rw [hkd]; rfl)
        · exact key 2#usize (by simp) (by rw [hkd]; rfl) (by rw [hkd]; rfl)
  · rintro it it' ⟨sides, rooted⟩ en ⟨I1, I2⟩
    simp only [packed.given.given_sides_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · simpa [List.take_of_length_le (show shows.val.length ≤ shows.val.length from le_refl _),
        List.take_of_length_le (show xs.length ≤ shows.val.length by omega)] using I1
    · simpa [List.take_of_length_le (show xs.length ≤ shows.val.length by omega)] using I2

@[step] theorem given_sides_spec {G : Setup} {t : MoulinMajority.Task G} {gv : packed.given.Gives} (h : ShapeIs gv.shape t)
    (hk : 2 ≤ t.slots) (hk' : t.slots ≤ 63) (shows : Slice Reveal) (held : Slice (alloc.vec.Vec U8))
    (xs : List (List Fp)) (hxs : xs.length = shows.val.length) (hh : held.val.length = shows.val.length)
    (hpk : ∀ i (h1 : i < held.val.length) (h2 : i < xs.length),
      bytes (held.val[i]).val = pack [(false, (xs[i]).length)] (ofP fun y => (xs[i]).getD y 0))
    (hxl : ∀ i (h1 : i < shows.val.length) (h2 : i < xs.length), (xs[i]).length = t.slots * (shows.val[i]).covers.val.length)
    (hmix : ∀ i (h1 : i < shows.val.length) (h2 : i < xs.length), (shows.val[i]).kind = .Mixed →
      (xs[i]).length % (ceilDiv 256 t.slots * t.slots) = 0)
    (hsum : (xs.map List.length).sum ≤ 2 ^ 23) :
    packed.given.given_sides gv shows held ⦃ r => SidesIs r.1 (sidesL t.slots shows.val xs) ∧ (r.2 = true ↔ rootedL shows.val xs) ⦄ := by
  unfold packed.given.given_sides
  step with shape_k_spec h as ⟨k2, hk2⟩
  have hl := sides_loop_spec shows held k2 xs hxs hh hpk (by rw [hk2]; exact hxl) (by rw [hk2]; exact hmix)
    (by omega) (by omega) hsum
    (Array.make 3#usize [alloc.vec.Vec.new field.Fp, alloc.vec.Vec.new field.Fp, alloc.vec.Vec.new field.Fp])
    ⟨by simp [sidesL, alloc.vec.Vec.new, Array.make], by simp [alloc.vec.Vec.new, Array.make]⟩
  rw [hk2] at hl
  exact hl
end Refine.MoulinMajorityFull.Packed
