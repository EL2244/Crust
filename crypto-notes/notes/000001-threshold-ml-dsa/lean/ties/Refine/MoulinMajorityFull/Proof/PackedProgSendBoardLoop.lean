import Refine.MoulinMajorityFull.Proof.PackedProgSendBoardM
import Refine.MoulinMajorityFull.Proof.PackedProgSendTake
import Refine.MoulinMajorityFull.Proof.PackedShow
open moulin_majority_full.packed.program
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority

theorem board_loop0_spec (c0 : moulin_majority_full.packed.program.Packed) (forms : alloc.vec.Vec (Array Usize 2#usize)) (F : List (ℕ × ℕ))
    (hF : forms.val.map (fun a => ((a.val.getD 0 0#usize).val, (a.val.getD 1 0#usize).val)) = F)
    (hfl : c0.in_transit.val = []) (hw0 : 0 < c0.layout.width.val)
    (hroom : c0.layout.covers.val < 2 ^ 31 ∧ c0.places.val + (F.map (·.1)).sum < 2 ^ 31 ∧
      c0.zeros.val + (F.map (·.1)).sum < 2 ^ 31)
    (hok : ∀ j < F.length, StepOk c0 F j) (sh0 : alloc.vec.Vec moulin_majority_full.packed.reveal.Reveal) (hsh : sh0.val = []) :
    Packed.schedule_loop0 { start := 0#usize, «end» := alloc.vec.Vec.len forms } c0.wide c0.summed
      c0.layout c0.covers c0.kept_q c0.kept c0.zeros c0.ties c0.served c0.named c0.next c0.in_transit c0.places c0.reveals c0.given
      c0.given_kept c0.delta c0.clear c0.outs c0.reads c0.outputs false forms sh0 c0.places
      ⦃ res => ∃ cc sh, res = outOf cc sh ∧ ∃ pl, Rel c0 F F.length cc sh pl ⦄ := by
  have hlen : forms.val.length = F.length := by rw [← hF, List.length_map]
  have ub : (2 : ℕ) ^ 31 ≤ Usize.max := by scalar_tac
  unfold Packed.schedule_loop0
  refine Loop.range_loop _ F.length (fun j x => ∃ cc sh pl, x = stOf cc sh pl ∧ Rel c0 F j cc sh pl.val) _ _ _
    (by simp [hlen]) (by simp) ⟨{ c0 with closed := false }, sh0, c0.places, rfl, ?_⟩ ?_ ?_
  · refine ⟨rfl, by simp [bfold], by simp [bfold], by simp [bfold, hfl], by simp [bfold, hsh], by simp [bfold]⟩
  · rintro i it it' x hi e ⟨cc, sh, pl, rfl, hrel⟩
    simp only [stOf]
    unfold Packed.schedule_loop0.body
    simp only [e, bind_tc_ok]
    have hsame := hrel.same
    have hN : cc.named = c0.named := by rw [hsame]
    have hlay : cc.layout = c0.layout := by rw [hsame]
    have hcl : cc.closed = false := by rw [hsame]
    have hfs := bfold_succ c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
      (c0.next.val, c0.zeros.val, [], c0.places.val) F hi
    have hfi : i.val < forms.val.length := by omega
    have hok' := hok i.val hi
    step as ⟨a, ha⟩
    step as ⟨len, hl⟩
    step as ⟨prod, hp⟩
    have hFi : F[i.val] = (len.val, prod.val) := by
      have := congrArg (·[i.val]?) hF
      simp only [List.getElem?_map, List.getElem?_eq_getElem hfi, List.getElem?_eq_getElem hi, Option.map_some,
        Option.some.injEq] at this
      rw [← this, ← ha, hl, hp]
      simp
    step with named_test_spec cc.named cc.next pl as ⟨b, hb⟩
    have hcnt := bfold_counts c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
      (c0.next.val, c0.zeros.val, [], c0.places.val) F (j := i.val) (by omega)
    have hcnt1 := bfold_counts c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
      (c0.next.val, c0.zeros.val, [], c0.places.val) F (j := i.val + 1) (by omega)
    have hsum : ((F.take (i.val + 1)).map (·.1)).sum ≤ (F.map (·.1)).sum :=
      ((List.take_sublist _ F).map _).sum_le_sum (fun _ _ => Nat.zero_le _)
    have hsum' : ((F.take i.val).map (·.1)).sum + len.val = ((F.take (i.val + 1)).map (·.1)).sum := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.sum_append, hFi]; simp
    have hbN : b = isNamed c0.named.val (bfold c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
        (c0.next.val, c0.zeros.val, [], c0.places.val) F i.val).1
        (bfold c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
        (c0.next.val, c0.zeros.val, [], c0.places.val) F i.val).2.2.2 := by rw [hb, hN, hrel.next, hrel.place]
    unfold StepOk at hok'
    simp only at hok'
    rw [← hbN, List.getD_eq_getElem _ _ hi, hFi] at hok'
    rw [hfs, hFi] at hcnt1
    cases hbv : b
    · simp only [hbv, Bool.false_eq_true, if_false] at hok' ⊢
      have hz0 : cc.zeros.val = (bfold c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
        (c0.next.val, c0.zeros.val, [], c0.places.val) F i.val).2.1 := hrel.zeros
      have htb : takeFirst cc false + len.val ≤ takeEnd cc false := by
        simp only [takeFirst, takeEnd, Bool.false_eq_true, ↓reduceIte, hlay, hz0]; exact hok'
      have htw : takeEnd cc false < 2 ^ 31 := by simp only [takeEnd, Bool.false_eq_true, ↓reduceIte, hlay]; exact hroom.1
      have htm : false = true → cc.layout.width.val * (cc.layout.mixing.val + cc.layout.tied.val) + cc.layout.cx.val < 2 ^ 31 :=
        fun hh => absurd hh (by simp)
      have htz : (if false = true then cc.ties.val + len.val < 2 ^ 31 else cc.zeros.val + len.val < 2 ^ 31) := by
        simp only [Bool.false_eq_true, ↓reduceIte]; have := hroom.2.2; omega
      have hw0' : 0 < cc.layout.width.val := by rw [hlay]; exact hw0
      by_cases hp0 : 0 < prod.val
      · have hgt : prod > 0#usize := by show (0#usize).val < prod.val; simpa using hp0
        simp only [hgt, if_true]
        step with take_spec cc len false htb htw htm htz hw0' as ⟨r, hr1, hr2, hr3⟩
        obtain ⟨v9, self1⟩ := r
        have hflen : cc.in_transit.val.length = i.val := by
          have h1 := congrArg List.length hrel.flying
          rw [List.length_map, hcnt.2.2.2] at h1
          rw [h1]; exact Nat.zero_add _
        have hshlen : sh.val.length = i.val := by
          have h1 := congrArg List.length hrel.shows
          rw [List.length_map, List.length_map, hcnt.2.2.2] at h1
          rw [h1]; exact Nat.zero_add _
        have hplb : pl.val + len.val ≤ Usize.max := by
          have hp1 : pl.val = c0.places.val + ((F.take i.val).map (·.1)).sum := by rw [hrel.place, hcnt.2.2.1]
          have := hroom.2.1; omega
        simp only [Bool.false_eq_true, ↓reduceIte] at hr1 hr2 hr3
        have hself1 : self1.in_transit = cc.in_transit := by rw [hr2]
        try dsimp only
        try simp only [bind_tc_ok]
        have hlen9 : v9.val.length = len.val := by simpa using congrArg List.length hr1
        step with len_spec as ⟨i4, hi4⟩
        have hil : i4 = len := UScalar.eq_of_val_eq (by rw [hi4]; exact hlen9)
        step
        rw [show_clone]
        simp only [bind_tc_ok]
        step as ⟨v8, hv8⟩
        step as ⟨sh1, hsh1⟩
        step as ⟨pl2, hpl2⟩
        refine ⟨_, rfl, { self1 with in_transit := v8 }, sh1, pl2, rfl, ?_⟩
        have hnn : isNamed c0.named.val (bfold c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
            (c0.next.val, c0.zeros.val, [], c0.places.val) F i.val).1
            (bfold c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
            (c0.next.val, c0.zeros.val, [], c0.places.val) F i.val).2.2.2 = false := by rw [← hbN]; exact hbv
        rw [hFi, bstep_unnamed _ hnn] at hfs
        simp only [hp0, if_true] at hfs
        have hnext : self1.next = cc.next := by rw [hr2]
        have hcov : v9.val.map (·.val) = (List.range len.val).map
            (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val) +
              (bfold c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
              (c0.next.val, c0.zeros.val, [], c0.places.val) F i.val).2.1 + ·) := by
          rw [hr1]; simp only [takeFirst, Bool.false_eq_true, ↓reduceIte, hlay, hz0]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hr2]; rw [hsame]
        · rw [hfs]; show self1.next.val = _; rw [hnext, hrel.next]
        · rw [hfs]; show self1.zeros.val = _; rw [hr3, hz0]
        · rw [hfs]; show v8.val.map absF = _
          rw [hv8, hself1, List.map_append, hrel.flying]
          simp only [List.map_cons, List.map_nil, absF, absS, hcov, hrel.place]
        · rw [hfs]
          rw [hsh1, List.map_append, hrel.shows, List.map_append]
          simp only [List.map_cons, List.map_nil, absS, hcov]
        · rw [hfs]; show pl2.val = _; rw [hpl2, hrel.place]
      · have hgt : ¬ prod > 0#usize := by show ¬ (0#usize).val < prod.val; simpa using hp0
        simp only [hgt, if_false]
        step with take_spec cc len false htb htw htm htz hw0' as ⟨r, hr1, hr2, hr3⟩
        obtain ⟨v9, self1⟩ := r
        have hflen : cc.in_transit.val.length = i.val := by
          have h1 := congrArg List.length hrel.flying
          rw [List.length_map, hcnt.2.2.2] at h1
          rw [h1]; exact Nat.zero_add _
        have hshlen : sh.val.length = i.val := by
          have h1 := congrArg List.length hrel.shows
          rw [List.length_map, List.length_map, hcnt.2.2.2] at h1
          rw [h1]; exact Nat.zero_add _
        have hplb : pl.val + len.val ≤ Usize.max := by
          have hp1 : pl.val = c0.places.val + ((F.take i.val).map (·.1)).sum := by rw [hrel.place, hcnt.2.2.1]
          have := hroom.2.1; omega
        simp only [Bool.false_eq_true, ↓reduceIte] at hr1 hr2 hr3
        have hself1 : self1.in_transit = cc.in_transit := by rw [hr2]
        try dsimp only
        try simp only [bind_tc_ok]
        have hlen9 : v9.val.length = len.val := by simpa using congrArg List.length hr1
        step with len_spec as ⟨i4, hi4⟩
        have hil : i4 = len := UScalar.eq_of_val_eq (by rw [hi4]; exact hlen9)
        step
        rw [show_clone]
        simp only [bind_tc_ok]
        step as ⟨v8, hv8⟩
        step as ⟨sh1, hsh1⟩
        step as ⟨pl2, hpl2⟩
        refine ⟨_, rfl, { self1 with in_transit := v8 }, sh1, pl2, rfl, ?_⟩
        have hnn : isNamed c0.named.val (bfold c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
            (c0.next.val, c0.zeros.val, [], c0.places.val) F i.val).1
            (bfold c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
            (c0.next.val, c0.zeros.val, [], c0.places.val) F i.val).2.2.2 = false := by rw [← hbN]; exact hbv
        rw [hFi, bstep_unnamed _ hnn] at hfs
        simp only [hp0, if_false] at hfs
        have hnext : self1.next = cc.next := by rw [hr2]
        have hcov : v9.val.map (·.val) = (List.range len.val).map
            (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val) +
              (bfold c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
              (c0.next.val, c0.zeros.val, [], c0.places.val) F i.val).2.1 + ·) := by
          rw [hr1]; simp only [takeFirst, Bool.false_eq_true, ↓reduceIte, hlay, hz0]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hr2]; rw [hsame]
        · rw [hfs]; show self1.next.val = _; rw [hnext, hrel.next]
        · rw [hfs]; show self1.zeros.val = _; rw [hr3, hz0]
        · rw [hfs]; show v8.val.map absF = _
          rw [hv8, hself1, List.map_append, hrel.flying]
          simp only [List.map_cons, List.map_nil, absF, absS, hcov, hrel.place]
        · rw [hfs]
          rw [hsh1, List.map_append, hrel.shows, List.map_append]
          simp only [List.map_cons, List.map_nil, absS, hcov]
        · rw [hfs]; show pl2.val = _; rw [hpl2, hrel.place]
    · simp only [hbv, if_true] at hok' ⊢
      have hnm : isNamed c0.named.val (bfold c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
          (c0.next.val, c0.zeros.val, [], c0.places.val) F i.val).1
          (bfold c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
          (c0.next.val, c0.zeros.val, [], c0.places.val) F i.val).2.2.2 = true := by rw [← hbN]; exact hbv
      have hnx : cc.next.val = (bfold c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
          (c0.next.val, c0.zeros.val, [], c0.places.val) F i.val).1 := hrel.next
      have hlt : cc.next.val < c0.named.val.length := by
        have h0 := hnm; unfold isNamed at h0; rw [Bool.and_eq_true, decide_eq_true_eq] at h0; rw [hnx]; exact h0.1
      have hnb : cc.next.val + 1 ≤ Usize.max := by
        have := c0.named.property; omega
      have hflen : cc.in_transit.val.length = i.val := by
        have h1 := congrArg List.length hrel.flying
        rw [List.length_map, hcnt.2.2.2] at h1
        rw [h1]; exact Nat.zero_add _
      have hplb : pl.val + len.val ≤ Usize.max := by
        have hp1 : pl.val = c0.places.val + ((F.take i.val).map (·.1)).sum := by rw [hrel.place, hcnt.2.2.1]
        have := hroom.2.1; omega
      have hcn : cc.named = c0.named := hN
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      have hi5' : i5 = cc.next := UScalar.eq_of_val_eq (by omega)
      subst hi5'
      step as ⟨a1, h5⟩
      obtain ⟨x1, s5, e1⟩ := a1
      simp only [show_clone, bind_tc_ok]
      step as ⟨i6, hi6⟩
      have hi6' : i6 = cc.next := UScalar.eq_of_val_eq (by omega)
      subst hi6'
      step as ⟨a2, h6⟩
      obtain ⟨x2, s6, e2⟩ := a2
      try simp only [bind_tc_ok]
      have hlt' : cc.next.val < cc.named.val.length := by rw [hcn]; exact hlt
      have hE5 : (x1, s5, e1) = cc.named.val[cc.next.val] := h5
      have hE6 : (x2, s6, e2) = cc.named.val[cc.next.val] := h6
      have hs5 : s5 = (cc.named.val[cc.next.val]).2.1 := by rw [← hE5]
      have he2 : e2 = (cc.named.val[cc.next.val]).2.2 := by rw [← hE6]
      have hgetS : c0.named.val[(bfold c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
          (c0.next.val, c0.zeros.val, [], c0.places.val) F i.val).1]? = some (cc.named.val[cc.next.val]) := by
        rw [← hnx, ← List.getElem?_eq_getElem hlt', hcn]
      have hslen : s5.covers.val.length = len.val := by
        have h0 := hok'
        rw [hgetS] at h0
        simp only [Option.map_some, Option.some.injEq] at h0
        rw [hs5]; exact h0
      step with len_spec as ⟨i7, hi7⟩
      have hil : i7 = len := UScalar.eq_of_val_eq (by rw [hi7]; exact hslen)
      have hshlen : sh.val.length = i.val := by
        have h1 := congrArg List.length hrel.shows
        rw [List.length_map, List.length_map, hcnt.2.2.2] at h1
        rw [h1]; exact Nat.zero_add _
      have hfb : cc.in_transit.val.length < Usize.max := by have := forms.property; omega
      have hsb : sh.val.length < Usize.max := by have := forms.property; omega
      step
      step as ⟨v8, hv8⟩
      step as ⟨sh1, hsh1⟩
      step as ⟨pl2, hpl2⟩
      refine ⟨_, rfl, { cc with next := i4, in_transit := v8 }, sh1, pl2, rfl, ?_⟩
      rw [hFi, bstep_named _ hnm hgetS] at hfs
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsame]
      · rw [hfs]; show i4.val = _; dsimp only; omega
      · rw [hfs]; show cc.zeros.val = _; exact hrel.zeros
      · rw [hfs]; show v8.val.map absF = _
        rw [hv8, List.map_append, hrel.flying]
        simp only [List.map_cons, List.map_nil, absF, hs5, he2, hrel.place]
      · rw [hfs, hsh1, List.map_append, hrel.shows, List.map_append]
        simp only [List.map_cons, List.map_nil, hs5]
      · rw [hfs]; show pl2.val = _; rw [hpl2, hrel.place]
  · rintro it x e ⟨cc, sh, pl, rfl, hrel⟩
    simp only [stOf]
    unfold Packed.schedule_loop0.body
    simp only [e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, cc, sh, rfl, pl.val, hrel⟩
end Refine.MoulinMajorityFull.Packed
