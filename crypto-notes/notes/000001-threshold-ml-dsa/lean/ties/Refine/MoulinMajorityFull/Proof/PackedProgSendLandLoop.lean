import Refine.MoulinMajorityFull.Proof.PackedProgSendLandM
open moulin_majority_full moulin_majority_full.packed.program
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority

theorem land_loop0_spec (k : Usize) (to_s clear : Slice field.Fp) (reads : Slice (alloc.vec.Vec field.Fp))
    (flying : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends))
    (cl0 rd0 : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)) (values : secret.Secret (alloc.vec.Vec field.Fp))
    (hv : (values : alloc.vec.Vec field.Fp).val = [])
    (later : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)) (hl : later.val = [])
    (hok : ∀ j < flying.val.length, LStepOk k.val to_s.val clear.val (reads.val.map (·.val))
      (cl0.val.map (fun e => (e.1.val, e.2.val)), rd0.val.map (fun e => (e.1.val, e.2.val)), 0, 0, 0, 0, [], [])
      (sendOf flying.val) j) :
    Packed.receive_loop0 { start := 0#usize, «end» := alloc.vec.Vec.len flying } k cl0 rd0 to_s clear
      reads flying 0#usize 0#usize 0#usize 0#usize values later ⦃ r =>
      let st := lfold k.val to_s.val clear.val (reads.val.map (·.val))
        (cl0.val.map (fun e => (e.1.val, e.2.val)), rd0.val.map (fun e => (e.1.val, e.2.val)), 0, 0, 0, 0, [], [])
        (sendOf flying.val) flying.val.length
      r.1.val.map (fun e => (e.1.val, e.2.val)) = st.1 ∧ r.2.1.val.map (fun e => (e.1.val, e.2.val)) = st.2.1 ∧
      r.2.2.1.val = st.2.2.1 ∧ r.2.2.2.1.val = st.2.2.2.1 ∧ r.2.2.2.2.1.val = st.2.2.2.2.1 ∧
      r.2.2.2.2.2.1.val = st.2.2.2.2.2.1 ∧ (r.2.2.2.2.2.2.1 : alloc.vec.Vec field.Fp).val = st.2.2.2.2.2.2.1 ∧
      r.2.2.2.2.2.2.2.val.map (fun e => (e.1, e.2.1.val, e.2.2.1.val, e.2.2.2.val)) = st.2.2.2.2.2.2.2 ⦄ := by
  have ub : (2 : ℕ) ^ 31 ≤ Usize.max := by scalar_tac
  unfold Packed.receive_loop0
  refine Loop.range_loop _ flying.val.length (fun j x =>
      let st := lfold k.val to_s.val clear.val (reads.val.map (·.val))
        (cl0.val.map (fun e => (e.1.val, e.2.val)), rd0.val.map (fun e => (e.1.val, e.2.val)), 0, 0, 0, 0, [], [])
        (sendOf flying.val) j
      x.1.val.map (fun e => (e.1.val, e.2.val)) = st.1 ∧ x.2.1.val.map (fun e => (e.1.val, e.2.val)) = st.2.1 ∧
      x.2.2.1.val = st.2.2.1 ∧ x.2.2.2.1.val = st.2.2.2.1 ∧ x.2.2.2.2.1.val = st.2.2.2.2.1 ∧
      x.2.2.2.2.2.1.val = st.2.2.2.2.2.1 ∧ (x.2.2.2.2.2.2.1 : alloc.vec.Vec field.Fp).val = st.2.2.2.2.2.2.1 ∧
      x.2.2.2.2.2.2.2.val.map (fun e => (e.1, e.2.1.val, e.2.2.1.val, e.2.2.2.val)) = st.2.2.2.2.2.2.2) _ _ _
    (by simp) (by simp) ?_ ?_ ?_
  · simp [lfold, hv, hl]
  · rintro i it it' ⟨clV, rdV, s, w, c, tot, vals, lat⟩ hi e ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
    simp only [Packed.receive_loop0.body, e, bind_tc_ok]
    have hok' := hok i.val hi
    unfold LStepOk at hok'
    simp only at hok'
    have hF : (sendOf flying.val).getD i.val (0, 0, .Receives) =
        ((flying.val[i.val]).1.val, (flying.val[i.val]).2.1.covers.val.length, (flying.val[i.val]).2.2) := by
      simp [sendOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hF] at hok'
    have hst : lfold k.val to_s.val clear.val (reads.val.map (·.val))
        (cl0.val.map (fun e => (e.1.val, e.2.val)), rd0.val.map (fun e => (e.1.val, e.2.val)), 0, 0, 0, 0, [], [])
        (sendOf flying.val) (i.val + 1) = lstep k.val to_s.val clear.val (reads.val.map (·.val))
        (lfold k.val to_s.val clear.val (reads.val.map (·.val))
        (cl0.val.map (fun e => (e.1.val, e.2.val)), rd0.val.map (fun e => (e.1.val, e.2.val)), 0, 0, 0, 0, [], [])
        (sendOf flying.val) i.val) i.val
        ((flying.val[i.val]).1.val, (flying.val[i.val]).2.1.covers.val.length, (flying.val[i.val]).2.2) := by
      rw [lfold, hF]
    rw [hst] at hok'
    rw [hst]
    have hlens := lfold_lens k.val to_s.val clear.val (reads.val.map (·.val)) (cl0.val.map (fun e => (e.1.val, e.2.val)))
      (rd0.val.map (fun e => (e.1.val, e.2.val))) (sendOf flying.val) i.val
    generalize lfold k.val to_s.val clear.val (reads.val.map (·.val))
        (cl0.val.map (fun e => (e.1.val, e.2.val)), rd0.val.map (fun e => (e.1.val, e.2.val)), 0, 0, 0, 0, [], [])
        (sendOf flying.val) i.val = st at h1 h2 h3 h4 h5 h6 h7 h8 hok' hlens ⊢
    obtain ⟨cl, rd, s0, w0, c0, t0, vs, lt⟩ := st
    simp only at h1 h2 h3 h4 h5 h6 h7 h8 hlens
    have hidx : alloc.vec.Vec.index_usize flying i = ok (flying.val[i.val]) := by
      obtain ⟨x, hx, hxe⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec flying i (by simpa using hi))
      rw [hx, hxe]
    step as ⟨pl, shw, en, hE⟩
    simp only [hidx, bind_tc_ok, packed.reveal.Reveal.len]
    rw [← hE] at hok' ⊢
    dsimp only at hok'
    cases en
    case Roots =>
      step*
      have hn : (alloc.vec.Vec.len shw.covers).val = shw.covers.val.length := by simp
      step with part_spec to_s s shw.covers.len (fun hne => by rw [h3, hn]; exact hok'.1 (.inl rfl) hne) as ⟨p3, hp3⟩
      have hpl := partW_len to_s.val s.val shw.covers.val.length
      simp only [lstep] at hok'
      have hext : (vals : alloc.vec.Vec field.Fp).val.length + (p3 : alloc.vec.Vec field.Fp).val.length ≤ Usize.max := by
        rw [hp3, hn, h7]; omega
      step as ⟨d3, hd3⟩
      subst d3
      step with Check.secret_extend vals (alloc.vec.Vec.deref p3) (by simpa [alloc.vec.Vec.deref] using hext) as ⟨vals2, hvals2⟩
      step as ⟨i1, hi1⟩
      step as ⟨lat2, hlat2⟩
      step as ⟨i2, hi2⟩
      step as ⟨s5, hs5⟩
      have hrdl : rd.length ≤ (if i.val < (reads.val.map (·.val)).length then rd ++ [(pl.val, (reads.val.map (·.val)).getD i.val [])]
          else rd).length := by split <;> simp
      step with reads_push_spec reads rdV i pl (by rw [← List.length_map, h2]; omega) as ⟨rd2, hrd2⟩
      step as ⟨tot1, htot1⟩
      have hrd : rd2.val.map (fun e => (e.1.val, e.2.val)) = (if i.val < (reads.val.map (·.val)).length then
          rd ++ [(pl.val, (reads.val.map (·.val)).getD i.val [])] else rd) := by
        rw [hrd2, h2]
        by_cases hr : i.val < reads.val.length
        · simp [hr, List.getD_eq_getElem _ _ hr]
        · simp [hr]
      refine ⟨_, rfl, ?_⟩
      simp only [lstep]
      refine ⟨h1, hrd, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs5, hi2, h3, hn] <;> ring
      · exact h4
      · exact h5
      · rw [htot1, h6, hn]
      · rw [hvals2, h7]
        have hdv : (alloc.vec.Vec.deref (p3 : alloc.vec.Vec field.Fp)).val = (p3 : alloc.vec.Vec field.Fp).val := by
          simp [alloc.vec.Vec.deref]
        rw [hdv, hp3, hn, h3]
      · rw [hlat2, List.map_append, h8]
        simp only [List.map_cons, List.map_nil]
        rw [hi1, h3, hn]
    case Receives =>
      step*
      have hn : (alloc.vec.Vec.len shw.covers).val = shw.covers.val.length := by simp
      step with part_spec to_s s shw.covers.len (fun hne => by rw [h3, hn]; exact hok'.1 (.inr (.inl rfl)) hne) as ⟨p3, hp3⟩
      have hpl := partW_len to_s.val s.val shw.covers.val.length
      simp only [lstep] at hok'
      have hext : (vals : alloc.vec.Vec field.Fp).val.length + (p3 : alloc.vec.Vec field.Fp).val.length ≤ Usize.max := by
        rw [hp3, hn, h7]; omega
      step as ⟨d3, hd3⟩
      subst d3
      step with Check.secret_extend vals (alloc.vec.Vec.deref p3) (by simpa [alloc.vec.Vec.deref] using hext) as ⟨vals2, hvals2⟩
      step as ⟨lat2, hlat2⟩
      step as ⟨s5, hs5⟩
      have hrdl : rd.length ≤ (if i.val < (reads.val.map (·.val)).length then rd ++ [(pl.val, (reads.val.map (·.val)).getD i.val [])]
          else rd).length := by split <;> simp
      step with reads_push_spec reads rdV i pl (by rw [← List.length_map, h2]; omega) as ⟨rd2, hrd2⟩
      step as ⟨tot1, htot1⟩
      have hrd : rd2.val.map (fun e => (e.1.val, e.2.val)) = (if i.val < (reads.val.map (·.val)).length then
          rd ++ [(pl.val, (reads.val.map (·.val)).getD i.val [])] else rd) := by
        rw [hrd2, h2]
        by_cases hr : i.val < reads.val.length
        · simp [hr, List.getD_eq_getElem _ _ hr]
        · simp [hr]
      refine ⟨_, rfl, ?_⟩
      simp only [lstep]
      refine ⟨h1, hrd, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs5, h3, hn]
      · exact h4
      · exact h5
      · rw [htot1, h6, hn]
      · rw [hvals2, h7]
        have hdv : (alloc.vec.Vec.deref (p3 : alloc.vec.Vec field.Fp)).val = (p3 : alloc.vec.Vec field.Fp).val := by
          simp [alloc.vec.Vec.deref]
        rw [hdv, hp3, hn, h3]
      · rw [hlat2, List.map_append, h8]
        simp only [List.map_cons, List.map_nil]
        rw [h3, hn]
    case Mixed m =>
      step*
      have hn : (alloc.vec.Vec.len shw.covers).val = shw.covers.val.length := by simp
      step with part_spec to_s s shw.covers.len (fun hne => by rw [h3, hn]; exact hok'.1 (.inr (.inr ⟨m, rfl⟩)) hne) as ⟨p3, hp3⟩
      have hpl := partW_len to_s.val s.val shw.covers.val.length
      simp only [lstep] at hok'
      have hext : (vals : alloc.vec.Vec field.Fp).val.length + (p3 : alloc.vec.Vec field.Fp).val.length ≤ Usize.max := by
        rw [hp3, hn, h7]; omega
      step as ⟨d3, hd3⟩
      subst d3
      step with Check.secret_extend vals (alloc.vec.Vec.deref p3) (by simpa [alloc.vec.Vec.deref] using hext) as ⟨vals2, hvals2⟩
      step as ⟨lat2, hlat2⟩
      step as ⟨s5, hs5⟩
      have hrdl : rd.length ≤ (if i.val < (reads.val.map (·.val)).length then rd ++ [(pl.val, (reads.val.map (·.val)).getD i.val [])]
          else rd).length := by split <;> simp
      step with reads_push_spec reads rdV i pl (by rw [← List.length_map, h2]; omega) as ⟨rd2, hrd2⟩
      step as ⟨tot1, htot1⟩
      have hrd : rd2.val.map (fun e => (e.1.val, e.2.val)) = (if i.val < (reads.val.map (·.val)).length then
          rd ++ [(pl.val, (reads.val.map (·.val)).getD i.val [])] else rd) := by
        rw [hrd2, h2]
        by_cases hr : i.val < reads.val.length
        · simp [hr, List.getD_eq_getElem _ _ hr]
        · simp [hr]
      refine ⟨_, rfl, ?_⟩
      simp only [lstep]
      refine ⟨h1, hrd, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs5, h3, hn]
      · exact h4
      · exact h5
      · rw [htot1, h6, hn]
      · rw [hvals2, h7]
        have hdv : (alloc.vec.Vec.deref (p3 : alloc.vec.Vec field.Fp)).val = (p3 : alloc.vec.Vec field.Fp).val := by
          simp [alloc.vec.Vec.deref]
        rw [hdv, hp3, hn, h3]
      · rw [hlat2, List.map_append, h8]
        simp only [List.map_cons, List.map_nil]
        rw [h3, hn]
    case Bits =>
      have hn : (alloc.vec.Vec.len shw.covers).val = shw.covers.val.length := by simp
      simp only [lstep] at hok'
      step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO shw.covers.len rfl as ⟨z3, hz3, hz3l⟩
      have hdz : (alloc.vec.Vec.deref z3).val = List.replicate shw.covers.val.length field.Fp.ZERO := by
        simp [alloc.vec.Vec.deref, hz3, hn]
      step with Check.secret_extend vals (alloc.vec.Vec.deref z3) (by rw [hdz, h7, List.length_replicate]; omega) as ⟨vals2, hvals2⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨s4, hs4, hs4l⟩
      step with fp_to_vec as ⟨v4, hv4⟩
      have hcll : clV.val.length < Usize.max := by
        have := congrArg List.length h1; simp only [List.length_map] at this
        have h2' := hok'.2.2.2.2.2.2.1; simp only [List.length_append, List.length_singleton] at h2'; omega
      step as ⟨v5, hv5⟩
      step as ⟨i3, hi3⟩
      have hltl : lat.val.length < Usize.max := by
        have := congrArg List.length h8; simp only [List.length_map] at this
        have := flying.property; omega
      step as ⟨lat2, hlat2⟩
      step as ⟨i4, hi4⟩
      step as ⟨c2, hc2⟩
      have hrdl : rd.length ≤ (if i.val < (reads.val.map (·.val)).length then rd ++ [(pl.val, (reads.val.map (·.val)).getD i.val [])]
          else rd).length := by split <;> simp
      step with reads_push_spec reads rdV i pl (by rw [← List.length_map, h2]; omega) as ⟨rd2, hrd2⟩
      step as ⟨tot1, htot1⟩
      have hrd : rd2.val.map (fun e => (e.1.val, e.2.val)) = (if i.val < (reads.val.map (·.val)).length then
          rd ++ [(pl.val, (reads.val.map (·.val)).getD i.val [])] else rd) := by
        rw [hrd2, h2]
        by_cases hr : i.val < reads.val.length
        · simp [hr, List.getD_eq_getElem _ _ hr]
        · simp [hr]
      refine ⟨_, rfl, ?_⟩
      simp only [lstep]
      refine ⟨?_, hrd, h3, h4, ?_, ?_, ?_, ?_⟩
      · rw [hv5, List.map_append, h1]
        simp only [List.map_cons, List.map_nil, hv4, hs4, hi2, hi1, h5, hn, List.slice]
        simp
      · rw [hc2, hi4, h5, hn]
      · rw [htot1, h6, hn]
      · rw [hvals2, h7, hdz]
      · rw [hlat2, List.map_append, h8]
        simp only [List.map_cons, List.map_nil]
        rw [hi3, h5, hn]
    case Kept q =>
      have hn : (alloc.vec.Vec.len shw.covers).val = shw.covers.val.length := by simp
      simp only [lstep] at hok'
      step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO shw.covers.len rfl as ⟨z3, hz3, hz3l⟩
      have hdz : (alloc.vec.Vec.deref z3).val = List.replicate shw.covers.val.length field.Fp.ZERO := by
        simp [alloc.vec.Vec.deref, hz3, hn]
      step with Check.secret_extend vals (alloc.vec.Vec.deref z3) (by rw [hdz, h7, List.length_replicate]; omega) as ⟨vals2, hvals2⟩
      step as ⟨i1, hi1⟩
      have hltl : lat.val.length < Usize.max := by
        have := congrArg List.length h8; simp only [List.length_map] at this
        have := flying.property; omega
      step as ⟨lat2, hlat2⟩
      step as ⟨i2, hi2⟩
      step as ⟨w2, hw2⟩
      have hrdl : rd.length ≤ (if i.val < (reads.val.map (·.val)).length then rd ++ [(pl.val, (reads.val.map (·.val)).getD i.val [])]
          else rd).length := by split <;> simp
      step with reads_push_spec reads rdV i pl (by rw [← List.length_map, h2]; omega) as ⟨rd2, hrd2⟩
      step as ⟨tot1, htot1⟩
      have hrd : rd2.val.map (fun e => (e.1.val, e.2.val)) = (if i.val < (reads.val.map (·.val)).length then
          rd ++ [(pl.val, (reads.val.map (·.val)).getD i.val [])] else rd) := by
        rw [hrd2, h2]
        by_cases hr : i.val < reads.val.length
        · simp [hr]
        · simp [hr]
      refine ⟨_, rfl, ?_⟩
      simp only [lstep]
      refine ⟨h1, hrd, h3, ?_, h5, ?_, ?_, ?_⟩
      · rw [hw2, hi2, h4, hn]
      · rw [htot1, h6, hn]
      · rw [hvals2, h7, hdz]
      · rw [hlat2, List.map_append, h8]
        simp only [List.map_cons, List.map_nil]
        rw [hi1, h4, hn]
    case Clear q =>
      have hn : (alloc.vec.Vec.len shw.covers).val = shw.covers.val.length := by simp
      simp only [lstep] at hok'
      step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO shw.covers.len rfl as ⟨z3, hz3, hz3l⟩
      have hdz : (alloc.vec.Vec.deref z3).val = List.replicate shw.covers.val.length field.Fp.ZERO := by
        simp [alloc.vec.Vec.deref, hz3, hn]
      step with Check.secret_extend vals (alloc.vec.Vec.deref z3) (by rw [hdz, h7, List.length_replicate]; omega) as ⟨vals2, hvals2⟩
      step as ⟨i1, hi1⟩
      have hltl : lat.val.length < Usize.max := by
        have := congrArg List.length h8; simp only [List.length_map] at this
        have := flying.property; omega
      step as ⟨lat2, hlat2⟩
      step as ⟨i2, hi2⟩
      step as ⟨c2, hc2⟩
      have hrdl : rd.length ≤ (if i.val < (reads.val.map (·.val)).length then rd ++ [(pl.val, (reads.val.map (·.val)).getD i.val [])]
          else rd).length := by split <;> simp
      step with reads_push_spec reads rdV i pl (by rw [← List.length_map, h2]; omega) as ⟨rd2, hrd2⟩
      step as ⟨tot1, htot1⟩
      have hrd : rd2.val.map (fun e => (e.1.val, e.2.val)) = (if i.val < (reads.val.map (·.val)).length then
          rd ++ [(pl.val, (reads.val.map (·.val)).getD i.val [])] else rd) := by
        rw [hrd2, h2]
        by_cases hr : i.val < reads.val.length
        · simp [hr]
        · simp [hr]
      refine ⟨_, rfl, ?_⟩
      simp only [lstep]
      refine ⟨h1, hrd, h3, h4, ?_, ?_, ?_, ?_⟩
      · rw [hc2, hi2, h5, hn]
      · rw [htot1, h6, hn]
      · rw [hvals2, h7, hdz]
      · rw [hlat2, List.map_append, h8]
        simp only [List.map_cons, List.map_nil]
        rw [hi1, h5, hn]
  · rintro it x e hI
    simp only [Packed.receive_loop0.body, e, bind_tc_ok]
    exact ⟨x, rfl, hI⟩
end Refine.MoulinMajorityFull.Packed
