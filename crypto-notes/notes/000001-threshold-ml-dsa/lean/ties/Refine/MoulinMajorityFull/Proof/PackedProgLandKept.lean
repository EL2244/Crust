import Refine.MoulinMajorityFull.Proof.PackedProgLandKeptBase
import Refine.MoulinMajorityFull.Proof.ProgramPackedCalls
open MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem later_kept (ht : Ok t) (seat keeps : Bool) (V : Dealt) (to_s to_w clear : Slice field.Fp)
    (flying : alloc.vec.Vec (Usize × Reveal × packed.program.Ends))
    (later : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)) (first : Usize)
    (cc : packed.program.Packed) (mw ms : Prog) (hL : LayoutIs cc.layout t)
    (hw : Prog.Is cc.wide mw ∧ mw.Fine (ptsW t V) ∧ mw.follows = !seat)
    (hs : Prog.Is cc.summed ms ∧ ms.Fine (ptsS t V) ∧ ms.follows = !keeps ∧ ms.dealt false = 0 ∧
      ms.dealt true = (Packed.count t true).1)
    (hok : (∀ x ∈ to_s.val, FpOk x) ∧ (∀ x ∈ to_w.val, FpOk x) ∧ ∀ x ∈ clear.val, FpOk x)
    (hseat : seat = false → to_s.val = [])
    (hent : LaterOk t seat to_s.val to_w.val clear.val flying (laterOf later) first.val cc mw ms)
    (it it' : core.ops.range.Range Usize) (j : Usize) (hj : j.val < later.val.length)
    (hnext : Loop.next it = ok (some j, it')) (p : program.Program) (p1 : program.Program) (l : packed.program.Layout) (s : secret.Secret (alloc.vec.Vec field.Fp)) (s1 : secret.Secret (alloc.vec.Vec field.Fq)) (s2 : secret.Secret (alloc.vec.Vec field.Fp)) (i : Usize) (i1 : Usize) (v : alloc.vec.Vec U64) (v1 : alloc.vec.Vec (Usize × Reveal × packed.program.Ends)) (i2 : Usize) (v2 : alloc.vec.Vec (Usize × Reveal × packed.program.Ends)) (i3 : Usize) (v3 : alloc.vec.Vec Reveal) (s3 : secret.Secret (alloc.vec.Vec field.Fp)) (s4 : secret.Secret (alloc.vec.Vec field.Fp)) (w : program.Wires) (v4 : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)) (v5 : alloc.vec.Vec program.Wires) (v6 : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)) (v7 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))) (b : Bool)
    (hI : LInv t seat to_s.val to_w.val clear.val flying (laterOf later) first.val cc mw ms j.val (pkOf (p, p1, l, s, s1, s2, i, i1, v, v1, i2, v2, i3, v3, s3, s4, w, v4, v5, v6, v7, b)))
    (hk : ∃ q, (later.val[j.val]'hj).1 = .Kept q) :
    packed.program.Packed.receive_loop2.body to_s to_w clear flying later first it p p1 l s s1 s2 i i1 v v1 i2 v2 i3 v3 s3 s4 w v4 v5 v6 v7 b seat ⦃ r =>
      ∃ x : LaSt, r = .cont (it', x) ∧ holdsOf x = seat ∧
        LInv t seat to_s.val to_w.val clear.val flying (laterOf later) first.val cc mw ms (j.val + 1) (pkOfSt x) ⦄ := by
  simp only [packed.program.Packed.receive_loop2.body, hnext, bind_tc_ok]
  step as ⟨ends, at', count, i4, hentry⟩
  have hjL : j.val < (laterOf later).length := by simpa [laterOf] using hj
  have he : (laterOf later).getD j.val (.Receives, 0, 0, 0) = (ends, at'.val, count.val, i4.val) := by
    simp [laterOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, ← hentry]
  obtain ⟨hi4, hfe⟩ := hent.idx j.val hjL
  rw [he] at hi4 hfe
  simp only at hi4 hfe
  step as ⟨z1, s5, z2, hfly⟩
  have hends : ends = (later.val[j.val]'hj).1 := by have := congrArg Prod.fst hentry; simpa using this
  have hmid := hI.outputs
  have hout := hent.outputsLen
  have hi4' : first.val + i4.val < v7.val.length := by
    have := hI.outputs.1; simp only [pkOf] at this; rw [this]; omega
  have hoa := hI.output_at hjL hent.distinct
  rw [he] at hoa
  simp only [pkOf] at hoa
  obtain ⟨q, hk⟩ := hk
  rw [← hends] at hk
  subst hk
  simp only []
  have hQ : qOf ((laterOf later).getD j.val (.Receives, 0, 0, 0)).1 = some q.val := by rw [he]; rfl
  obtain ⟨hq, hcnt, hcov, hkw0, -⟩ := hent.kept j.val hjL q.val hQ
  rw [he] at hcnt hcov hkw0
  simp only at hcnt hcov hkw0
  have hkw : ms.follows = false → to_w.val ≠ [] := hent.keptW j.val hjL q (by rw [he])
  have hsum := laterModels_summed (t := t) seat to_s.val to_w.val clear.val (covOf flying) (laterOf later) mw ms hs.2.1
    (fun j' hj' q' hq' => ((hent.kept j' hj' q' hq').2.1).symm) j.val hjL.le
  step with part_spec to_w at' count (fun hne => hkw0 q rfl hne) as ⟨pts, hpts⟩
  step as ⟨b1, hb1⟩
  split <;> rename_i hb <;> step as ⟨v8, hv8⟩
  all_goals first
    | (have h0 : to_w.val = [] := by simpa [hb] using hb1
       step as ⟨s6, hs6⟩
       have hgp : s6.val.map fpOf = keptPts to_w.val at'.val count.val := by simp [hs6, keptPts, h0]
       have hgpok : ∀ x ∈ s6.val, FpOk x := by simp [hs6]
       clear hs6 hv8)
    | (have hne : to_w.val ≠ [] := by intro h0; apply hb; simpa [h0] using hb1
       have hgp : (alloc.vec.Vec.deref v8).val.map fpOf = keptPts to_w.val at'.val count.val := by
         simp [alloc.vec.Vec.deref, hv8, hpts, keptPts, partW, hne]
       have hgpok : ∀ x ∈ (alloc.vec.Vec.deref v8).val, FpOk x := by
         intro x hx
         simp [alloc.vec.Vec.deref, hv8, hpts, partW, hne] at hx
         exact hok.2.1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
       generalize alloc.vec.Vec.deref v8 = s6 at hgp hgpok ⊢
       clear hv8)
  all_goals
    have hp1 : Prog.Is p1 (laterModels t seat to_s.val to_w.val clear.val (covOf flying) (laterOf later) mw ms j.val).2 :=
      hI.summed
    set M := (laterModels t seat to_s.val to_w.val clear.val (covOf flying) (laterOf later) mw ms j.val).2 with hM
    obtain ⟨hMf, hMg, hMw, hMl, hMk⟩ := hsum
    have hkc := keptCount_take_le (laterOf later) (j.val + 1)
    rw [keptCount_take_succ (laterOf later) hjL, he] at hkc
    simp only [kc1] at hkc
    have hroom := hent.room
    have hfolM : M.follows = ms.follows := hMg.same.1
    have hpre : M.PreGiven count.val (s6.val.map fpOf) := by
      refine ⟨by unfold Prog.PreNode; have := hroom.1.1; omega, fun hf => ?_⟩
      rw [hgp, keptPts, if_neg (hkw (hfolM ▸ hf))]
      have := hkw0 q rfl (hkw (hfolM ▸ hf))
      simp; omega
    step with Prog.given_spec hp1 count s6 hgpok hpre as ⟨gv, p2, hg1, hg2, hg3, hg4⟩
    set M2 := (M.given count.val (s6.val.map fpOf)).2 with hM2
    have a1 : Prog.Adds (ptsS t V) M M2 count.val := Prog.node_adds hMf _ _ _
    have hl : l = cc.layout := by have := congrArg packed.program.Packed.layout hI.rest; simpa [pkOf] using this
    have hs5 : s5 = (flying.val[i4.val]'hi4).2.1 := by have := congrArg (fun x => x.2.1) hfly; simpa using this
    have hcv : (s5.covers.val.map (·.val)) = covOf flying i4.val := by
      simp [covOf, hs5, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi4]
    have hcd : (alloc.vec.Vec.deref s5.covers).val = s5.covers.val := by simp [alloc.vec.Vec.deref]
    have hc' : ∀ x ∈ (alloc.vec.Vec.deref s5.covers).val, Packed.width t * mixing t ≤ x.val ∧
        x.val < Packed.width t * (mixing t + tied t) := by
      intro x hx; rw [hcd] at hx
      exact hcov x.val (by rw [← hcv]; exact List.mem_map_of_mem hx)
    have hHl : (hiddenWires t ((alloc.vec.Vec.deref s5.covers).val.map (·.val))).length = count.val := by
      rw [hiddenWires_length, List.length_map, hcd]
      have e := congrArg List.length hcv; simp only [List.length_map] at e; rw [e, ← hcnt]
    have hpreL : M2.PreList (hiddenWires t ((alloc.vec.Vec.deref s5.covers).val.map (·.val))) := by
      unfold Prog.PreList; rw [hHl]
      have : M2.lists = M.lists := by simp [hM2, Prog.given, Prog.node]
      rw [this]; have := hroom.1.2; omega
    have hdl2 : M2.dealt false = 0 ∧ M2.dealt true = (Packed.count t true).1 := by
      have e : M2.dealt = ms.dealt := by rw [a1.grows.same.2.2.1, hMg.same.2.2.1]
      rw [e]; exact ⟨hs.2.2.2.1, hs.2.2.2.2⟩
    set st : packed.program.Packed :=
      { wide := p, summed := p2, layout := l, covers := s, kept_q := s1, kept := s2, zeros := i, ties := i1, served := v, named := v1, next := i2, in_transit := v2, places := i3, reveals := v3, given := s3, given_kept := s4, delta := w, clear := v4, outs := v5, reads := v6, outputs := v7, closed := b } with hst
    have hLst : LayoutIs st.layout t := by show LayoutIs l t; rw [hl]; exact hL
    have hg1' : Prog.Is st.summed M2 := hg1
    step with hidden_core (c := st) ht hLst hg1' a1.fine hdl2 (alloc.vec.Vec.deref s5.covers) hc' hpreL
      as ⟨hid, self', hh1, hh2, hh3, hh4, hh5, hh6⟩
    set H := hiddenWires t ((alloc.vec.Vec.deref s5.covers).val.map (·.val)) with hH
    set M3 := (M2.list H).2 with hM3
    have hgW : IsW self'.summed gv (M.given count.val (s6.val.map fpOf)).1 := hg2.ext_of hh4.1 hh4.2.1
    have hGhas : M2.Has (M.given count.val (s6.val.map fpOf)).1 count.val _ := Prog.node_has M _ _ _
    have hGhas3 : M3.Has (M.given count.val (s6.val.map fpOf)).1 count.val _ := hGhas.grows hh5
    have hM3w : M3.wires = M.wires + count.val := by simp [hM3, hM2, Prog.list, Prog.given, Prog.node]
    have hpreC : M3.PreLanes [((M2.list H).1, .num (fpOf field.Fp.ONE)),
        ((M.given count.val (s6.val.map fpOf)).1, .num (fpOf field.Fp.ONE))] := by
      have hHlen : (M2.list H).1.len = count.val := by simp [Prog.list, hHl]
      refine ⟨by simp, ?_, ?_⟩
      · simp only [List.headD_cons, Prog.PreNode, hHlen, hM3w]; have := hroom.1.1; omega
      · intro z hz
        simp only [List.headD_cons, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
        rcases hz with rfl | rfl
        · exact ⟨rfl, hh6.made, fun e he => by simp [By.reads] at he⟩
        · exact ⟨by simp [hHlen, Prog.given, Prog.node, Wv.run], hGhas3.made, fun e he => by simp [By.reads] at he⟩
    step with Prog.combine_spec hh2 hh3 hgW field.Fp.ONE field.Fp.ONE Prog.Claim.fp_one_ok Prog.Claim.fp_one_ok hpreC
      as ⟨w1, p3, hc1, hc2, hc3⟩
    have hso : self'.outs = v5 := by rw [hh1]
    have hsp : self'.outputs = v7 := by rw [hh1]
    have hq5 : q.val < v5.val.length := by have := hI.outs.1; simp only [pkOf] at this; rw [this]; exact hq
    step as ⟨z3, back, hz3, hback⟩
    step as ⟨w2, hw2⟩
    · simp [hback, hso, hq5]
    have hw21 : w2 = w1 := by
      subst hback; rw [hw2]; simp [alloc.vec.Vec.set_val_eq]
    rw [hw21]
    set M4 := (M3.combine (M2.list H).1 (fpOf field.Fp.ONE) (M.given count.val (s6.val.map fpOf)).1 (fpOf field.Fp.ONE))
      with hM4
    have hmade4 : M4.2.Made M4.1 := by
      have := Prog.lanes_has M3 (n := count.val) (l := [((M2.list H).1, .num (fpOf field.Fp.ONE)),
        ((M.given count.val (s6.val.map fpOf)).1, .num (fpOf field.Fp.ONE))]) (by simp [Prog.list, hHl])
      exact this.made
    step with Prog.points_at_spec hc1 hc2 hmade4 as ⟨s8, hs81, hs82⟩
    step as ⟨i5, hi5⟩
    step as ⟨z4, back1, hz4, hback1⟩
    have hks : keptStep t M at'.val count.val (covOf flying i4.val) to_w.val = M4 := by
      simp only [keptStep, hM4, hM3, hM2, hH, ← hgp, ← hcv, hcd, Prog.Claim.fp_one_of]
    have hsucc : laterModels t seat to_s.val to_w.val clear.val (covOf flying) (laterOf later) mw ms (j.val + 1) =
        ((laterModels t seat to_s.val to_w.val clear.val (covOf flying) (laterOf later) mw ms j.val).1, M4.2) := by
      rw [laterModels_succ, he]; simp only []; rw [← hM, hks]
    have hnR : ((laterOf later).getD j.val (.Receives, 0, 0, 0)).1 ≠ .Roots := by rw [he]; simp
    generalize hS : self'.summed = S at hh1 hh2 hh3 hh4 hh5 hc1 hc2 hc3
    subst hh1
    refine ⟨_, rfl, rfl, hI.advance hjL hent.distinct (fun j' _ _ hRj => absurd hRj hnR)
      (fun j' hj' q' hq' hqj => hent.onceQ j' hj' j.val hjL q' hq' hqj) rfl ?_ ?_ ?_ ?_ ?_ ?_ ⟨rfl, rfl⟩⟩
    · rw [hsucc]; exact hI.wide
    · rw [hsucc]; exact hc1
    · exact ⟨Ext.refl _, hg3.trans (hh4.trans hc3)⟩
    · exact ⟨fun _ => rfl, fun hR => absurd hR hnR⟩
    · refine ⟨?_, fun q' hq' => ?_, fun q' hq' => ?_, fun q' hq' => ?_⟩
      · simp [pkOfSt, pkOf, hback]
      · have hne : q' ≠ q.val := fun e => hq' (by rw [he, e]; rfl)
        simp only [outW, pkOfSt, pkOf, hback, alloc.vec.Vec.set_val_eq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne), ← List.getD_eq_getElem?_getD]
      · rw [he] at hq'; simp only [packed.program.Ends.Kept.injEq] at hq'; subst hq'
        simp only [outW, pkOfSt, hback, alloc.vec.Vec.set_val_eq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hq5, Option.getD_some, he]
        simp only []; rw [← hM, hks]; exact hc2
      · rw [he] at hq'; cases hq'
    · refine ⟨by simp [pkOfSt, pkOf, hback1], fun idx hidx => ?_, ?_, fun hc o ho => ?_⟩
      · simp only [pkOfSt, pkOf, hback1, alloc.vec.Vec.set_val_eq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by rw [hi5]; rw [he] at hidx; simpa using hidx),
          ← List.getD_eq_getElem?_getD]
      · unfold OutAt; rw [he]
        simp only [pkOfSt, hback1, alloc.vec.Vec.set_val_eq]
        intro ys
        have hget : (v7.val.set i5.val s8).getD (first.val + i4.val) default = s8 := by
          rw [List.getD_eq_getElem?_getD, ← hi5, List.getElem?_set_self (by rw [hi5]; exact hi4')]; rfl
        rw [hget, hs81 ys, hsucc, ← hM, hks]
      · simp only [pkOfSt, hback1, alloc.vec.Vec.set_val_eq] at ho
        rcases List.mem_or_eq_of_mem_set ho with ho | ho
        · exact hc o ho
        · rw [ho]; exact hs82
end Refine.MoulinMajorityFull.Packed
