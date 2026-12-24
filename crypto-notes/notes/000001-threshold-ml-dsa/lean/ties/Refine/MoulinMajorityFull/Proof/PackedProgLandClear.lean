import Refine.MoulinMajorityFull.Proof.CircuitAt
import Refine.MoulinMajorityFull.Proof.PackedProgLandKeptBase
import Refine.MoulinMajorityFull.Proof.ProgramPackedCalls
open MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem later_clear (ht : Ok t) (seat keeps : Bool) (V : Dealt) (to_s to_w clear : Slice field.Fp)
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
    (hk : ∃ q, (later.val[j.val]'hj).1 = .Clear q) :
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
  obtain ⟨hq, hcnt, hcov, -, hclr⟩ := hent.kept j.val hjL q.val hQ
  rw [he] at hcnt hcov hclr
  simp only at hcnt hcov hclr
  have hclr' := hclr q rfl
  have hpos : 0 < count.val := by have := hent.countPos j.val hjL q.val hQ; rw [he] at this; simpa using this
  have hsum := laterModels_summed (t := t) seat to_s.val to_w.val clear.val (covOf flying) (laterOf later) mw ms hs.2.1
    (fun j' hj' q' hq' => ((hent.kept j' hj' q' hq').2.1).symm) j.val hjL.le
  have hp1 : Prog.Is p1 (laterModels t seat to_s.val to_w.val clear.val (covOf flying) (laterOf later) mw ms j.val).2 :=
    hI.summed
  set M := (laterModels t seat to_s.val to_w.val clear.val (covOf flying) (laterOf later) mw ms j.val).2 with hM
  obtain ⟨hMf, hMg, hMw, hMl, hMk⟩ := hsum
  have hkc := keptCount_take_le (laterOf later) (j.val + 1)
  rw [keptCount_take_succ (laterOf later) hjL, he] at hkc
  simp only [kc1] at hkc
  have hroom := hent.room
  have hmx : clear.val.length ≤ Usize.max := by scalar_tac
  step as ⟨i5, hi5⟩
  step as ⟨s6, hs6⟩
  have hs6v : s6.val.map fpOf = clearPts clear.val at'.val count.val := by
    rw [hs6, hi5]; simp [List.slice, clearPts]
  have hs6ok : ∀ x ∈ s6.val, FpOk x := by
    intro x hx; rw [hs6] at hx; simp only [List.slice] at hx
    exact hok.2.2 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  have hs6l : s6.val.length = count.val := by
    have := congrArg List.length hs6v; simp [clearPts] at this; omega
  have hpreK : M.PreKeep (s6.val.map fpOf) := by
    unfold Prog.PreKeep; simp only [List.length_map, hs6l]; have := hroom.2.1; omega
  step with Prog.keep_spec hp1 s6 hs6ok hpreK as ⟨numbers, p2, hk1, hk2, hk3⟩
  set M2 := (M.keep (s6.val.map fpOf)).2 with hM2
  have a1 : Prog.Adds (ptsS t V) M M2 0 := Prog.keep_adds hMf _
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
  have hM2l : M2.lists = M.lists := by simp only [hM2, Prog.keep]; split_ifs <;> rfl
  have hpreL : M2.PreList (hiddenWires t ((alloc.vec.Vec.deref s5.covers).val.map (·.val))) := by
    unfold Prog.PreList; rw [hHl, hM2l]; have := hroom.1.2; omega
  have hdl2 : M2.dealt false = 0 ∧ M2.dealt true = (Packed.count t true).1 := by
    have e : M2.dealt = ms.dealt := by rw [a1.grows.same.2.2.1, hMg.same.2.2.1]
    rw [e]; exact ⟨hs.2.2.2.1, hs.2.2.2.2⟩
  set st : packed.program.Packed :=
    { wide := p, summed := p2, layout := l, covers := s, kept_q := s1, kept := s2, zeros := i, ties := i1, served := v, named := v1, next := i2, in_transit := v2, places := i3, reveals := v3, given := s3, given_kept := s4, delta := w, clear := v4, outs := v5, reads := v6, outputs := v7, closed := b } with hst
  have hLst : LayoutIs st.layout t := by show LayoutIs l t; rw [hl]; exact hL
  have hk1' : Prog.Is st.summed M2 := hk1
  step with hidden_core (c := st) ht hLst hk1' a1.fine hdl2 (alloc.vec.Vec.deref s5.covers) hc' hpreL
    as ⟨hid, self', hh1, hh2, hh3, hh4, hh5, hh6⟩
  set H := hiddenWires t ((alloc.vec.Vec.deref s5.covers).val.map (·.val)) with hH
  set M3 := (M2.list H).2 with hM3
  step with Prog.one_spec hh2 as ⟨w1, hw1⟩
  have hcl32 : count.val < 2 ^ 32 := by have := hroom.2.1; omega
  step with Prog.Vec.Wires.repeat_spec self'.summed w1 count hcl32 as ⟨one, hone⟩
  have hF1 : Fp1 field.Fp.ONE 1 := ⟨by rw [Prog.Claim.fp_one_val]; decide, by rw [Prog.Claim.fp_one_val]; simp⟩
  simp only [program.By.ONE]
  step with Circ.number_spec field.Fp.ONE 1 hF1 as ⟨b1, hb1⟩
  have hnum : numbers.val = M.kept.length := by rw [hk2]; rfl
  have hnk : numbers.val + 1 < 2 ^ 31 := by rw [hnum]; have := hroom.2.1; omega
  step with Circ.kept_spec field.Fp.ONE 1 numbers hF1 hnk as ⟨b2, hb2⟩
  step as ⟨s8, hs8⟩
  have a2 := Prog.list_adds a1.fine H
  have hM3k : M3.kept = M2.kept := by simp [hM3, Prog.list]
  have hM3w : M3.wires = M.wires := by simp only [hM3, Prog.list, hM2, Prog.keep]; split_ifs <;> rfl
  have hM3f : M3.follows = M.follows := by simp only [hM3, Prog.list, hM2, Prog.keep]; split_ifs <;> rfl
  have hM3one : M3.one = M.one := by simp only [hM3, Prog.list, hM2, Prog.keep, Prog.one]; split_ifs <;> rfl
  have hHlen : (M2.list H).1.len = count.val := by simp [Prog.list, hHl]
  have hpreL2 : M3.PreLanes [((M2.list H).1, By.one), (Wv.rep M3.one count.val, By.kept 1 M.kept.length)] := by
    refine ⟨by simp, ?_, ?_⟩
    · simp only [List.headD_cons, Prog.PreNode, hHlen, hM3w]; have := hroom.1.1; omega
    · intro z hz
      simp only [List.headD_cons, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with rfl | rfl
      · exact ⟨rfl, hh6.made, fun e he => by simp [By.one, By.reads] at he⟩
      · refine ⟨by simp [Wv.rep, hHlen], fun i hi => ?_, fun e he => by simp [By.reads] at he⟩
        simp [Wv.rep, Wv.get]; exact a2.fine.one
  have hkk : ∀ z ∈ [((M2.list H).1, By.one), (Wv.rep M3.one count.val, By.kept 1 M.kept.length)], ∀ s f,
      z.2 = .kept s f → M3.follows = false → f + z.1.len ≤ M3.kept.length := by
    intro z hz s f e hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · simp [By.one] at e
    · simp only [By.kept.injEq] at e
      obtain ⟨-, rfl⟩ := e
      rw [hM3k]; simp only [hM2, Prog.keep]
      rw [hM3f] at hf; rw [if_neg (by simp [hf])]
      simp [Wv.rep, hs6l]
  step with Prog.lanes_spec hh2 s8 (by rw [hs8]; simp) _ (by
      rw [hs8]
      refine List.Forall₂.cons ⟨hh3, hb1⟩ (List.Forall₂.cons ⟨?_, ?_⟩ List.Forall₂.nil)
      · rw [hw1] at hone; exact hone
      · rw [hnum] at hb2; exact hb2) hpreL2 hkk as ⟨w2, p3, hl1, hl2, hl3⟩
  set M4 := M3.lanes [((M2.list H).1, By.one), (Wv.rep M3.one count.val, By.kept 1 M.kept.length)] with hM4
  have hso : self'.outs = v5 := by rw [hh1]
  have hq5 : q.val < v5.val.length := by have := hI.outs.1; simp only [pkOf] at this; rw [this]; exact hq
  step as ⟨z3, back, hz3, hback⟩
  step as ⟨w3, hw3⟩
  · simp [hback, hso, hq5]
  have hw32 : w3 = w2 := by
    subst hback; rw [hw3]; simp [alloc.vec.Vec.set_val_eq]
  rw [hw32]
  have hmade4 : M4.2.Made M4.1 := (Prog.lanes_has M3 (n := count.val) (by simp [Prog.list, hHl])).made
  step with Prog.points_at_spec hl1 hl2 hmade4 as ⟨s9, hs91, hs92⟩
  step as ⟨i6, hi6⟩
  step as ⟨z4, back1, hz4, hback1⟩
  have hks : clearStep t M at'.val count.val (covOf flying i4.val) clear.val = M4 := by
    simp only [clearStep, hM4, hM3, hM2, hH, ← hs6v, ← hcv, hcd]; rfl
  have hsucc : laterModels t seat to_s.val to_w.val clear.val (covOf flying) (laterOf later) mw ms (j.val + 1) =
      ((laterModels t seat to_s.val to_w.val clear.val (covOf flying) (laterOf later) mw ms j.val).1, M4.2) := by
    rw [laterModels_succ, he]; simp only []; rw [← hM, hks]
  have hnR : ((laterOf later).getD j.val (.Receives, 0, 0, 0)).1 ≠ .Roots := by rw [he]; simp
  clear hone hw1 hz3 hz4
  generalize hS : self'.summed = S at hh1 hh2 hh3 hh4 hh5 hl1 hl2 hl3
  subst hh1
  refine ⟨_, rfl, rfl, hI.advance hjL hent.distinct (fun j' _ _ hRj => absurd hRj hnR)
    (fun j' hj' q' hq' hqj => hent.onceQ j' hj' j.val hjL q' hq' hqj) rfl ?_ ?_ ?_ ?_ ?_ ?_ ⟨rfl, rfl⟩⟩
  · rw [hsucc]; exact hI.wide
  · rw [hsucc]; exact hl1
  · exact ⟨Ext.refl _, hk3.trans (hh4.trans hl3)⟩
  · exact ⟨fun _ => rfl, fun hR => absurd hR hnR⟩
  · refine ⟨?_, fun q' hq' => ?_, fun q' hq' => ?_, fun q' hq' => ?_⟩
    · simp [pkOfSt, pkOf, hback]
    · have hne : q' ≠ q.val := fun e => hq' (by rw [he, e]; rfl)
      simp only [outW, pkOfSt, pkOf, hback, alloc.vec.Vec.set_val_eq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne), ← List.getD_eq_getElem?_getD]
    · rw [he] at hq'; cases hq'
    · rw [he] at hq'; simp only [packed.program.Ends.Clear.injEq] at hq'; subst hq'
      simp only [outW, pkOfSt, hback, alloc.vec.Vec.set_val_eq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hq5, Option.getD_some, he]
      simp only []; rw [← hM, hks]; exact hl2
  · refine ⟨by simp [pkOfSt, pkOf, hback1], fun idx hidx => ?_, ?_, fun hc o ho => ?_⟩
    · simp only [pkOfSt, pkOf, hback1, alloc.vec.Vec.set_val_eq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by rw [hi6]; rw [he] at hidx; simpa using hidx),
        ← List.getD_eq_getElem?_getD]
    · unfold OutAt; rw [he]
      simp only [pkOfSt, hback1, alloc.vec.Vec.set_val_eq]
      intro ys
      have hget : (v7.val.set i6.val s9).getD (first.val + i4.val) default = s9 := by
        rw [List.getD_eq_getElem?_getD, ← hi6, List.getElem?_set_self (by rw [hi6]; exact hi4')]; rfl
      rw [hget, hs91 ys, hsucc, ← hM, hks]
    · simp only [pkOfSt, hback1, alloc.vec.Vec.set_val_eq] at ho
      rcases List.mem_or_eq_of_mem_set ho with ho | ho
      · exact hc o ho
      · rw [ho]; exact hs92
end Refine.MoulinMajorityFull.Packed
