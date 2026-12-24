import Refine.MoulinMajorityFull.Proof.PackedProgLandAdv
open MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem later_lands (ht : Ok t) (seat keeps : Bool) (V : Dealt) (to_s to_w clear : Slice field.Fp)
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
    (hk : (later.val[j.val]'hj).1 = .Receives ∨ (later.val[j.val]'hj).1 = .Bits) :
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
  have hlen := hent.lands j.val hjL
  rw [he] at hlen
  simp only at hlen
  have hout := hent.outputsLen
  have hi4' : first.val + i4.val < v7.val.length := by
    have := hI.outputs.1; simp only [pkOf] at this; rw [this]; omega
  have hoa := hI.output_at hjL hent.distinct
  rw [he] at hoa
  simp only [pkOf] at hoa
  rcases hk with hk | hk
  · rw [← hends] at hk
    subst hk
    simp only []
    cases seat
    · simp only [Bool.false_eq_true, if_false, spec_ok]
      refine ⟨_, rfl, rfl, hI.advance_out hjL hent.distinct (by rw [he]; simp) rfl ⟨rfl, fun _ _ => rfl, ?_, id⟩⟩
      unfold OutAt; rw [he]; simp only [pkOfSt, Bool.false_eq_true, if_false]; exact hoa
    · rw [if_pos rfl]
      have hb := hlen.1 rfl rfl
      have hmx : to_s.val.length ≤ Usize.max := by scalar_tac
      step as ⟨i5, hi5⟩
      step as ⟨s6, hs6⟩
      step with fp_to_vec as ⟨v8, hv8⟩
      step as ⟨s7, hs7⟩
      step as ⟨i6, hi6⟩
      step as ⟨z3, back, hz3, hback⟩
      refine ⟨_, rfl, rfl, hI.advance_out hjL hent.distinct (by rw [he]; simp) rfl ⟨?_, fun idx hidx => ?_, ?_, fun hc o ho => ?_⟩⟩
      · simp [pkOfSt, pkOf, hback]
      · simp only [pkOfSt, pkOf, hback, alloc.vec.Vec.set_val_eq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by rw [hi6]; rw [he] at hidx; simpa using hidx), ← List.getD_eq_getElem?_getD]
      · unfold OutAt; rw [he]
        simp only [pkOfSt, hback, alloc.vec.Vec.set_val_eq, if_true]
        have hget : (v7.val.set i6.val s7).getD (first.val + i4.val) default = s7 := by
          rw [List.getD_eq_getElem?_getD, ← hi6, List.getElem?_set_self (by rw [hi6]; exact hi4')]; rfl
        rw [hget, hs7, hv8, hs6]
        simp only [List.slice, partW]
        split_ifs with h0
        · rw [h0] at hb ⊢; simp at hb; simp [hb]
        · rw [hi5]; simp
      · simp only [pkOfSt, hback, alloc.vec.Vec.set_val_eq] at ho
        rcases List.mem_or_eq_of_mem_set ho with ho | ho
        · exact hc o ho
        · rw [ho, hs7]
          intro x hx
          rw [hv8, hs6] at hx
          simp only [List.slice] at hx
          exact hok.1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  · rw [← hends] at hk
    subst hk
    simp only []
    cases seat
    · simp only [Bool.false_eq_true, if_false, spec_ok]
      refine ⟨_, rfl, rfl, hI.advance_out hjL hent.distinct (by rw [he]; simp) rfl ⟨rfl, fun _ _ => rfl, ?_, id⟩⟩
      unfold OutAt; rw [he]; simp only [pkOfSt, Bool.false_eq_true, if_false]; exact hoa
    · rw [if_pos rfl]
      have hb := hlen.2 rfl rfl
      have hmx : clear.val.length ≤ Usize.max := by scalar_tac
      step as ⟨i5, hi5⟩
      step as ⟨s6, hs6⟩
      step with fp_to_vec as ⟨v8, hv8⟩
      step as ⟨s7, hs7⟩
      step as ⟨i6, hi6⟩
      step as ⟨z3, back, hz3, hback⟩
      refine ⟨_, rfl, rfl, hI.advance_out hjL hent.distinct (by rw [he]; simp) rfl ⟨?_, fun idx hidx => ?_, ?_, fun hc o ho => ?_⟩⟩
      · simp [pkOfSt, pkOf, hback]
      · simp only [pkOfSt, pkOf, hback, alloc.vec.Vec.set_val_eq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by rw [hi6]; rw [he] at hidx; simpa using hidx), ← List.getD_eq_getElem?_getD]
      · unfold OutAt; rw [he]
        simp only [pkOfSt, hback, alloc.vec.Vec.set_val_eq, if_true]
        have hget : (v7.val.set i6.val s7).getD (first.val + i4.val) default = s7 := by
          rw [List.getD_eq_getElem?_getD, ← hi6, List.getElem?_set_self (by rw [hi6]; exact hi4')]; rfl
        rw [hget, hs7, hv8, hs6]
        simp only [List.slice, clearPts]
        rw [hi5]; simp
      · simp only [pkOfSt, hback, alloc.vec.Vec.set_val_eq] at ho
        rcases List.mem_or_eq_of_mem_set ho with ho | ho
        · exact hc o ho
        · rw [ho, hs7]
          intro x hx
          rw [hv8, hs6] at hx
          simp only [List.slice] at hx
          exact hok.2.2 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

end Refine.MoulinMajorityFull.Packed
