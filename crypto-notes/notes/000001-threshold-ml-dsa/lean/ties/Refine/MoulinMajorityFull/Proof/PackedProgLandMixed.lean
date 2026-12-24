import Refine.MoulinMajorityFull.Proof.PackedProgLandAdd
import Refine.MoulinMajorityFull.Proof.PackedProgLandAdv
import Refine.MoulinMajorityFull.Proof.ProgramPackedCalls
open MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem later_mixed (ht : Ok t) (seat keeps : Bool) (V : Dealt) (to_s to_w clear : Slice field.Fp)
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
    (hk : ∃ m, (later.val[j.val]'hj).1 = .Mixed m) :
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
  obtain ⟨m, hk⟩ := hk
  rw [← hends] at hk
  subst hk
  simp only []
  obtain ⟨hmW, hmM, hmB⟩ := hent.mixed j.val hjL m (by rw [he])
  rw [he] at hmB
  simp only at hmB
  have hwp : Prog.Is p (laterModels t seat to_s.val to_w.val clear.val (covOf flying) (laterOf later) mw ms j.val).1 := hI.wide
  have hmW' : IsW p m (wv m) := hmW.ext_of hI.ext.1.1 hI.ext.1.2.1
  obtain ⟨-, -, hfol⟩ := laterModels_wide (t := t) seat to_s.val to_w.val clear.val (covOf flying) (laterOf later) mw ms j.val
  step with Prog.points_at_spec hwp hmW' (laterModels_made hmM j.val) as ⟨out, hout1, hout2⟩
  step as ⟨v8, hv8⟩
  subst hv8
  have hol : v8.val.length = if seat then (wv m).len else 0 := by
    have := congrArg List.length (hout1 (fun _ => 0))
    simp only [List.length_map, Prog.pointsAt, hfol, hw.2.2] at this
    cases seat <;> simp_all [Wv.all]
  step with land_add_spec to_s at' v8 hout2 hok.1 (by
      intro hne; rw [hol] at hne ⊢; cases seat <;> simp_all) as ⟨out1, ho1, ho2, ho3⟩
  step as ⟨i6, hi6⟩
  step as ⟨z3, back, hz3, hback⟩
  refine ⟨_, rfl, rfl, hI.advance_out hjL hent.distinct (by rw [he]; simp) rfl ⟨?_, fun idx hidx => ?_, ?_, fun hc o ho => ?_⟩⟩
  · simp [pkOfSt, pkOf, hback]
  · simp only [pkOfSt, pkOf, hback, alloc.vec.Vec.set_val_eq]
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by rw [hi6]; rw [he] at hidx; simpa using hidx), ← List.getD_eq_getElem?_getD]
  · unfold OutAt; rw [he]
    simp only [pkOfSt, hback, alloc.vec.Vec.set_val_eq]
    intro ys
    have hget : (v7.val.set i6.val out1).getD (first.val + i4.val) default = out1 := by
      rw [List.getD_eq_getElem?_getD, ← hi6, List.getElem?_set_self (by rw [hi6]; exact hi4')]; rfl
    rw [hget, ho3, ← hout1 ys]
    refine List.ext_getElem (by
      simp only [List.length_map, List.length_range, List.length_zipWith, List.length_drop, hol]
      cases seat
      · simp
      · have := hmB rfl; simp; omega) fun k h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith]
    simp only [List.length_map, List.length_range] at h1
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ (by cases seat <;> simp_all <;> omega)]
    simp
  · simp only [pkOfSt, hback, alloc.vec.Vec.set_val_eq] at ho
    rcases List.mem_or_eq_of_mem_set ho with ho | ho
    · exact hc o ho
    · rw [ho]; exact ho2
end Refine.MoulinMajorityFull.Packed
