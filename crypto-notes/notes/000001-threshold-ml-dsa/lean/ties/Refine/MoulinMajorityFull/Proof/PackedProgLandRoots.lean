import Refine.MoulinMajorityFull.Proof.PackedProgLandAdv
import Refine.MoulinMajorityFull.Proof.ProgramPackedCalls
open MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem later_roots (ht : Ok t) (seat keeps : Bool) (V : Dealt) (to_s to_w clear : Slice field.Fp)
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
    (hk : (later.val[j.val]'hj).1 = .Roots) :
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
  rw [← hends] at hk
  subst hk
  simp only []
  have hR : ((laterOf later).getD j.val (.Receives, 0, 0, 0)).1 = .Roots := by rw [he]
  have hroot := hent.roots j.val hjL hR
  rw [he] at hroot
  simp only at hroot
  have hnoR : ∀ j' < j.val, ((laterOf later).getD j' (.Receives, 0, 0, 0)).1 ≠ .Roots := fun j' hj' e =>
    by have := hent.onceRoots j' (by omega) j.val hjL e hR; omega
  have hm0 := laterModels_noRoots (t := t) (seat := seat) (toS := to_s.val) (toW := to_w.val) (clr := clear.val)
    (cov := covOf flying) (mw := mw) (ms := ms) hnoR
  have hwp : Prog.Is p (laterModels t seat to_s.val to_w.val clear.val (covOf flying) (laterOf later) mw ms j.val).1 := hI.wide
  rw [hm0] at hwp
  have hcnt := roots_le hjL hR
  rw [he] at hcnt
  simp only at hcnt
  have hfits := hent.room.2.2
  step with part_spec to_s at' count (fun hne => (hroot (by cases seat <;> simp_all)).2) as ⟨delta, hdelta⟩
  have hsucc := laterModels_succ (t := t) seat to_s.val to_w.val clear.val (covOf flying) (laterOf later) mw ms j.val
  rw [he] at hsucc
  simp only [hm0] at hsucc
  have hpn : mw.PreNode count.val := by
    have := hfits.1; unfold Prog.PreNode; omega
  have hK : ∀ q, ((laterOf later).getD j.val (.Receives, 0, 0, 0)).1 ≠ .Kept q := by intro q e; rw [he] at e; cases e
  have hC : ∀ q, ((laterOf later).getD j.val (.Receives, 0, 0, 0)).1 ≠ .Clear q := by intro q e; rw [he] at e; cases e
  have hQ : ∀ j' < (laterOf later).length, ∀ q, qOf ((laterOf later).getD j' (.Receives, 0, 0, 0)).1 = some q →
      qOf ((laterOf later).getD j.val (.Receives, 0, 0, 0)).1 = some q → j' = j.val := by
    intro j' _ q _ h2; rw [he] at h2; cases h2
  cases seat
  · simp only [Bool.false_eq_true, if_false]
    step as ⟨v8, hv8⟩
    step as ⟨s6, hs6⟩
    have hs60 : s6.val = [] := by simp_all
    step with Prog.given_spec hwp count s6 (by simp [hs60]) ⟨hpn, fun hf => by rw [hw.2.2] at hf; cases hf⟩
      as ⟨w1, p2, hg1, hg2, hg3, _hg4⟩
    rw [hs60] at hg1 hg2
    refine ⟨_, rfl, rfl, hI.advance hjL hent.distinct (fun j' hj' h1 h2 => hent.onceRoots j' hj' j.val hjL h1 h2)
      hQ rfl ?_ ?_ ⟨hg3, Ext.refl _⟩ ⟨fun e => absurd hR e, fun _ => ?_⟩
      ⟨rfl, fun _ _ => rfl, fun q e => absurd e (hK q), fun q e => absurd e (hC q)⟩
      ⟨rfl, fun _ _ => rfl, ?_, id⟩ (claims_of_forms hg3 _hg4)⟩
    · rw [hsucc]; simpa [rootsStep, pkOfSt] using hg1
    · rw [hsucc]; exact hI.summed
    · simp only [pkOfSt]; rw [hm0, he]; simpa [rootsStep] using hg2
    · unfold OutAt; rw [he]; simp only [pkOfSt, Bool.false_eq_true, if_false]; exact hoa
  · rw [if_pos rfl]
    obtain ⟨hca, hcb⟩ := hroot rfl
    have hmx : to_s.val.length ≤ Usize.max := by scalar_tac
    have hpl : (partW to_s.val at'.val count.val).length = count.val := by
      unfold partW; split_ifs with h0
      · simp
      · simp; omega
    step as ⟨v8, hv8⟩
    step with Prog.given_spec hwp count (alloc.vec.Vec.deref v8) (by
        intro x hx; rw [hv8] at hx; simp [alloc.vec.Vec.deref] at hx; rw [hdelta] at hx
        unfold partW at hx; split_ifs at hx with h0
        · simp at hx; rw [hx.2]; unfold FpOk field.Fp.ZERO; simp
        · exact hok.1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
      ⟨hpn, fun _ => by simp [hv8, alloc.vec.Vec.deref, hdelta, hpl]⟩ as ⟨w1, p2, hg1, hg2, hg3, _hg4⟩
    have hdv : ((alloc.vec.Vec.deref v8).val.map fpOf) = (partW to_s.val at'.val count.val).map fpOf := by
      simp [hv8, alloc.vec.Vec.deref, hdelta]
    rw [hdv] at hg1 hg2
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨s7, hs7⟩
    step with fp_to_vec as ⟨v9, hv9⟩
    step as ⟨s8, hs8⟩
    step as ⟨i7, hi7⟩
    step as ⟨z3, back, hz3, hback⟩
    refine ⟨_, rfl, rfl, hI.advance hjL hent.distinct (fun j' hj' h1 h2 => hent.onceRoots j' hj' j.val hjL h1 h2)
      hQ rfl ?_ ?_ ⟨hg3, Ext.refl _⟩ ⟨fun e => absurd hR e, fun _ => ?_⟩
      ⟨rfl, fun _ _ => rfl, fun q e => absurd e (hK q), fun q e => absurd e (hC q)⟩
      ⟨?_, fun idx hidx => ?_, ?_, fun hc o ho => ?_⟩ (claims_of_forms hg3 _hg4)⟩
    · rw [hsucc]; simpa [rootsStep, pkOfSt] using hg1
    · rw [hsucc]; exact hI.summed
    · simp only [pkOfSt]; rw [hm0, he]; simpa [rootsStep] using hg2
    · simp [pkOfSt, pkOf, hback]
    · simp only [pkOfSt, pkOf, hback, alloc.vec.Vec.set_val_eq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by rw [hi7]; rw [he] at hidx; simpa using hidx), ← List.getD_eq_getElem?_getD]
    · unfold OutAt; rw [he]
      simp only [pkOfSt, hback, alloc.vec.Vec.set_val_eq, if_true]
      have hget : (v7.val.set i7.val s8).getD (first.val + i4.val) default = s8 := by
        rw [List.getD_eq_getElem?_getD, ← hi7, List.getElem?_set_self (by rw [hi7]; exact hi4')]; rfl
      rw [hget, hs8, hv9, hs7]
      simp only [List.slice, partW]
      split_ifs with h0
      · rw [h0] at hcb; simp at hcb; rw [h0]; simp [hcb]
      · rw [hi5, hi6]
        have : at'.val + count.val - (at'.val - count.val) = 2 * count.val := by omega
        rw [this]
    · simp only [pkOfSt, hback, alloc.vec.Vec.set_val_eq] at ho
      rcases List.mem_or_eq_of_mem_set ho with ho | ho
      · exact hc o ho
      · rw [ho, hs8]
        intro x hx
        rw [hv9, hs7] at hx
        simp only [List.slice] at hx
        exact hok.1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
end Refine.MoulinMajorityFull.Packed
