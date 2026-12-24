import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateEarly
import Refine.MoulinMajorityFull.Proof.DealSend
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t tt : MoulinMajority.Task G} {c : quorum.Quorum}
variable {d : coordinator.Relay} {D : RunState G}
open Refine.MoulinMajorityFull.Coordinator.AtRunState'
variable [X : MoulinMajority.Rust.Ext]
theorem runState_deal (e : RunStateAt tt t d D) (k0 : t.slots = 0) (h : Before D) (n : D.l.n = 1) {sz : dealt.Sizes} (hs : SizesIs sz t.plan) (made : sz.made.val = 40000 * t.attempts)
    (more : alloc.vec.Vec wire.Field) (data : alloc.vec.Vec (alloc.vec.Vec U8))
    (fi : List.Forall₂ (FieldIs t 1 false) more.val [.octets t.partyList, .word 64]) (ot : ∀ c ∈ more.val, c.other_entry.val.length ≤ 4)
    (few : data.val.length ≤ 4) (wd : (Rust.owned data.val).getD 1 [] = D.nu) (bd ec li) :
    Meets X.toTables (runStateLine tt) endKind (prep.deal coordinator.Relay.Insts.Moulin_majority_fullPrepRunning d sz more data) (((role (G := G)).head bd ec li false .other).run D)
      (runStateLine tt d) fun r d' v => RunStateAt tt t d' v.2 ∧ ∃ fs' pts c ld y, r = .Ok (pts, c, ld) ∧ v.1 = .done y ∧ RunStateFrom X.toTables D fs' ld v.2 y ∧
        dealt.Points.Insts.CoreDefaultDefault.default = ok pts ∧ SizesMade sz pts c pts ∧
        ∀ pt, Prog.Is c (Prog.start true pt sz.signs.val (sizesDealt sz)) := by
  obtain ⟨e0, rfl, e1⟩ := e
  have hc := e0.group
  have big := Out.wide hc.wide
  have ks := ks_small hc
  obtain ⟨S, key, K, q⟩ := Plain.form ⟨hc.batch, k0⟩
  have K32 : K ≤ 32 := by have := hc.batch.1; rw [q] at this; exact this.2.2.2.2.1
  have pl : D.l.task.plan.signs = 62716 * K ∧ D.l.task.plan.masks = 3981 * K ∧ D.l.task.plan.kept = 6130 * K + 2816 ∧ D.l.task.plan.keptModQ = 5632 * K ∧
      D.l.task.attempts = K := by rw [q]; simp [Task.plan, Task.attempts]
  have hP : Check.Sized D.l.task.plan := by rw [q]; have := hc.batch.1; rw [q] at this; have := this.2.2.2.1; simp only [Check.Sized, Task.plan]; omega
  obtain ⟨ds, e2, d0, d1, ed, k0', to0, c0, k1, to1, c1⟩ := spec_imp_exists (dealt_deals_spec D.l.task (fun _ _ _ u => by rw [q] at u; cases u) sz hs hP
    (by omega) (by omega) (by omega))
  have nw : D.l.task.receivers = ∅ := by rw [q]; rfl
  have hd : DealsAre ds D.l.task := ⟨d0, d1, ed, ⟨k0', by simp [to0], c0⟩, ⟨k1, by simp [to1, nw], c1⟩⟩
  obtain ⟨f, e3, ff⟩ := spec_imp_exists (dealt_fields_spec hc.ok hc.batch.1 (Out.small hc) hd hc.is 1 false)
  obtain ⟨s1, s2, s3, s4, -⟩ := hs
  obtain ⟨room, e4, -⟩ := spec_imp_exists (dealt_room_spec sz (by omega))
  let dl := alloc.slice.Slice.into_vec (Array.make 2#usize [alloc.vec.Vec.new U8, alloc.vec.Vec.new U8] (by simp)).to_slice
  have dv : dl.val = [.new U8, .new U8] := by simp [dl, alloc.slice.Slice.into_vec, Array.to_slice, Array.make, alloc.vec.Vec.val]
  have fl := ff.length_eq; have ml := fi.length_eq
  have F : D.l.task.rounds.getD D.l.n [] = [.deal false, .deal true, .octets D.l.task.partyList, .word 64] :=
    (if_pos h.attempts).symm.trans ((Early.fields_first ⟨hc.batch, k0⟩ h.attempts).2.1 n)
  have hw : Computes X.toTables D.word D.nu := by
    unfold RunState.word; dsimp only; rw [if_neg (by simp [h.attempts]), if_pos n]; exact computes_pure _
  obtain ⟨p0, ep, z⟩ : ∃ p : dealt.Points, dealt.Points.Insts.CoreDefaultDefault.default = ok p ∧ (p.plain : alloc.vec.Vec field.Fp).val = [] :=
    ⟨⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩, by simp [dealt.Points.Insts.CoreDefaultDefault.default, secret.Secret.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default], rfl⟩
  refine meets_weaken (deal_meets (runState_running_from tt D) hc.wide ⟨e0, rfl, e1⟩ sz ⟨by simp [sizesDealt], by simp only [sizesDealt]; simp; omega⟩ more data
    (own := none) (dl := dl) ⟨e2, e4, ⟨_, rfl, e3⟩, by simp only [prep.dealing, prep.Running.link.default, Std.lift, bind_tc_ok, dl], ⟨by simp at fl ml; omega, by simp [dv]; omega⟩, fun fs dt a b => ⟨?_, rfl, rfl, rfl⟩,
      fun _ _ _ _ _ _ _ _ => by rw [prep.taking, ep]; exact (spec_ok _).2 fun u => (u z).elim⟩) (fun _ _ a => a) ?_
  · refine (runState_round e0 h (by rw [if_pos k0]; omega) (.inl k0) (by rw [F, a, n]; exact List.rel_append ff fi) (fun x u => ?_) hw (fun k g u ad => ?_) (absurd k0)).2 _ _ _ _
    · rcases List.mem_append.1 (a ▸ u) with u | u
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem u
        have := (List.forall₂_iff_get.1 ff).2 k hk (fl ▸ hk)
        have k2 : k < 2 := by simpa [fl] using hk
        simp only [List.get_eq_getElem] at this
        generalize f.val[k] = x at this
        interval_cases k <;> (have a := this.2.2.2.1.length_eq; rw [show x.other_entry = x.entry from this.2.2.2.2.1, a]; simp [dealForm])
      · exact ot x u
    · rw [F] at u
      rcases k with _ | _ | _ | _ | k <;> simp at u <;> subst u <;> first | exact ad.elim | skip
      rw [b, dv, ← wd]; rfl
  · rintro r d' v ⟨a, fs', p₀, pts, c, ld, y, -, er, ev, o, tk, sm⟩
    obtain rfl : p0 = p₀ := by rw [prep.taking, ep] at tk; simpa using tk
    obtain ⟨pr, rfl⟩ := sm.1 z
    exact ⟨a, fs', _, c, ld, y, er, ev, o, ep, sm, pr⟩
end Refine.MoulinMajorityFull.Coordinator
