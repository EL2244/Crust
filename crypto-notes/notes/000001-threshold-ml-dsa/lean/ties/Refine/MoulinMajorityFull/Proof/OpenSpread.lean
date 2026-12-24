import Refine.MoulinMajorityFull.Proof.OpenList
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {S : Type}
variable {F Self : Type} {m : ℕ} [Fact m.Prime]
variable (OpI : open.Opens F) (L : Laws OpI.fieldScalarInst m) (I : open.Opener Self) (line : Self → Line)
  (p : Role G S) (Rel : Self → S → Prop) (ridOf : S → Bytes) (taskOf : S → MoulinMajority.Task G) (member : Bool)
  (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool → Step → Prop)
  (Out : alloc.vec.Vec wire.Field → link.received.Received → S → Landing G → Prop)

theorem open_spread_meets (hI : RunningCore X.toTables I.prepRunningInst line p Rel ridOf taskOf member Flight Out)
    (h : Half m) {t : MoulinMajority.Task G} {cr : quorum.Quorum} (hO : PartyIs I cr t (fun q => ∃ σ, Rel q σ))
    (hmis : ∀ q (rows : Slice F) (first : Usize) s', Rel q s' → I.misfits OpI q rows first ⦃ q' => Rel q' s' ∧ line q' = line q ⦄)
    (hafter : ∀ e li sp (s' : S), ∃ s'', (p.after e li sp).run s' = pure ((), s'') ∧ ∀ x', Rel x' s' → Rel x' s'')
    {x : Self} {s : S} (hx : Rel x s) {keep : OutputShares} {serve : (y : Ask) → StateT S Prg y.Ans}
    {n : ℕ × ℕ} {xv : OutputShares → Vals} {step : Step} (nm : wire.Name) (points : secret.Secret (alloc.vec.Vec F)) (count : Usize)
    (hF : ∀ fs dt, Formed OpI (.Spread nm) count points fs dt → Flight fs dt s (spreadBody t n xv keep) t.parties true true step)
    (hq : ∀ fs dt l' s' y, Formed OpI (.Spread nm) count points fs dt →
      exec X.toTables ((p.head (spreadBody t n xv keep) t.parties true true step).run s).run (line x) =
        (.ok (.ok (.done y, s')), l') → p.Quiet Rel y s')
    (hv : ∀ fs dt ld s' y, Formed OpI (.Spread nm) count points fs dt → Out fs ld s' y →
      (∀ j k, h.other (y.lst j k)) ∧ (∀ j k, groupsN count.val t.f ≤ k → y.lst j k = 0) ∧
      ∀ x' σ', Rel x' σ' → I.spread_rows OpI.fieldScalarInst x' ld 0#usize (alloc.vec.Vec.deref points) ⦃ rows =>
        Goods L rows.val ∧ rows.val.map L.val = (List.range t.partyList.length).flatMap fun k =>
          rowAt h t y k (groupsN count.val t.f) ⦄)
    {b : U32} (hB : OpI.fieldScalarInst.BITS = ok b) (hb : b.val ≤ 64) (hpts : Goods L points.val)
    (hfp : points.val.length * b.val ≤ Usize.max)
    (hc : groupsN count.val t.f * t.partyList.length < 2 ^ 32)
    (hm : groupsN count.val t.f * t.partyList.length * t.partyList.length ≤ Usize.max) :
    Meets X.toTables line endKind (open.spread OpI I x nm points count) ((lateP p keep serve (spreadHead t n xv step)).run s)
      (line x) fun r x' v => Rel x' v.2 ∧ ∃ sy y, r = .Ok sy ∧ v.1 = .done y ∧ sy.count = count ∧ Goods L sy.values.val ∧
        sy.values.val.map L.val = halfRow h (y 0) (groupsN count.val t.f)  := by
  obtain ⟨e, he, -⟩ := spec_imp_exists (Bits.write_values_spec L hB hb (alloc.vec.Vec.deref points)
    (by simpa [open_deref_val, Goods] using hpts) (by simpa [open_deref_val] using hfp))
  obtain ⟨v, hv0⟩ : ∃ v, wire.Vector.of OpI.fieldScalarInst count = ok v := by
    unfold wire.Vector.of; rw [hB, bind_tc_ok]
    obtain ⟨mm, hmm, -⟩ := spec_imp_exists L.modulus; rw [hmm, bind_tc_ok]; exact ⟨_, rfl⟩
  unfold open.spread
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, he, hv0, Std.lift]
  obtain ⟨f, hf0, -⟩ := spec_imp_exists (field_of_spec (wire.Route.Spread nm) (alloc.slice.Slice.into_vec (Array.make 1#usize [v] (by simp)).to_slice))
  rw [hf0, bind_tc_ok]
  have hformed : Formed OpI (.Spread nm) count points (alloc.slice.Slice.into_vec (Array.make 1#usize [f] (by simp)).to_slice)
      (alloc.slice.Slice.into_vec (Array.make 1#usize [e] (by simp)).to_slice) := by
    refine ⟨v, f, e, hv0, ?_, he, rfl, rfl⟩
    rw [← hf0]; congr 1
  have hland := landsLate_after (keep := keep) hI
    (Outgoing.mk (spreadBody t n xv) t.parties true true step) hx (hF _ _ hformed) (fun l' s' y => hq _ _ l' s' y hformed)
    (fun s' => hafter _ _ _ s')
  have hf1 := f_lt_olds hO.task
  refine meets_round_late hland ?_ ?_
  · rintro d L' r l σ' ⟨hR', y, s'', hOut, rfl, rfl⟩
    obtain ⟨hz, hcz, hrows⟩ := hv _ _ d s'' y hformed hOut
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, PartySteps.bind]
    obtain ⟨rows, hrw, hgr, hrm⟩ := spec_imp_exists (hrows L' σ' hR')
    rw [hrw, bind_tc_ok]
    rw [range_flatMap_rowAt] at hrm
    have hrl : rows.val.length = groupsN count.val t.f * t.partyList.length := by
      rw [← List.length_map L.val, hrm, rowsOf_length]
    have hpos : 0 < t.partyList.length := by omega
    have hdv : (alloc.vec.Vec.deref rows).val = rows.val := open_deref_val rows
    have hfit' := open_fitted_spec OpI I L (fun q => Rel q σ' ∧ line q = line L') (hO.mono fun q hq => ⟨σ', hq.1⟩)
      (fun q rows first hq' => spec_mono (hmis q rows first σ' hq'.1) fun q' hq'' => ⟨hq''.1, hq''.2.trans hq'.2⟩)
      L' ⟨hR', rfl⟩ (alloc.vec.Vec.deref rows) (by rw [hdv]; exact hgr)
      (by rw [hdv, hrl, Nat.mul_div_cancel _ hpos]) (by rw [hdv, hrl]; exact hc) (by rw [hdv, hrl]; exact hm)
    rw [hdv, hrm] at hfit'
    obtain ⟨⟨res, L''⟩, heq, hpost, hinv⟩ := spec_imp_exists hfit'
    rw [heq, bind_tc_ok]
    have hnone := land_none (count := groupsN count.val t.f) h hO.ok hO.task hz hcz
    cases hfit : fit G.point t.parties t.f y.lst with
    | none =>
      rw [show (lateP p keep serve (fitted t.parties t.f y.lst)).run σ' = (halt .fail : Prg _) by
        simp only [fitted, hfit, Option.elim]; rfl]
      cases res with
      | Ok v => exact absurd (hnone.1 hpost.1) (by simp [hfit])
      | Err e =>
        obtain ⟨-, rfl⟩ := hpost
        exact meets_halt (t := core.result.Result.Err (End.Failed Test.OpenedDegree)) (L' := L'')
          (by simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) hinv.2 (by simp [endKind])
    | some c =>
      rw [show (lateP p keep serve (fitted t.parties t.f y.lst)).run σ' = (pure (Last.done c, σ') : Prg _) by
        simp only [fitted, hfit, Option.elim]; rfl]
      cases res with
      | Ok v =>
        obtain ⟨-, hgv, hval⟩ := hpost
        exact meets_pure (t := core.result.Result.Ok ⟨v, count⟩) (L' := L'') (by simp) hinv.2 ⟨hinv.1, ⟨v, count⟩, c, rfl, rfl, rfl, hgv,
          by rw [hval, land_values h hO.ok hO.task hz hfit]⟩
      | Err e => exact absurd (hnone.2 (by simp [hfit])) hpost.1
  · intro e L'
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Refine.MoulinMajorityFull
