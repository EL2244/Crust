import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateCargo
import Refine.MoulinMajorityFull.Proof.KeyOpenRunRounds
import Refine.MoulinMajorityFull.Proof.KeyOpenRunRowsGame
import Refine.MoulinMajorityFull.Proof.KeyOpenRunTrade
import Refine.MoulinMajorityFull.Proof.KeyRunMade
open Refine.MoulinMajorityFull.Coordinator MoulinMajority
open moulin_majority_full.field.Fp.Insts moulin_majority_full.link.Link.Insts
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem own_row {t : MoulinMajority.Task G} {j : Party G} (hj : j ∈ t.parties) {xv : OutputShares → Vals} {keep : OutputShares} (vs : List Moulin.Fp)
    (hvs : vs = (List.range 1536).map fun i => (xv keep i).1) :
    symbolsL vs (numL [G.point j]) t.f = halfRow halfP ((spreadBody t (1536, 0) xv keep).entry j) (t.groups 1536) := by
  have hg : t.groups 1536 = groupsN 1536 t.f := by rw [groupsN_eq_per]; rfl
  have hvl : vs.length = 1536 := by rw [hvs]; simp
  apply List.ext_getElem
  · rw [symbolsL_length, halfRow_length, hvl, hg]; simp [numL]
  · intro g h1 h2
    have hg' : g < groupsN 1536 t.f := by rw [halfRow_length, hg] at h2; exact h2
    have e := symbolsL_fst (xv keep) (1536, 0) t.f [G.point j] (j := 0) (g := g) (by simp) hg'
    simp only [zero_mul, zero_add] at e
    rw [← List.getD_eq_getElem _ 0, hvs]
    simp only [numL, List.map_cons, List.map_nil] at e ⊢
    rw [e]
    simp [halfRow, halfP, spreadBody, hj]

theorem spread_party (hok : G.Ok) (hw : System.Platform.numBits = 64) {ρ : ℕ} (d : Duty G) (keep : OutputShares)
    {x : link.Link} {H0 H : Here G} (hx : LinkRel .committed x H) (hK : KeygenAt H ρ 25) (hse : H.l.party = H0.l.party)
    (hte : H.l.task = H0.l.task) (hri : H.l.sid = H0.l.sid) {xv : OutputShares → Vals} (tzp : secret.Secret (alloc.vec.Vec field.Fp))
    (hp : Fps tzp.val 1536 fun c => (xv keep c).1) :
    Meets X.toTables (·.line) endKind
      («open».spread Moulin_majority_fullOpenOpens Moulin_majority_fullOpenOpener x wire.Name.Tz tzp 1536#usize)
      ((lateP (partyRole X.K) keep (serve d keep) (spreadHead H0.l.task (1536, 0) xv .other)).run H) x.line
      (fun r x' v => LinkRel .committed x' v.2 ∧ KeygenAt v.2 ρ 26 ∧ v.2.l.party = H0.l.party ∧ v.2.l.task = H0.l.task ∧
        v.2.l.sid = H0.l.sid ∧ x'.passed = x.passed ∧ x'.keys = x.keys ∧ match v.1 with
        | .done own => ∃ sy, r = .Ok sy ∧ sy.count = 1536#usize ∧ Goods fpLaws sy.values.val ∧
            sy.values.val.map fpLaws.val = halfRow halfP (own 0) (groupsN 1536 H0.l.task.f)
        | .last _ => False) := by
  have hfp : ∀ a ∈ tzp.val, FpOk a := fps_ok hp
  have hgp : Goods fpLaws tzp.val := fun a ha => hfp a ha
  obtain ⟨e, he, -⟩ := spec_imp_exists (Bits.write_values_spec fpLaws fp_bits (by decide) (alloc.vec.Vec.deref tzp)
    (by simpa [open_deref_val, Goods] using hgp) (by simp [hp.1]; scalar_tac))
  obtain ⟨v, hv0⟩ : ∃ v, wire.Vector.of Moulin_majority_fullFieldScalar 1536#usize = ok v := by
    unfold wire.Vector.of; rw [fp_bits, bind_tc_ok]
    obtain ⟨mm, hmm, -⟩ := spec_imp_exists fpLaws.modulus; rw [hmm, bind_tc_ok]; exact ⟨_, rfl⟩
  unfold «open».spread
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, he, hv0, Std.lift]
  obtain ⟨f, hf0, -⟩ := spec_imp_exists (field_of_spec (wire.Route.Spread .Tz)
    (alloc.slice.Slice.into_vec (Array.make 1#usize [v] (by simp)).to_slice))
  rw [hf0, bind_tc_ok]
  have hformed : Formed Moulin_majority_fullOpenOpens (.Spread .Tz) 1536#usize tzp
      (alloc.slice.Slice.into_vec (Array.make 1#usize [f] (by simp)).to_slice)
      (alloc.slice.Slice.into_vec (Array.make 1#usize [e] (by simp)).to_slice) := by
    refine ⟨v, f, e, hv0, ?_, he, rfl, rfl⟩
    rw [← hf0]; congr 1
  have hF26 : LinkRoundK .committed (alloc.slice.Slice.into_vec (Array.make 1#usize [f] (by simp)).to_slice)
      (alloc.slice.Slice.into_vec (Array.make 1#usize [e] (by simp)).to_slice) H (spreadBody H0.l.task (1536, 0) xv keep)
      H0.l.task.parties true true .other := by
    refine ⟨?_, trade_tz hok hK hformed⟩
    have := round26_ok hok hw hK tzp hp _ _ hformed
    rw [hte] at this
    exact this
  have hland := landsLate_party hok hx hK (by norm_num) (by norm_num)
    (Outgoing.mk (spreadBody H0.l.task (1536, 0) xv) H0.l.task.parties true true .other) hF26
  refine meets_round_late hland ?_ ?_
  · rintro ld L' r l σ' ⟨hR', hK', hse', hte', hri', hpa', hps, hke, -, y, s'', hOut, hfr, hlast, rfl, rfl⟩
    have hS := sided_p
    have ht'' : s''.l.task = H0.l.task := hfr.t.trans hte
    have hs'' : s''.l.party = H0.l.party := hfr.party.trans hse
    have hb'' : s''.bare = false := hfr.bare.trans hK.bare
    have hseat : H0.l.party ∈ H0.l.task.parties := by rw [← hse, ← hte]; exact hK.party
    have hflds : ({ s''.l with n := y.n } : Link G).fields = [.batched "Tz" (false, 1536)] := by
      rw [Again.fields_of (by simp only; rw [hfr.attempts]; exact hK.attempts)]
      simp only
      rw [hfr.t, hfr.n, hK.count, hK.task]
      simp [Task.rounds, checkRounds]
    have hcr : QuorumIs L'.quorum.val s''.l.task := by
      have h1 := hR'.1.group; rw [hte', hte] at h1; rw [ht'']; exact h1
    have hpl : partyOfPlace s''.l.task L'.place.val = some s''.l.party := by
      have h1 := hR'.1.place; rw [hte', hte, hse', hse] at h1; rw [ht'', hs'']; exact h1
    have hent : s''.l.last.entry s''.l.party = codeword H0.l.task.f (cut (1536, 0) (xv keep)) (G.point H0.l.party) := by
      rw [hlast, hs'']; simp [spreadBody, hseat]
    have hoth : ∀ n, halfP.other (cut (1536, 0) (xv keep) n) := fun n => (hS.half _).2 (by simp [cut])
    have hzero : ∀ n, 1536 ≤ n → cut (1536, 0) (xv keep) n = 0 := fun n hn => by
      simp [cut, show ¬ n < 1536 from by omega]
    have hoo : ∀ k, halfP.other (s''.l.last.entry s''.l.party k) := fun k => by
      rw [hent]; exact (hS.sym _ _ _ _ hoth).1
    have hgrp : s''.l.task.groups 1536 = groupsN 1536 H0.l.task.f := by rw [ht'', groupsN_eq_per]; rfl
    have hoz : ∀ k, s''.l.task.groups 1536 ≤ k → s''.l.last.entry s''.l.party k = 0 := fun k hk => by
      rw [hent]; exact AtRunState'.symbols_zero hS hoth hzero _ k (by rw [← hgrp]; exact hk)
    obtain ⟨hz, hcz⟩ := party_spread_lst hS hOut hfr hb'' hflds rfl hoo hoz
    have htk : H0.l.task = Task.keygen ρ := by rw [← hte]; exact hK.task
    have hsz : H0.l.task.partyList.length ≤ 128 := by
      have := olds_le hok (t := H0.l.task) (by rw [← hte]; exact hK.ok)
      simpa [Task.partyList, Finset.length_sort] using this
    have hf1' := f_lt_olds (t := H0.l.task) (by rw [← hte]; exact hK.ok)
    have hgr' : H0.l.task.groups 1536 ≤ 1536 := by unfold Task.groups Check.ceilDiv; exact Nat.div_le_of_le_mul (by omega)
    have hvs : (alloc.vec.Vec.deref tzp).val.map fpLaws.val = (List.range 1536).map fun i => (xv keep i).1 := by
      rw [open_deref_val]
      apply List.ext_getElem
      · simp [hp.1]
      · intro i h1 h2
        have hi : i < 1536 := by simpa [hp.1] using h1
        have hi' : i < tzp.val.length := by rw [hp.1]; exact hi
        have e2 := (hp.2 i hi).2
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some] at e2
        simp only [List.getElem_map, List.getElem_range]
        exact e2
    have hrows := party_spread_rows hS hw hok hOut hfr hb'' hflds rfl hcr hpl (by rw [ht'', ← hte]; exact hK.np)
      (by rw [ht'', htk]; simp [Task.receiverList, show (Task.keygen ρ : MoulinMajority.Task G).receivers = ∅ from rfl]) (by rw [ht'']; exact hsz)
      (by rw [ht'']; omega) (by rw [ht'']; exact lt_of_le_of_lt hgr' (by norm_num))
      (alloc.vec.Vec.deref tzp) (by rw [open_deref_val]; exact hgp) (by rw [open_deref_val, hp.1]; norm_num)
      (by rw [hvs, hlast, hs'', ht'']; exact own_row hseat _ rfl)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, PartySteps.bind]
    obtain ⟨rows, hrw, hgr, hrm⟩ := spec_imp_exists hrows
    rw [hrw, bind_tc_ok]
    have hgrp2 : s''.l.task.groups (false, 1536).2 = groupsN 1536 H0.l.task.f := hgrp
    rw [hgrp2, ht'', range_flatMap_rowAt] at hrm
    have hrl : rows.val.length = groupsN 1536 H0.l.task.f * H0.l.task.partyList.length := by
      rw [← List.length_map fpLaws.val, hrm, rowsOf_length]
    have hpos : 0 < H0.l.task.partyList.length := by omega
    have hgN : groupsN 1536 H0.l.task.f ≤ 1536 := by rw [groupsN_eq_per]; exact hgr'
    have hdv : (alloc.vec.Vec.deref rows).val = rows.val := open_deref_val rows
    have hcr0 : QuorumIs L'.quorum.val H0.l.task := by have h1 := hR'.1.group; rw [hte', hte] at h1; exact h1
    have hPI : PartyIs Moulin_majority_fullOpenOpener L'.quorum.val H0.l.task
        (fun q => LinkRel .committed q σ' ∧ q.line = L'.line ∧ q.passed = L'.passed ∧ q.keys = L'.keys) :=
      { group := fun p hp => (spec_ok _).2 (by have h1 := hp.1.1.group; rw [hte', hte] at h1; exact h1)
        link := fun p => (spec_ok _).2 trivial
        is := hcr0, ok := hok, points := by rw [← hte]; exact hK.np, small := by rw [← hte]; exact hK.small
        task := by rw [← hte]; exact hK.ok }
    have hfit' := open_fitted_spec Moulin_majority_fullOpenOpens Moulin_majority_fullOpenOpener fpLaws
      (fun q => LinkRel .committed q σ' ∧ q.line = L'.line ∧ q.passed = L'.passed ∧ q.keys = L'.keys) hPI (fun q rows first hq => (spec_ok _).2 hq)
      L' ⟨hR', rfl, rfl, rfl⟩ (alloc.vec.Vec.deref rows) (by rw [hdv]; exact hgr)
      (by rw [hdv, hrl, Nat.mul_div_cancel _ hpos]) (by rw [hdv, hrl]; nlinarith)
      (by rw [hdv, hrl]; have := Nat.mul_le_mul (Nat.mul_le_mul hgN hsz) hsz; scalar_tac)
    rw [hdv, hrm] at hfit'
    obtain ⟨⟨res, L''⟩, heq, hpost, hinv⟩ := spec_imp_exists hfit'
    rw [heq, bind_tc_ok]
    have hz' : ∀ j k, halfP.other (y.lst j k) := hz
    have hcz' : ∀ j k, groupsN 1536 H0.l.task.f ≤ k → y.lst j k = 0 := fun j k hk => hcz j k (by rw [hgrp]; exact hk)
    have htok : H0.l.task.Ok := by rw [← hte]; exact hK.ok
    have hnone := land_none (count := groupsN 1536 H0.l.task.f) halfP hok htok hz' hcz'
    show Meets _ _ _ _ ((lateP (partyRole X.K) keep (serve d keep) (fitted H0.l.task.parties H0.l.task.f y.lst)).run σ') _ _
    cases hfit : fit G.point H0.l.task.parties H0.l.task.f y.lst with
    | none =>
      rw [show (lateP (partyRole X.K) keep (serve d keep) (fitted H0.l.task.parties H0.l.task.f y.lst)).run σ' = (halt .fail : Prg _) by
        simp only [fitted, hfit, Option.elim]; rfl]
      cases res with
      | Ok v => exact absurd (hnone.1 hpost.1) (by simp [hfit])
      | Err e =>
        obtain ⟨-, rfl⟩ := hpost
        exact meets_halt (t := core.result.Result.Err (End.Failed Test.OpenedDegree)) (L' := L'')
          (by simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) hinv.2.1 (by simp [endKind])
    | some c =>
      rw [show (lateP (partyRole X.K) keep (serve d keep) (fitted H0.l.task.parties H0.l.task.f y.lst)).run σ' =
          (pure (Last.done c, σ') : Prg _) by simp only [fitted, hfit, Option.elim]; rfl]
      cases res with
      | Ok v =>
        obtain ⟨-, hgv, hval⟩ := hpost
        refine meets_pure (t := core.result.Result.Ok ⟨v, 1536#usize⟩) (L' := L'') (by simp) hinv.2.1
          ⟨hinv.1, hK', hse'.trans hse, hte'.trans hte, hri'.trans hri, hinv.2.2.1.trans hps, hinv.2.2.2.trans hke, ⟨v, 1536#usize⟩, rfl, rfl, hgv, ?_⟩
        rw [hval, land_values halfP hok htok hz' hfit]
      | Err e => exact absurd (hnone.2 (by simp [hfit])) hpost.1
  · intro e L'
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Refine.MoulinMajorityFull
