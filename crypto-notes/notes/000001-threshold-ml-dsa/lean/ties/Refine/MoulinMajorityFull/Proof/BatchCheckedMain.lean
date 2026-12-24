import Refine.MoulinMajorityFull.Proof.BatchChecked
import Refine.MoulinMajorityFull.Proof.BatchCheckedEarly
import Refine.MoulinMajorityFull.Proof.BatchCheckedOpen
import Refine.MoulinMajorityFull.Proof.CheckPads
open Common Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem checked_party {H : Here G} {L : link.Link} {task : moulin_majority_full.task.Task} {c : params.Params}
    {nonce : alloc.vec.Vec U8} {seeds : secret.Secret (alloc.vec.Vec U8)}
    (hL : LinkIs L H .early) (hn : H.l.n = 0) (hbare : H.bare = false)
    (hseeds : bytes seeds.val = H.seeds.flatten) (h64 : ∀ y ∈ H.seeds, y.length = 64) (hsl : H.seeds.length < 2 ^ 16)
    (hG : G.Ok) (htOk : H.l.task.Ok) (hnp : NewPoints H.l.task) {S : Finset (Party G)} {key : KeyInfo} {n : ℕ}
    (ht : H.l.task = .batch S key n) (hkind : task.kind = kindOf H.l.task) (htask : task.attempts.val = n) (hK : 384 * n ≤ Usize.max)
    (hfits : LinkFits H.l.task) (hkeys : ∀ j ∈ H.l.task.partners H.l.party, (H.keys j).length = 64)
    (htr : H.l.attempts = 0) (hstart : H.l.start = 0) (hsmall : Small H.l.task) (hn0 : n ≠ 0)
    (hnonce : bytes nonce.val = H.l.nonce) (hnl : nonce.val.length = 64)
    (hslen : H.l.party ∈ H.l.task.rounders → H.seeds.length = 2 * n)
    (hseats : 35 * (allParties H.l.task).length ≤ Usize.max) (htotal : 8 * (64 + 384 * n) ≤ Usize.max)
    (hshort : ShortLine L.line) (hat : H.l.runBelow.isLeft)
    (hrk : ∀ (p : ℕ) (j : Party G), partyOfPlace H.l.task p = some j → j ∈ H.l.task.partners H.l.party →
      blockAt 64 p (bytes L.run_keys.val) = H.runs j)
    (hsize : 8 * (64 * (H.l.task.partyList ++ H.l.task.receiverList).length) + 64 ≤ Usize.max)
    (hshows : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    (hpast0 : H.past = []) (hw : System.Platform.numBits = 64) (hc : ClassReads c (G.params H.l.task.committee)) (laws : ring.HeldLaws X) (hC : Check.Checks H.l.task 11) (hi : H.l.party ∈ H.l.task.parties)
    (hkeysOld : ∀ j ∈ H.l.task.partyList.erase H.l.party, (H.keys j).length = 64)
    (hK4 : n % 4 = 0 ∧ n ≤ 32) (hold1 : 1 ≤ H.l.task.partyList.length) (hbig : 192 * H.l.task.partyList.length ≤ Usize.max)
    (hshowLen : H.seeds.flatten.length + 64 * (H.l.task.partners H.l.party).length ≤ Usize.max)
    (hrid : ∀ (c : Slice U8) (ns : List Bytes), bytes c.val = ns.flatten → (∀ y ∈ ns, y.length = 64) →
      ns.length = (allParties H.l.task).length → task.rid c ⦃ r => bytes r.val = List.ofFn (X.hashOf "rid" (H.l.parts ++ ns)) ⦄) :
    Meets X.toTables (fun L : link.Link => (L.line : Line)) endKind (batch.checked L task c nonce seeds)
      ((early X.K (checkedPiece H.l.task H.l.party)).run H) L.line fun r x' v => Checked r x' v ∧ CheckedFrame H v.2 x' ∧
        match v.1 with
        | .done (out, r3) => ∃ outs dz, r = .Ok outs ∧ OutputsIs v.2.l.task v.2.l.party outs out r3 (v.2.reply 4).word dz (some v.2.own)
        | .last _ => True := by
  have hk0 : H.l.task.slots = 0 := k_two ht
  have htn : H.l.task.attempts = n := by rw [ht]; rfl
  have hc2 : H.l.task.candidates = 2 * n := by rw [cands_two hk0, htn]
  have htt : (UScalar.cast UScalarTy.Usize task.attempts).val = H.l.task.attempts := by rw [htn, ← htask]; scalar_tac
  rw [checked_eq]
  refine checkedPre_meets (f := batchShows H.l.task H.l.party >>= _) hL hn hbare hseeds h64 hsl hG htOk hnp ht hkind (htask.trans htn.symm)
    (htn ▸ hK4.2) hfits hkeys htr hstart hsmall (htn ▸ hn0) hnonce hnl (hc2 ▸ hslen) hseats (by rw [hc2]; omega) hshort hat hrk hsize
    hshows hpast0 hw hkeysOld hshowLen hrid fun x4 H1 hrel4 hO => ?_
  have eT := hO.t
  have eS := hO.party
  have ek : moulin_majority_full.task.Kind.Insts.CoreCmpPartialEqKind.eq task.kind .Packed = ok false := by
    rw [hkind, ht]; simp [moulin_majority_full.task.Kind.Insts.CoreCmpPartialEqKind.eq, Aeneas.Std.Discriminant.read_discriminant, moulin_majority_full.task.Kind.read_discriminant, kindOf]
  unfold checkedRest
  simp only [ek, bind_tc_ok, Bool.false_eq_true, if_false, Std.lift]
  have hem := early_party hG hrel4 hO.start
    (tries := UScalar.cast UScalarTy.Usize task.attempts) (by rw [htt, eT])
    (by rw [eT]; exact hc) (S₀ := S) (kr := key) (by rw [eT, ht]; rfl) (by rw [eT, ht]; exact ⟨hK4.1, Nat.pos_of_ne_zero hn0, hK4.2⟩)
    (by rw [eT]; exact hold1) (by rw [eT]; exact hbig)
  rw [eT, eS] at hem
  refine meets_of_eq (earlyP_bind (partyRole X.K) _ (batchShows H.l.task H.l.party) H1).symm ?_
  refine meets_st_bind_fun hem ?_ ?_
  · rintro r x5 a H5 ⟨hrel5, hfr5, hpl5, ha⟩
    rcases a with ⟨out, seen, nn, r3⟩ | m
    · obtain ⟨e11, hcnt, prog, pts, outs, rfl, hleft, hready, dz, houts⟩ := ha
      simp only at hrel5 hfr5 hcnt hleft hready houts
      change Meets _ _ _ (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (prog, pts, outs)) >>= _) _ _ _
      refine Check.meets_step (m := core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (prog, pts, outs)))
        (Q := fun v => v = .Continue (prog, pts, outs)) (by simp) fun cf hcf => ?_
      subst hcf
      change Meets _ _ _ (engine.check.run x5 prog pts >>= _) _ _ _
      let J : Here G → Prop := fun K => K.bare = false ∧ K.keys = H.keys ∧ K.seeds = H.seeds ∧
        K.reply 4 = H5.reply 4 ∧ 4 ≤ K.past.length
      have hJ : Check.Lasts J := fun K K' y hK hf => ⟨by simp [lateMid, hf.bare, hK.1], by simp [lateMid, hf.keys, hK.2.1],
        by simp [lateMid, hf.seeds, hK.2.2.1],
        by rw [reply_lateMid _ _ (by norm_num) (by rw [hf.past]; exact hK.2.2.2.2)]
           unfold Here.reply; rw [hf.past]; exact hK.2.2.2.1,
        by simp only [lateMid, List.length_cons]; rw [hf.past]; omega⟩
      have hon : Check.OnLink H.l.task H.l.party 11 H5.own .shows J 0 x5 H5 := by
        have htailkeys : H1.keys = H.keys := hO.keys
        have hpart : H5.l.task.partners H5.l.party = H.l.task.partners H.l.party := by rw [hfr5.t, eT, hfr5.party, eS]
        have hr64 : ∀ j ∈ H.l.task.partners H.l.party, (H5.runs j).length = 64 := by
          intro j hj
          rw [hfr5.runs]; exact hO.start.runs j (by rw [eT, eS]; exact hj)
        have hlen5 : ((H.l.task.partners H.l.party).flatMap H5.runs).length = 64 * (H.l.task.partners H.l.party).length := by
          rw [List.length_flatMap, List.map_congr_left (g := fun _ => 64) (fun j hj => hr64 j hj)]
          simp [mul_comm]
        refine ⟨hrel5.1, hfr5.t.trans eT, hfr5.party.trans eS, by rw [hcnt, e11], ?_, rfl, ?_, fun _ _ => rfl, ?_,
          by decide, ?_, by decide, hrel5.2.2.2, ⟨?_, ?_, ?_, rfl, by simp only at hpl5 hcnt; omega⟩, ?_,
          fun _ j hj => by rw [hpart] at hj; exact hr64 j hj⟩
        · rw [hfr5.attempts, hO.start.attempts]
        · intro _ j hj; rw [hfr5.keys, htailkeys]; exact hkeysOld j hj
        · rw [hfr5.start, hO.start.start]
        · intro f hf
          have ht5 : H5.l.task = H.l.task := hfr5.t.trans eT
          have hs5 : H5.l.party = H.l.party := hfr5.party.trans eS
          have hrun5 : H5.runs = H1.runs := hfr5.runs
          refine Check.padReady_of (by rw [ht5]; exact htOk) (hO.start.arcs.keep hfr5.keys hrun5 hfr5.sid hfr5.t hfr5.party) hf ?_
            (by rw [hpart]; exact hr64)
          intro _
          refine showArcs_of_named hG H5 f hf fun j hj => ?_
          have hj' : j ∈ (H5.l.task.partyList ++ H5.l.task.receiverList).erase H5.l.party := by
            have hnd := dealers_nodup H5.l.task
            have hne : j ≠ H5.l.party := fun e => by subst e; exact (hnd.not_mem_erase) hj
            have hjd : j ∈ H5.l.task.dealers := List.mem_of_mem_erase hj
            refine (List.mem_erase_of_ne hne).2 (List.mem_append_left _ ?_)
            exact (Finset.mem_sort _).2 (dealers_subset H5.l.task (List.mem_toFinset.2 hjd))
          rw [hfr5.named, hO.named j (by rwa [hfr5.t, hfr5.party] at hj'), arcOf_congr hfr5.keys hrun5 hfr5.sid hfr5.t hfr5.party,
            hfr5.party]
        · rw [hfr5.bare, hO.bare]
        · rw [hfr5.keys, htailkeys]
        · rw [hfr5.seeds, hO.seeds]
        · rw [List.length_append, hpart, hlen5, hfr5.seeds, hO.seeds]; exact hshowLen
      refine meets_of_eq (earlyP_bind (partyRole X.K) (fun _ => pure (out, r3)) (Plan.check H.l.task H.l.task.plan H.l.party seen nn) H5).symm ?_
      rw [e11]
      refine meets_st_bind_fun (Check.run_spec (K := X.K) laws hC hJ hi hon hready hleft) ?_ ?_
      · rintro r6 x6 a6 H6 ⟨rfl, rfl, hon6⟩
        change Meets _ _ _ (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok ()) >>= _) _ _ _
        refine Check.meets_step (m := core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok ()))
          (Q := fun v => v = .Continue ()) (by simp) fun cf hcf => ?_
        subst hcf
        obtain ⟨hb6, hk6, hs6, hr6, hp6⟩ := hon6.rest
        refine meets_pure rfl rfl ⟨⟨outs, (H5.reply 4).word, dz, rfl, ?_, hon6.link⟩, ?_, outs, dz, rfl, ?_⟩
        · rw [hon6.task, hon6.party, hon6.own]
          exact houts
        · exact ⟨hon6.task, hon6.party, by have h6 := hon6.count; simp only at h6 ⊢; omega, hon6.attempts, hon6.start, hb6, hk6, hs6,
            hon6.runs64 rfl, hon6.showLen, hon6.short, hp6⟩
        · simp only
          rw [hon6.task, hon6.party, hon6.own, hr6]
          exact houts
      · intro t6 L6 h6 he6
        obtain ⟨e6, rfl⟩ := endKind_err he6
        refine ⟨.Err e6, by simp, ?_⟩
        cases e6 with
        | Failed x => cases x <;> exact he6
        | _ => exact he6
    · exact ha.elim
  · intro t L₁ h he
    obtain ⟨e, rfl⟩ := endKind_err he
    refine ⟨.Err e, by simp, ?_⟩
    cases e with
    | Failed x => cases x <;> exact he
    | _ => exact he
end Refine.MoulinMajorityFull.Batch
