import Refine.MoulinMajorityFull.Proof.KeyRunOnRoundsGen
import Refine.MoulinMajorityFull.Proof.ReshareDealPartyRun
import Refine.MoulinMajorityFull.Proof.ReshareFacts
import Refine.MoulinMajorityFull.Proof.ReshareFactsJoin
import Refine.MoulinMajorityFull.Proof.ReshareFactsK1
import Refine.MoulinMajorityFull.Proof.ReshareJoinKeyShare
import Refine.MoulinMajorityFull.Proof.ReshareJoinLemmas
import Refine.MoulinMajorityFull.Proof.ReshareJoinLine
import Refine.MoulinMajorityFull.Proof.ReshareJoinSaved
import Refine.MoulinMajorityFull.Proof.ReshareK1
import Refine.MoulinMajorityFull.Proof.ReshareRowsParty
import Refine.MoulinMajorityFull.Proof.ReshareSeam
import Refine.MoulinMajorityFull.Proof.ReshareStored
open Common _root_.Rust MoulinMajority
open moulin_majority_full.resharing
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup} [X : MoulinMajority.Rust.Ext]

theorem join_on_try (ok : G.Ok) (h64 : System.Platform.numBits = 64) {x : link.Link} {H : Here G} {task1 : task.Task}
    {joining : approval.Joining} {d : Duty G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}
    (home : Bytes → Option ℕ) (hx : LinkIs x H .early) (hn : H.l.n = 0) (ht : AskedIs X.toTables home (asked task1) H.l.task)
    (hk : H.l.task = .reshare S key ρ) (hj : H.l.party ∉ S) (hd : JoinDuty H task1 joining d) (hnew : H.l.task.receivers ≠ ∅)
    (hb : H.bare = false) (htr : H.l.attempts = 0) (htok : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task)
    (hf : LinkFits H.l.task) (hkem : ∀ y, X.valid y = decide (X.K.key y)) (hct : ∀ y : Bytes, y.length = 1568 → X.K.ct y)
    (hout : x.line.out = none) (hhostl : x.line.host.isSome) (hshort : ShortLine x.line)
    (hled : x.passed.bv = 0) (henc : ∀ key c, (X.K.enc key c).1.length = 1568)
    (hbig : 1568 * (allParties H.l.task).length ≤ 2 ^ 25)
    (hshow : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    (hparts : H.l.parts = (asked task1).parts) (hseats : task1.parties.val.length < 2 ^ 20)
    (hro : ∀ j ∈ H.l.task.parties, G.point j ≤ committeeSize (bytes joining.old.val))
    (hrn : ∀ j ∈ H.l.task.receivers, G.point j ≤ committeeSize (bytes joining.new.val))
    (hrk : x.run_keys.val = []) (hr0 : ∀ j, H.runs j = []) (hst : H.l.start = 0)
    (hkey : KeyIs X.toTables joining.key.val key.rho key.t) (hgap : Gapless G)
    (hNn : committeeSize (bytes joining.new.val) = H.l.task.receiverList.length) (hon : ∀ j ∈ G.members (G.committee H.l.party), j ∈ H.l.task.receiverList)
    (hcount : #(G.members (G.committee H.l.party)) = H.l.task.receiverList.length) :
    Meets X.toTables (fun y : link.Link => y.line) endKind (join_on x task1 joining)
      ((reshareRun X.K d key ρ).run H) x.line
      (fun t y v => ∃ b, t = .Ok b ∧ v.1 = .done (bytes b.val) ∧ LinkIs y v.2 .committed) := by
  rw [reshareRun_open X.K d key ρ H hnew]
  unfold join_on
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have hbig0 := Code.usize_big
  have hall := allParties_length_le ok htok
  have hallm : H.l.party ∈ H.l.task.partyList ++ H.l.task.receiverList := by
    have := hx.place; simp only [partyOfPlace] at this; exact List.mem_of_getElem? this
  have hjn : H.l.party ∈ H.l.task.receivers := by
    rcases List.mem_append.1 hallm with h | h
    · rw [hk] at h; exact absurd ((Finset.mem_sort _).1 h) hj
    · exact (Finset.mem_sort _).1 h
  refine Check.meets_step (quorum_len_spec hx.group hs) fun i hi => ?_
  refine Check.meets_step (pair_key_mul i _ (by rw [hi]; simp [allParties]) hall) fun i1 hi1 => ?_
  refine Check.meets_step (Q := fun v => v.val.length = i1.val) (by step*) fun v hv => ?_
  simp only [secret.Secret.new, bind_tc_ok]
  refine Check.meets_step (task_hash_spec task1 hseats) fun a2 ha2 => ?_
  refine Check.meets_step (reshare_first_both (G := G)) fun v1 ⟨hv1, hvf⟩ => ?_
  have hfl : H.l.task.rounds.getD 0 [] = .nonces :: [.ciphertexts H.l.task.partyList H.l.task.receiverList, .ciphertexts H.l.task.receiverList (H.l.task.partyList ++ H.l.task.receiverList)] := by
    rw [hk]; simp [Task.rounds]
  have hk1 := k1_start ok hx hn hb (.inr ⟨S, key, ρ, hk⟩) htr (by rw [hk]; rfl) htok hnp hs hkem hct henc hbig hout hhostl
    task1 (Array.make 2#usize [joining.old, joining.new] (by simp)) a2 v1 v d
    (join_hosts ok hd hro hrn x.place.val (by simp)) (join_keys hd (by simp [bytes, hv, hi1]))
    (join_k64 hk htok htr hn hjn) (reshare_ctx hnew hparts ha2) (reshare_sid hparts hseats)
    (cs := [.ciphertexts H.l.task.partyList H.l.task.receiverList, .ciphertexts H.l.task.receiverList (H.l.task.partyList ++ H.l.task.receiverList)])
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact ⟨_, _, rfl, le_trans (by simp [allParties]) hall, le_trans (by simp [allParties]) hall⟩
      · exact ⟨_, _, rfl, le_trans (by simp [allParties]) hall, hall⟩)
    (by simp) hfl ⟨false, hv1 H.l.task 0 false hnew⟩ hvf hshow hshort (start_runs hrk hr0) hst
  have hk1' := meets_learns hk1 (learns_first X.K d hn ({} : Message G) ∅ false false .other x.line)
  have hb0 : link.line.Line.bare x.line = false := by
    unfold link.line.Line.bare; cases hh : x.line.host <;> simp_all
  refine meets_bind_pair (meets_not_bare hk1' hb0) ?_ ?_
  · rintro t1 x1 ⟨v1', H1⟩ ⟨⟨⟨rfl, hx1, hsh1, hpass1, hkl1, hK1, y1, rfl⟩, hAG⟩, hb1⟩
    have hAG1 : ArcsGood H1 := hAG y1 rfl
    simp only [Check.branch_ok, bind_tc_ok]
    have e1 : H1.l.task = H.l.task := hK1.t
    have e2 : H1.l.party = H.l.party := hK1.party
    have hk1t : H1.l.task = .reshare S key ρ := e1.trans hk
    have htok1 : H1.l.task.Ok := e1 ▸ htok
    have hseat1 : H1.l.party ∈ H1.l.task.partyList ++ H1.l.task.receiverList := by rw [e1, e2]; exact hallm
    obtain ⟨⟨s5, s6⟩, hD, hDP⟩ := reshare_deal_party ok (x0 := x1) (H0 := H1) hk1t (by rw [e1]; exact hnew) hx1
      hK1.n hsh1 htok1 (by rw [e1]; exact hs) (by rw [e1]; exact hnp) (by rw [e1]; exact hf)
      (by rw [hK1.bare]; exact hb) (by rw [hK1.attempts]; exact htr) hK1.seeds (fun b => dealKeys_k1 htok hK1 b)
      (fun b => hAG1.deal htok1 b (join_per_lt ok htok1 hk1t b)) hseat1
      (fun _ j hj' => by
        have hnd : (H1.l.task.partyList ++ H1.l.task.receiverList).Nodup := allParties_nodup htok1
        obtain ⟨hne, hj''⟩ := hnd.mem_erase_iff.1 hj'
        rw [e2] at hne
        rw [e1] at hj''
        exact hK1.keys j hj'' hne)
      (by rw [e1, e2]; exact hK1.runs) h64
    rw [← e1, ← e2]
    have eg : (earlyP (partyRole X.K) (reshareDealFlow H1.l.task H1.l.party) >>= reshareRest X.K d key ρ) H1 =
        ((earlyP (partyRole X.K) (reshareDealFlow H1.l.task H1.l.party)).run H1 >>= fun p => (reshareRest X.K d key ρ p.1).run p.2) := rfl
    rw [eg]
    refine meets_bind_pair (meets_not_bare (resharing_deal_meets H1.l.task H1.l.party hD (x := x1) (H := H1) ⟨rfl, rfl⟩) hb1)
      ?_ ?_
    · rintro t2 x3 ⟨v2, H3⟩ ⟨⟨pts, rfl, rfl, h3, hpts⟩, hb3⟩
      simp only [Check.branch_ok, bind_tc_ok]
      have hk03 : H3.l.task.slots = 0 := by rw [h3.2.2.1.t, hk1t]; rfl
      simp only [reshareRest, StateT.run_bind, pass_run, Here.passed_of hk03, pure_bind, StateT.run_get, late, resharing_split, lateP_bind]
      simp only [Std.uncurry_apply_pair, secret.Secret.Insts.CoreDefaultDefault.default,
        alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
      obtain ⟨hx3, hsh3, hF3, hp3, hk3⟩ := h3
      have ek3 : H3.l.task = .reshare S key ρ := hF3.t.trans hk1t
      have ei3 : H3.l.party = H.l.party := hF3.party.trans e2
      have hseatOU : H.l.party ∈ H.l.task.parties ∪ H.l.task.receivers := Finset.mem_union_right _ hjn
      have h0 := open_start ok hk rfl hseatOU htr hb htok hnp hs hK1 (⟨hx3, hsh3, hF3, hp3, hk3⟩ : dealAt x1 H1 3 x3 H3)
        (by rw [hpass1]; exact hled)
      have hnold : H.l.party ∉ (Task.reshare S key ρ : MoulinMajority.Task G).partyList := fun h => hj ((Finset.mem_sort _).1 h)
      have O := reshare_opens_party ok (S := S) (key := key) (ρ := ρ) H.l.party x1.keys
        (reshareKeep (.reshare S key ρ) H.l.party H3.own H3.wide d.share) (alloc.vec.Vec.new U8) (alloc.vec.Vec.new U8)
        (fun h => absurd h hnold) (fun h => absurd h hnold) (fun h => absurd h hnold)
      have ekeep : enterKeep H3.l.task H3.l.party (passOut (reshareKept H1.l.task) H3.l.party H3.l.task H3.own) H3.wide d.share =
          reshareKeep (.reshare S key ρ) H.l.party H3.own H3.wide d.share := by rw [ek3, ei3, hk1t]; rfl
      have eearly : reshareEarly H3.l.task H3.l.party = reshareEarly (.reshare S key ρ) H.l.party := by rw [ek3, ei3]
      rw [ekeep, eearly]
      simp only [LawfulMonad.bind_assoc]
      refine meets_bind_pair (meets_not_bare (resharing_open_meets (.reshare S key ρ) H.l.party O h0) hb3) ?_ ?_
      · rintro t4 x4 ⟨v4, H5⟩ ⟨⟨⟨hR5, hA5, hp5, hkr5⟩, ⟨⟨od1, od2⟩, orr⟩, dd, rr, rfl, rfl, tp, tq, t4', t8'⟩, hb5⟩
        set o : Opened := ⟨(od1, od2), orr⟩ with ho
        simp only [Check.branch_ok, bind_tc_ok]
        set keep := reshareKeep (.reshare S key ρ) H.l.party H3.own H3.wide d.share with hkeep
        have hkt := kept_tabs ek3 (by rw [ek3, ei3, ← hk]; exact hjn) hpts
        rw [ek3, ei3] at hkt
        have hhn := (reshareHeld_new (t := .reshare S key ρ) (i := H.l.party) rfl (fun h => hj h) H3.own H3.wide d.share).2
        have hpk : Check.Tab Check.IsP pts.kept.val (2944 + 16)
            fun k => (reshareHeld (.reshare S key ρ) H.l.party keep k).1 := by rw [hkeep, hhn]; exact hkt.1
        have hqk : Check.Tab Check.IsQ pts.kept_q.val (1280 + 32)
            fun k => (reshareHeld (.reshare S key ρ) H.l.party keep k).2 := by rw [hkeep, hhn]; exact hkt.2
        obtain ⟨v16, e16, hv16⟩ := spec_imp_exists (opened_entry_spec o t4' t8' (pts.kept, pts.kept_q) hpk hqk)
        rw [e16, bind_tc_ok]
        have hjn' : H.l.party ∈ (Task.reshare S key ρ : MoulinMajority.Task G).receivers := by rw [← hk]; exact hjn
        have O' := reshare_rows_party ok H.l.party x1.keys hjn' keep rr v16
          (by simp [rowsSent, Finset.mem_union, hjn', ResharingField.cut_fitSum (m := (16, 32)) (by norm_num) (by norm_num)]) (by
          rw [hv16]; simp [rowsSent, Finset.mem_union, hjn'])
        have eLate : reshareLate H3.l.task H3.l.party key ρ 0 dd rr = reshareLate (.reshare S key ρ) H.l.party key ρ 0 dd rr := by
          rw [ek3, ei3]
        rw [eLate, reshareLate_split, lateP_bind, StateT.run_bind, LawfulMonad.bind_assoc]
        refine meets_bind_pair (meets_not_bare (opened_test_meets (.reshare S key ρ) H.l.party O' t4' t8' tp tq hjn'
          (⟨hR5, hA5, hp5, hkr5⟩ : ReshareRowsAt S key ρ H.l.party x1.keys 3 x4 H5)) hb5) ?_ ?_
        · rintro t6 x6 ⟨v6, H7⟩ ⟨⟨⟨hR7, hA7, hp7, hkr7⟩, rfl, rfl⟩, hb7⟩
          simp only [Check.branch_ok, bind_tc_ok]
          refine Check.meets_step (link_party_spec ok hR7.1 hA7.np) fun i2 hi2 => ?_
          rw [Fips.key_clone, bind_tc_ok]
          refine Check.meets_step (join_origin_spec task1) fun v2 hv2 => ?_
          simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, ho, Std.uncurry_apply_pair, Check.degree_eq]
          refine Check.meets_step (reshare_shifted_spec fpLaws 16#usize (alloc.vec.Vec.deref pts.kept) (alloc.vec.Vec.deref od1)
            (by simp [alloc.vec.Vec.deref, hpk.1])
            (by simpa [alloc.vec.Vec.deref] using tab_goods_p hpk) (by simpa [alloc.vec.Vec.deref] using tab_goods_p tp)) fun s3 hs3 => ?_
          refine Check.meets_step (reshare_shifted_spec fqLaws 32#usize (alloc.vec.Vec.deref pts.kept_q) (alloc.vec.Vec.deref od2)
            (by simp [alloc.vec.Vec.deref, hqk.1])
            (by simpa [alloc.vec.Vec.deref] using tab_goods_q hqk) (by simpa [alloc.vec.Vec.deref] using tab_goods_q tq)) fun s6 hs6 => ?_
          refine Check.meets_step (pair_key_mul _ H.l.task.partyList.length (by simp [alloc.vec.Vec.len, old_length hx.group])
            (le_trans (by simp [allParties]) hall)) fun i3 hi3 => ?_
          have hklen : i3.val ≤ x6.keys.val.val.length := by
            rw [hi3, ← (show H7.l.task.partyList.length = H.l.task.partyList.length by rw [hA7.task, hk])]
            exact keys_len_old hR7 hA7 hj
          refine Check.meets_step (vec_index_from_spec _ _ hklen) fun s8 hs8 => ?_
          refine Check.meets_step (Code.to_vec_spec s8) fun v8 hv8 => ?_
          refine Check.meets_step (secret_into_spec v8) fun s9 hs9 => ?_
          refine Check.meets_step (Q := fun a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec U8)) => a1.val = s9)
            (by simp [alloc.sync.Arc.new]) fun a1 ha1 => ?_
          simp only [core.mem.drop, bind_tc_ok, Std.lift]
          have hown : x6.owes (Array.make 3#usize [moulin_majority_full.key.COINS, moulin_majority_full.key.LISTS, moulin_majority_full.key.TIES]
              ).to_slice = Result.ok (.Ok ()) := by
            have h := link.Link.owes_spec x6 (Array.make 3#usize [moulin_majority_full.key.COINS, moulin_majority_full.key.LISTS, moulin_majority_full.key.TIES]
              ).to_slice
              (by intro c hc; simp at hc; rcases hc with rfl | rfl | rfl <;>
                first | (unfold moulin_majority_full.key.COINS; decide) | (unfold moulin_majority_full.key.LISTS; decide) | (unfold moulin_majority_full.key.TIES; decide))
            obtain ⟨r4, e4, h4⟩ := spec_imp_exists h
            rw [e4, h4, if_pos]
            rw [hp7]
            rfl
          simp only [hown, bind_tc_ok, Check.branch_ok]
          simp only [storing, lateP_bind, StateT.run_bind, LawfulMonad.bind_assoc, ask, lateP, serve]
          set key' : KeyInfo := { runNo := 0, keyNo := key.keyNo, committee := ρ, rho := key.rho, t := key.t } with hkey'
          set sv : Saved := ⟨H7.l.digest, d.committee, d.point, key.rho, key.t, d.origin,
            MoulinMajority.cut (2944, 1280) (keep Output.keyMask + dd.sum), bytes a1.val.val⟩ with hsv
          have hm_eq : reshareHeld (.reshare S key ρ) H.l.party keep = keep Output.keyMask := by
            rw [hkeep, hhn, (reshareHeld_new (t := .reshare S key ρ) (i := H.l.party) rfl (fun h => hj h) H3.own H3.wide
              d.share).1]
          have hpk' : Check.Tab Check.IsP (alloc.vec.Vec.deref pts.kept).val 2960 fun k => (keep Output.keyMask k).1 := by
            rw [← hm_eq]; exact hpk.deref
          have hqk' : Check.Tab Check.IsQ (alloc.vec.Vec.deref pts.kept_q).val 1312 fun k => (keep Output.keyMask k).2 := by
            rw [← hm_eq]; exact hqk.deref
          rw [degrees.1] at hs3
          rw [degrees.2] at hs6
          have hrecIs : KeyShareIs X.toTables
              { «name» := x6.digest, committee := joining.new, party := i2, key := joining.key.val, origin := v2,
                share := s3, share_q := s6, keys := a1 } sv :=
            ⟨hR7.1.digest hR7.2.1, hd.committee.symm, by rw [hi2, hA7.me]; exact hd.point.symm, hkey,
              by rw [hv2]; exact hd.origin.symm,
              shifted_holdsP hs3 hpk' tp.deref, shifted_holdsQ hs6 hqk' tq.deref, rfl⟩
          have e7t : H7.l.task = H.l.task := hA7.task.trans hk.symm
          have e7s : H7.l.party = H.l.party := hA7.me
          have hrow : (bytes x6.keys.val.val).length = 64 * (allParties H7.l.task).length := by
            rw [hkr7, hkl1, e7t]
          have hsvFA : sv.Fits ∧ sv.At H7.l.party H7.keys := by
            refine saved_fits_at (t := H7.l.task) (row := bytes x6.keys.val.val) hA7.np (by rw [e7t, e7s]; exact (Finset.mem_sort _).2 hjn)
              (by show H7.l.digest.length = 64; rw [← hR7.1.digest hR7.2.1]; simp [bytes])
              (by show CommitteeFits d.committee; rw [hd.committee]; exact hd.newFits)
              (by show committeeSize d.committee = _; rw [hd.committee, hNn, e7t])
              (by show d.point = _; rw [hd.point, e7s])
              (by show d.origin = [] ∨ d.origin.length = 64
                  rw [hd.origin]; rcases hr : task1.key_share with _ | a <;> simp [asked, hr, bytes])
              (by show bytes a1.val.val = _; rw [ha1, hs9, hv8, hs8, hi3, bytes_drop, e7t]) hrow
              (fun p j hpj hne => hR7.1.keys (by rw [hA7.bare]; simp) p j hpj hne (by
                have hm : j ∈ allParties H7.l.task := by simp only [partyOfPlace] at hpj; exact List.mem_of_getElem? hpj
                have := hA7.keys j hm hne
                intro e; rw [e] at this; simp at this))
              (by rw [e7s, e7t]; exact hon) (by rw [e7s, e7t]; exact hcount)
          have hst := store_meets ok hgap (d := d) (key := key') (H := H7)
            (p := { «name» := x6.digest, committee := joining.new, party := i2, key := joining.key.val, origin := v2,
                    share := s3, share_q := s6, keys := a1 }) (r := sv) hrecIs hsvFA.1 hsvFA.2 rfl rfl rfl rfl rfl rfl
            x6.line hb7
          have hst' := meets_line (meets_learns hst (learns_store X.toTables d key' sv.share H7 x6.line))
            (store_short X.toTables d key' sv.share H7 hR7.2.2.2)
          refine meets_bind_gen hst' ?_ ?_
          · rintro t7 L7 ⟨u7, H8⟩ ⟨⟨rfl, hH8⟩, hsh8⟩
            simp only [Std.uncurry_apply_pair, Check.branch_ok, bind_tc_ok, StateT.run_pure, pure_bind]
            obtain ⟨v9, e9, -⟩ := spec_imp_exists (reshare_stored_spec (G := G))
            rw [e9, bind_tc_ok]
            simp only at hH8
            subst hH8
            have hR8 : LinkRel .committed { x6 with line := L7 } { H7 with report := (storedAt X.toTables d key' sv.share H7).report } :=
              ⟨⟨hR7.1.group, hR7.1.place, hR7.1.keys, hR7.1.sid, hR7.1.digest, hR7.1.round, hR7.1.runs, hR7.1.erased,
                hR7.1.early, hR7.1.seeds, hR7.1.mode, hR7.1.showing⟩, hR7.2.1, hR7.2.2.1, hsh8⟩
            have hA8 : ReshareAt { H7 with report := (storedAt X.toTables d key' sv.share H7).report } S key ρ H.l.party 6 :=
              ⟨hA7.task, hA7.count, hA7.attempts, hA7.bare, hA7.me, hA7.party, hA7.keys, hA7.ok, hA7.np, hA7.small, hA7.seeds,
                hA7.runs, hA7.part⟩
            have hLs := stored_reshare ok (keep := keep) hR8 hA8 hjn' e9
            have hfly : Meets X.toTables (fun y : link.Link => y.line) endKind
                ({ x6 with line := L7 }.exchange v9 (alloc.slice.Slice.into_vec
                  (Array.make 1#usize [alloc.vec.Vec.new U8] (by simp)).to_slice))
                ((lateP (partyRole X.K) keep (serve d keep)
                  (exchange ({ echo := (Task.reshare S key ρ).receivers } : Outgoing G OutputShares) >>= fun _ => PartySteps.done ())).run
                  { H7 with report := (storedAt X.toTables d key' sv.share H7).report }) L7
                fun t y w => ∃ dl, t = .Ok dl ∧ LinkRel .committed y w.2 ∧ ReshareAt w.2 S key ρ H.l.party 7 ∧
                  w.2.report = (storedAt X.toTables d key' sv.share H7).report ∧ w.1 = .done () := by
              have hm := meets_round_late_pair (k := fun _ _ => PartySteps.done ()) (serve := serve d keep) (R := fun t y w => ∃ dl, t = .Ok dl ∧
                  LinkRel .committed y w.2 ∧ ReshareAt w.2 S key ρ H.l.party 7 ∧
                  w.2.report = (storedAt X.toTables d key' sv.share H7).report ∧ w.1 = .done ()) hLs
                (K := fun r L => Result.ok (r, L))
                (fun dl L' r' l' σ' h => meets_pure rfl rfl ⟨dl, rfl, h.1, h.2.2.2.2.1, h.2.2.2.1, rfl⟩) (fun e L' => rfl)
              rw [bind_pair_ok] at hm
              exact hm
            rw [lateP_bind] at hfly
            simp only [lateP] at hfly
            refine meets_bind_pair hfly ?_ ?_
            · rintro t8 x8 ⟨w8, H9⟩ ⟨dl, rfl, hR9, hA9, hrep9, rfl⟩
              simp only [Check.branch_ok, bind_tc_ok]
              obtain ⟨v10, e10, hv10⟩ := spec_imp_exists (keyShare_reported_spec (X := X) (r := sv)
                (p := { «name» := x6.digest, committee := joining.new, party := i2, key := joining.key.val, origin := v2,
                        share := s3, share_q := s6, keys := a1 }) hrecIs hsvFA.1)
              rw [e10, bind_tc_ok]
              have hrep : H9.report = (sv.report X.toTables).write := by
                rw [hrep9, storedAt_saved (key := key') ok hgap hsvFA.1 hsvFA.2 rfl rfl rfl rfl rfl rfl]
              exact meets_pure rfl rfl ⟨v10, rfl, by show Last.done H9.report = _; rw [hrep, hv10],
                hR9.1⟩
            · intro t' L1 h hk
              obtain ⟨e, rfl⟩ := endKind_err hk
              refine ⟨.Err e, by simp [Check.branch_err, Check.residual_err], ?_⟩
              cases e with
              | Failed x => cases x <;> exact hk
              | _ => exact hk
          · intro t L h hk
            obtain ⟨e, rfl⟩ := endKind_err hk
            refine ⟨.Err e, { x6 with line := L }, by simp [Check.branch_err, Check.residual_err], rfl, ?_⟩
            cases e with
            | Failed x => cases x <;> exact hk
            | _ => exact hk
        · intro t' L1 h hk
          obtain ⟨e, rfl⟩ := endKind_err hk
          refine ⟨.Err e, by simp [Check.branch_err, Check.residual_err], ?_⟩
          cases e with
          | Failed x => cases x <;> exact hk
          | _ => exact hk
      · intro t' L1 h hk
        obtain ⟨e, rfl⟩ := endKind_err hk
        refine ⟨.Err e, by simp [Check.branch_err, Check.residual_err], ?_⟩
        cases e with
        | Failed x => cases x <;> exact hk
        | _ => exact hk
    · intro t' L1 h hk
      obtain ⟨e, rfl⟩ := endKind_err hk
      refine ⟨.Err e, by simp [Check.branch_err, Check.residual_err], ?_⟩
      cases e with
      | Failed x => cases x <;> exact hk
      | _ => exact hk
  · intro t' L1 h hk
    obtain ⟨e, rfl⟩ := endKind_err hk
    refine ⟨.Err e, by simp [Check.branch_err, Check.residual_err], ?_⟩
    cases e with
    | Failed x => cases x <;> exact hk
    | _ => exact hk

end Refine.MoulinMajorityFull
