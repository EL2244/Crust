import Refine.MoulinMajorityFull.Proof.KeyStore
import Refine.MoulinMajorityFull.Proof.ReshareDealPartyRun
import Refine.MoulinMajorityFull.Proof.ReshareFacts
import Refine.MoulinMajorityFull.Proof.ReshareFactsK1
import Refine.MoulinMajorityFull.Proof.ReshareK1
import Refine.MoulinMajorityFull.Proof.ReshareRowsLast
import Refine.MoulinMajorityFull.Proof.ReshareSeam
import Refine.MoulinMajorityFull.Proof.ReshareSent
import Refine.MoulinMajorityFull.Proof.ReshareStages
open Common _root_.Rust MoulinMajority
open moulin_majority_full.key_share moulin_majority_full.resharing
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup} [X : MoulinMajority.Rust.Ext]

theorem hand_on_try (ok : G.Ok) (h64 : System.Platform.numBits = 64) {x : link.Link} {H : Here G} {task1 : task.Task}
    {record1 : KeyShare} {new : Committee} {r : Saved} {d : Duty G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}
    (home : Bytes → Option ℕ) (hx : LinkIs x H .early) (hn : H.l.n = 0) (ht : AskedIs X.toTables home (asked task1) H.l.task)
    (hk : H.l.task = .reshare S key ρ) (hj : H.l.party ∈ S) (hd : ReshareDuty H record1 new r d) (hnew : H.l.task.receivers ≠ ∅)
    (hb : H.bare = false) (htr : H.l.attempts = 0) (htok : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task)
    (hf : LinkFits H.l.task) (hkem : ∀ y, X.valid y = decide (X.K.key y)) (hct : ∀ y : Bytes, y.length = 1568 → X.K.ct y)
    (hout : x.line.out = none) (hhostl : x.line.host.isSome) (hshort : ShortLine x.line)
    (hled : x.passed.bv = 0) (henc : ∀ key c, (X.K.enc key c).1.length = 1568)
    (hbig : 1568 * (allParties H.l.task).length ≤ 2 ^ 25)
    (hshow : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    (hparts : H.l.parts = (asked task1).parts) (hseats : task1.parties.val.length < 2 ^ 20)
    (hro : ∀ j ∈ H.l.task.parties, G.point j ≤ committeeSize (bytes record1.committee.val))
    (hrn : ∀ j ∈ H.l.task.receivers, G.point j ≤ committeeSize (bytes new.val))
    (hnh : ∀ nv, task1.new = some nv → bytes nv.val = X.hashed "cohort" [bytes new.val]) (hrt : committeeThreshold (bytes new.val) = G.threshold ρ)
    (hrk : x.run_keys.val = []) (hr0 : ∀ j, H.runs j = []) (hst : H.l.start = 0)
    (hdn : ∀ j, j ∉ H.l.task.parties → d.keys j = [])
    (hfit : r.Fits) (hpt : ∀ j ∈ H.l.task.parties, G.point j ≤ committeeSize r.committee) (hp1 : ∀ j, 1 ≤ G.point j) :
    Meets X.toTables (fun y : link.Link => y.line) endKind (reshare_old x task1 record1 new)
      ((reshareRun X.K d key ρ).run H) x.line
      (fun t y v => ∃ b, t = .Ok b ∧ v.1 = .last (bytes b.val) ∧ LinkIs y v.2 .committed) := by
  rw [reshareRun_open X.K d key ρ H hnew]
  unfold reshare_old
  simp only [core.mem.take, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, alloc.sync.Arc.Insts.CoreDefaultDefault.default,
    secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  refine Check.meets_step (reshare_placed hd htok hf hx.group hdn hfit hpt) fun keys hpk => ?_
  refine Check.meets_step (task_hash_spec task1 hseats) fun a2 ha2 => ?_
  have hfirst : resharing.first ⦃ v => (∀ (t : MoulinMajority.Task G) n kept, t.receivers ≠ ∅ →
      List.Forall₂ (FieldIs t n kept) v.val [.nonces, .ciphertexts t.partyList t.receiverList, .ciphertexts t.receiverList (t.partyList ++ t.receiverList)]) ∧
      ∀ c ∈ v.val, c.from = .Old ∨ c.from = .All ∨ c.from = .New ⦄ := by
    obtain ⟨v, e, h1⟩ := spec_imp_exists (reshare_first_spec (G := G))
    obtain ⟨v', e', h2⟩ := spec_imp_exists reshare_first_from
    rw [e] at e' ⊢
    simp only [Result.ok.injEq] at e'
    subst e'
    exact (spec_ok _).2 ⟨h1, h2⟩
  refine Check.meets_step hfirst fun v ⟨hv, hvf⟩ => ?_
  have hfl : H.l.task.rounds.getD 0 [] = .nonces :: [.ciphertexts H.l.task.partyList H.l.task.receiverList, .ciphertexts H.l.task.receiverList (H.l.task.partyList ++ H.l.task.receiverList)] := by
    rw [hk]; simp [Task.rounds]
  have hk1 := k1_start ok hx hn hb (.inr ⟨S, key, ρ, hk⟩) htr (by rw [hk]; rfl) htok hnp hs hkem hct henc hbig hout hhostl
    task1 (Array.make 2#usize [record1.committee, new] (by simp)) a2 v keys d
    (reshare_hosts ok hd hro hrn x.place.val (by simp)) hpk
    (reshare_k64 hd hk htok htr hn (by rw [hk]; exact hj) hfit hpt hp1) (reshare_ctx hnew hparts ha2) (reshare_sid hparts hseats)
    (cs := [.ciphertexts H.l.task.partyList H.l.task.receiverList, .ciphertexts H.l.task.receiverList (H.l.task.partyList ++ H.l.task.receiverList)]) (by
      have hall := allParties_length_le ok htok
      simp only [allParties, List.length_append] at hall
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact ⟨_, _, rfl, by omega, by omega⟩
      · exact ⟨_, _, rfl, by omega, by simp; omega⟩) (by simp) hfl
    ⟨false, hv H.l.task 0 false hnew⟩ hvf hshow hshort (start_runs hrk hr0) hst
  have hk1' := meets_learns hk1 (learns_first X.K d hn ({} : Message G) ∅ false false .other x.line)
  refine meets_bind_pair hk1' ?_ ?_
  · rintro t1 x1 ⟨v1, H1⟩ ⟨⟨rfl, hx1, hsh1, hpass1, -, hK1, y1, rfl⟩, hAG⟩
    have hAG1 : ArcsGood H1 := hAG y1 rfl
    simp only [Check.branch_ok, bind_tc_ok]
    obtain ⟨nv, hnv, -⟩ := reshare_new_some ht hk
    simp only [hnv, core.option.Option.ok_or, bind_tc_ok, Check.branch_ok]
    refine Check.meets_step (degree_holds_spec new nv x1.quorum.val.new_f hd.newFits (hnh nv hnv)
      (by rw [reshare_degree hx1.group (hK1.t.trans hk) hrt])) fun _ _ => ?_
    have e1 : H1.l.task = H.l.task := hK1.t
    have e2 : H1.l.party = H.l.party := hK1.party
    have hk1t : H1.l.task = .reshare S key ρ := e1.trans hk
    have htok1 : H1.l.task.Ok := e1 ▸ htok
    have hseat1 : H1.l.party ∈ H1.l.task.partyList ++ H1.l.task.receiverList := by
      rw [e1, e2, hk]; exact List.mem_append_left _ ((Finset.mem_sort _).2 hj)
    obtain ⟨⟨s5, s6⟩, hD, hDP⟩ := reshare_deal_party ok (x0 := x1) (H0 := H1) hk1t (by rw [e1]; exact hnew) hx1
      hK1.n hsh1 htok1 (by rw [e1]; exact hs) (by rw [e1]; exact hnp) (by rw [e1]; exact hf)
      (by rw [hK1.bare]; exact hb) (by rw [hK1.attempts]; exact htr) hK1.seeds (fun b => dealKeys_k1 htok hK1 b)
      (fun b => hAG1.deal htok1 b (reshare_per_lt ok htok1 hk1t b)) hseat1
      (fun _ j hj => by
        have hnd : (H1.l.task.partyList ++ H1.l.task.receiverList).Nodup := allParties_nodup htok1
        obtain ⟨hne, hj'⟩ := hnd.mem_erase_iff.1 hj
        rw [e2] at hne
        rw [e1] at hj'
        exact hK1.keys j hj' hne)
      (by rw [e1, e2]; exact hK1.runs) h64
    rw [← e1, ← e2]
    have eg : (earlyP (partyRole X.K) (reshareDealFlow H1.l.task H1.l.party) >>= reshareRest X.K d key ρ) H1 =
        ((earlyP (partyRole X.K) (reshareDealFlow H1.l.task H1.l.party)).run H1 >>= fun p => (reshareRest X.K d key ρ p.1).run p.2) := rfl
    rw [eg]
    refine meets_bind_pair (resharing_deal_meets H1.l.task H1.l.party hD (x := x1) (H := H1) ⟨rfl, rfl⟩) ?_ ?_
    · rintro t2 x3 ⟨v2, H3⟩ ⟨pts, rfl, rfl, h3, hpts⟩
      simp only [Check.branch_ok, bind_tc_ok]
      have hk03 : H3.l.task.slots = 0 := by rw [h3.2.2.1.t, hk1t]; rfl
      simp only [reshareRest, StateT.run_bind, pass_run, Here.passed_of hk03, pure_bind, StateT.run_get, late, resharing_split, lateP_bind]
      simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Check.degree_eq]
      obtain ⟨hx3, hsh3, hF3, hp3, hk3⟩ := h3
      have ek3 : H3.l.task = .reshare S key ρ := hF3.t.trans hk1t
      have ei3 : H3.l.party = H.l.party := hF3.party.trans e2
      have hi3 : H3.l.party ∈ H3.l.task.parties := by rw [ek3, ei3]; exact hj
      obtain ⟨hp8, hq16⟩ := plain_tabs ek3 hi3 hpts
      refine Check.meets_step (reshare_held_p ek3 hi3 H3.own H3.wide d.share (sh := alloc.vec.Vec.deref record1.share) (share_holds hd).1 hp8)
        fun p hp => ?_
      refine Check.meets_step (reshare_held_q ek3 hi3 H3.own H3.wide d.share (sh := alloc.vec.Vec.deref record1.share_q) (share_holds hd).2
        hq16) fun q hq => ?_
      have hsent := reshare_sent ok (x := x3) (H := H3) hx3 (by rw [hF3.bare, hK1.bare]; simp [hb])
        (by rw [hF3.n, hK1.n]; omega) (by rw [ek3, ← hk]; exact htok) (by rw [ek3, ← hk]; exact hnp)
        (by rw [ek3, ← hk]; exact hs) ek3 hi3
        (late_ready hk htok (by rw [hk]; exact hj) hK1 hAG1 hF3 hF3.sid hx3.place) H3.wide d.share
        (p := alloc.vec.Vec.deref p) (u := alloc.vec.Vec.deref q)
        (a := alloc.vec.Vec.deref s5) (b := alloc.vec.Vec.deref s6)
        (by simpa [alloc.vec.Vec.deref] using hp) (by simpa [alloc.vec.Vec.deref] using hq)
        (parts_tabs ok hk1t htok1 (by rw [e2, hk1t]; exact hj) hF3 hDP).1 (parts_tabs ok hk1t htok1 (by rw [e2, hk1t]; exact hj) hF3 hDP).2
      obtain ⟨g1, g2, e, eg1, eg2, ee, he⟩ := hsent
      obtain ⟨s1, v1, s2, v2, c, es1, ev1, es2, ev2, ec, hc⟩ := reshare_coins ek3 hi3 H3.own H3.wide d.share
        (plain := pts.plain) (plainQ := pts.plain_q) (by simpa [alloc.vec.Vec.deref] using hp8)
        (by simpa [alloc.vec.Vec.deref] using hq16)
      simp only [Std.uncurry_apply_pair, eg1, eg2, ee, es1, ev1, es2, ev2, ec, bind_tc_ok, secret.Secret.new,
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, core.mem.drop]
      have hseatOU : H.l.party ∈ H.l.task.parties ∪ H.l.task.receivers := by rw [hk]; exact Finset.mem_union_left _ hj
      have h0 := open_start ok hk rfl hseatOU htr hb htok hnp hs hK1 (⟨hx3, hsh3, hF3, hp3, hk3⟩ : dealAt x1 H1 3 x3 H3)
        (by rw [hpass1]; exact hled)
      have hoold : H.l.party ∈ (Task.reshare S key ρ : MoulinMajority.Task G).parties := hj
      have O := reshare_opens_party ok (S := S) (key := key) (ρ := ρ) H.l.party x1.keys
        (reshareKeep (.reshare S key ρ) H.l.party H3.own H3.wide d.share) e c
        (fun _ => by rw [← ek3, ← ei3]; exact he)
        (fun _ => by simp [coinSent, hoold, (reshareKeep_old rfl hoold H3.own H3.wide d.share).2.2.1, cut_cut])
        (fun _ => by rw [← ek3, ← ei3]; exact hc)
      have ekeep : enterKeep H3.l.task H3.l.party (passOut (reshareKept H1.l.task) H3.l.party H3.l.task H3.own) H3.wide d.share =
          reshareKeep (.reshare S key ρ) H.l.party H3.own H3.wide d.share := by rw [ek3, ei3, hk1t]; rfl
      have eearly : reshareEarly H3.l.task H3.l.party = reshareEarly (.reshare S key ρ) H.l.party := by rw [ek3, ei3]
      rw [ekeep, eearly]
      simp only [LawfulMonad.bind_assoc]
      refine meets_bind_pair (resharing_open_meets (.reshare S key ρ) H.l.party O h0) ?_ ?_
      · rintro t4 x4 ⟨v4, H5⟩ ⟨⟨hR5, hA5, hp5, -⟩, o, dd, rr, rfl, rfl, tp, tq, t4', t8'⟩
        simp only [Check.branch_ok, bind_tc_ok, Std.lift]
        have hown : x4.owes (Array.make 1#usize [moulin_majority_full.key.COINS]).to_slice = Result.ok (.Ok ()) := by
          have h := link.Link.owes_spec x4 (Array.make 1#usize [moulin_majority_full.key.COINS]).to_slice
            (by intro c hc; simp at hc; subst hc; unfold moulin_majority_full.key.COINS; decide)
          obtain ⟨r4, e4, h4⟩ := spec_imp_exists h
          rw [e4, h4, if_pos]
          rw [hp5]
          rfl
        simp only [hown, bind_tc_ok, Check.branch_ok]
        obtain ⟨v15, e15, -⟩ := spec_imp_exists (rows_from_spec (G := G))
        obtain ⟨v16, e16, hv16⟩ := spec_imp_exists (opened_entry_spec o (ρ := rr) t4' t8' (p, q) hp hq)
        rw [e15, e16]
        simp only [bind_tc_ok]
        obtain ⟨K, hK⟩ : ∃ K, reshareLate H3.l.task H3.l.party key ρ 0 dd rr = PartySteps.send (rowsSent H3.l.task H3.l.party rr) K :=
          ⟨_, rfl⟩
        have eL : rowsSent H3.l.task H3.l.party rr = rowsSent (.reshare S key ρ) H.l.party rr := by rw [ek3, ei3]
        rw [hK, lateP_send_round, StateT.run_bind, LawfulMonad.bind_assoc, eL]
        have hi' : H.l.party ∈ (Task.reshare S key ρ : MoulinMajority.Task G).parties := hj
        have hL := rows_last ok (keep := reshareKeep (.reshare S key ρ) H.l.party H3.own H3.wide d.share) (r := rr) hR5 hA5 hi' e15
          (entry := v16) (by
            rw [hv16]
            simp [rowsSent, Finset.mem_union, hi', ek3, ei3])
        refine meets_game_bind hL ?_
        rintro t5 x5 ⟨w1, H6⟩ ⟨b, rfl, rfl, m, hw, rfl, hH6⟩
        simp only at hw hH6
        subst hw hH6
        exact meets_pure rfl rfl ⟨b, rfl, rfl, LinkIs.sent hR5.1 _ _ _ _⟩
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
