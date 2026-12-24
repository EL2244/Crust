import Refine.MoulinMajorityFull.Proof.Audit
import Refine.MoulinMajorityFull.Proof.ClaimKeeps
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartStepKeys
import Refine.MoulinMajorityFull.Proof.PartySoundKey
import Refine.MoulinMajorityFull.Proof.PartySoundPhases
import Refine.MoulinMajorityFull.Proof.PartySoundRunsK
open Common MoulinMajority
open _root_.Rust MoulinMajority moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Classical
namespace SoundStarts
variable {D B : Type}

theorem keyShare_exists (Y : Rust.Ext) {nm b : Bytes} {r : Saved} (h : savedIn Y.toTables nm b = some r) :
    ∃ rec, Parts.KeyShareOf Y (digOf r.called) b rec ∧ KeyShareIs Y.toTables rec r := by
  obtain ⟨hf, -, hc, hb⟩ := savedIn_eq_some.1 h
  have hlen : b.length ≤ Usize.max := by
    have := Saved.bytes_length (X := Y.toTables) hf; have := SoundKey.usize_32; rw [← hb]; omega
  let s : Slice U8 := alloc.vec.Vec.deref (alloc.vec.Vec.from (unbytes b) (by simpa [unbytes] using hlen))
  have hs : bytes s.val = b := by simp [s, alloc.vec.Vec.deref, alloc.vec.Vec.from_val]
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (keyShare_read_spec (X := Y) (arr 64#usize (digOf r.called)) s)
  have ea : bytes (arr 64#usize (digOf r.called)).val = r.called := by
    erw [bytes_arr]; exact ofFn_fix 64 _ hf.called
  rw [ea, hs, hc, h] at ho
  cases ho with
  | some hrec => exact ⟨_, ⟨s, hs, eo⟩, hrec⟩

theorem needOf_batch {X : Tables} {q : PartyQ D B ApprovalsQ} {tk : Asked} {new : Bool} {r : Saved} {b : Bytes}
    (h : q.needOf X tk new = some (.batch r b)) : tk.kind.val = 2 ∧ new = false := by
  unfold PartyQ.needOf at h
  split at h
  · cases h
  · next hk => exact ⟨hk, rfl⟩
  · simp [Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  · simp [Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  · cases h

theorem framed_holds {tk : Asked} {roster : Bytes} (h : framed tk roster = true) : ∀ s ∈ tk.parties, 1 ≤ s ∧ s ≤ committeeSize roster := by
  unfold framed committeeHolds at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem starts_batch (hw : System.Platform.numBits = 64) (Y : Rust.Ext) (pq : QParts batch.Ready Signing)
    (hops : pq.ops Y.toTables = Parts.ops Y)
    (hready : ∀ {G' : Setup} (rb : batch.Ready) (H : Here G') keep (dL : Duty G') pool,
      pq.readyIs Y.toTables rb H keep dL pool = SoundReady.ReadyIs rb H keep pool) {G : Setup} {ws : Wires G} {j : Party G}
    {parts : List Bytes} {t : _root_.MoulinMajority.Task G} {keys : Party G → ℕ} {q : PartyQ (DutyQ batch.Ready Signing) batch.Ready ApprovalsQ}
    {rd : AdmitReads} {tk : Asked} {new : Bool} {place : ℕ} {r : Saved} {b dd : Bytes}
    (hG : G.Ok) (hlaws : ring.HeldLaws Y) (htk : taskIn dd = some tk)
    (hadm : q.admit rd Y.toTables tk new = some (place, .batch r b, true))
    (hts : testsOf Y.toTables ws j dd = some (parts, t, keys)) (hok : t.Ok) (hpl : (t.partyList ++ t.receiverList)[place]? = some j)
    (hws : ∀ x ∈ ws.committees, x.2.2 = Y.toTables.hashed "cohort" [x.2.1] ∧ Laid G x.1 x.2.1)
    (hrecs : ∀ e ∈ ws.stored, e.2.1.length = 64)
    (hrec3 : ∀ e ∈ ws.stored, e.2.1 = tk.keyShare.getD [] → e.1 = j →
      r.rho = e.2.2.1.rho ∧ r.t = e.2.2.1.t ∧ (∃ x ∈ ws.committees, x.1 = e.2.2.1.committee ∧ x.2.1 = r.committee) ∧
        r.party = G.point j ∧ savedIn Y.toTables (tk.keyShare.getD []) b = some r) :
    StartMeets pq Y.toTables (Parts.run Y (dutyOf dd place (.batch r b))) (needDuty t tk j (.batch r b)) t j parts := by
  obtain ⟨hn, x, hx, hplace, hfr, -⟩ := admit_parts hadm
  obtain ⟨hk2, rfl⟩ := needOf_batch hn
  simp only [PartyQ.partyFits, Option.some.injEq] at hx
  subst hx
  obtain ⟨a, ha, hparts, hask, hback⟩ := asked_of_testsOf hG (sized_of (fun x hx => (hws x hx).1) hrecs) hts
  rw [htk] at ha
  cases ha
  cases t with
  | keygen ρ => exact absurd hk2 (by rw [show tk.kind = 1 from hask.kind]; decide)
  | reshare S key ρ => exact absurd hk2 (by rw [hask.kind.1]; decide)
  | batch S key n =>
  have hnk : n.slots = 0 := by
    have e := hask.kind.1
    by_contra hk0
    rw [if_neg hk0] at e
    rw [e] at hk2
    exact absurd hk2 (by decide)
  have hnw : n.signerCount = 0 := by
    have hsz := hask.size S key n rfl
    have hp : tk.pack = none := by
      have hf := (taskIn_eq_some.1 htk).1
      rcases hpk : tk.pack with _ | x
      · rfl
      · have h4 := hf.pack.1 (by simp [hpk])
        rw [h4] at hk2
        exact absurd hk2 (by decide)
    rw [hp] at hsz
    simp only [Option.elim, Prod.mk.injEq] at hsz
    exact hsz.2
  obtain ⟨n, nk, nw⟩ := n
  simp only at hnk hnw
  subst hnk hnw
  have hS : (Task.batch S key n : _root_.MoulinMajority.Task G).partyList.length = tk.parties.length := by
    rw [hask.parties, partyPoints, List.length_map]; rfl
  have hlt0 : place < tk.parties.length := by
    simp only [placeIn, Bool.false_eq_true, if_false] at hplace
    exact (List.findIdx?_eq_some_iff_findIdx_eq.1 hplace).1
  have hjS : j ∈ S := by
    rw [List.getElem?_append_left (by omega)] at hpl
    have := List.mem_of_getElem? hpl
    simpa [Task.partyList, Task.parties] using this
  obtain ⟨y, hy, hky, -⟩ := hback
  obtain ⟨hyr, hyn, hyh⟩ := heldBy_facts hy
  have hyj : y.1 = j := by
    have := List.find?_some hy
    simp only [decide_eq_true_eq] at this
    exact this.2.2 hjS
  obtain ⟨hrho, hT, ⟨xr, hxr, hxr1, hxr2⟩, hseat, hsaved⟩ := hrec3 y hyr hyn hyj
  obtain ⟨hrf, -, -, -⟩ := savedIn_eq_some.1 hsaved
  obtain ⟨rec, hro, hri⟩ := keyShare_exists Y hsaved
  obtain ⟨tt, htt, hatt⟩ := task_exists hw htk
  have hlt := place_lt hG hpl hask.within
  have hpu : (⟨BitVec.ofNat _ place⟩ : Usize).val = place := by
    show (BitVec.ofNat _ place).toNat = place
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by simp [hw]; omega)
  have hdi : Parts.DutyIs Y (dutyOf dd place (.batch r b)) (.Batch tt ⟨BitVec.ofNat _ place⟩ rec) := ⟨htt, hpu, hro⟩
  have hlaid : Laid G key.committee r.committee := by rw [← hxr2, ← hyh, ← hxr1]; exact (hws xr hxr).2
  have hne : (G.members key.committee).Nonempty := ⟨j, hok.1 hjS⟩
  have hk : tt.kind = kindOf (Task.batch S key n : _root_.MoulinMajority.Task G) := by
    have e : kindNo tt.kind = 2 := by
      rw [show kindNo tt.kind = (asked tt).kind from rfl, hatt]; simpa using hask.kind.1
    show tt.kind = .Batch
    cases h : tt.kind <;> rw [h] at e <;> first | rfl | exact absurd e (by decide)
  have hs : tt.parties.val.map (·.val) = (Task.batch S key n : _root_.MoulinMajority.Task G).partyList.map G.point := by
    show (asked tt).parties = _
    rw [hatt, hask.parties]; rfl
  have hrr : bytes rec.committee.val = r.committee := hri.committee
  have hcrew := quorum_of_spec (t := Task.batch S key n) tt rec.committee none hk hs
    (SoundCarried.committeeHead_of_laid hG (by rw [hrr]; exact hlaid) hne) ⟨by simp [Task.receivers], rfl⟩
  have htries : tt.attempts.val = n := by
    have e1 : (asked tt).attempts.val = tt.attempts.val := rfl
    rw [← e1, hatt]; exact hask.attempts
  have hplaced : ∀ c : quorum.Quorum, QuorumIs c (Task.batch S key n) → ∃ k, link.placed rec.keys c = ok k := by
    intro c hc
    have hfits : LinkFits (Task.batch S key n : _root_.MoulinMajority.Task G) :=
      ⟨hG, hok, fun k hk => by simp [Task.receiverList, Task.receivers] at hk, by
        have h1 : (Task.batch S key n : _root_.MoulinMajority.Task G).partyList.length ≤ 128 := by
          rw [Task.partyList, Finset.length_sort]; exact (Finset.card_le_card hok.1).trans (Linking.Keep.card_on hG _)
        have h2 : (Task.batch S key n : _root_.MoulinMajority.Task G).receiverList.length = 0 := by simp [Task.receiverList, Task.receivers]
        have h3 : (Task.batch S key n : _root_.MoulinMajority.Task G).f ≤ 128 := by
          show (G.threshold key.committee - 1) / 2 ≤ 128
          obtain ⟨-, h4, -⟩ := ((hG.2 key.committee).2.2).resolve_left hne.ne_empty
          have hco' := Linking.Keep.card_on hG key.committee
          omega
        have := SoundKey.usize_32
        show ((Task.batch S key n : _root_.MoulinMajority.Task G).partyList ++ (Task.batch S key n : _root_.MoulinMajority.Task G).receiverList).length +
          2 * (Task.batch S key n : _root_.MoulinMajority.Task G).f + 1 ≤ Usize.max
        rw [List.length_append, h2]; omega⟩
    have hkeys : ∀ i ∈ (Task.batch S key n : _root_.MoulinMajority.Task G).partyList, 64 * G.point i ≤ rec.keys.val.val.length := by
      intro i hi
      have hl : rec.keys.val.val.length = 64 * committeeSize r.committee := by rw [← bytes_length, hri.keys, hrf.keys]
      have hin : G.point i ∈ tk.parties := by rw [hask.parties]; exact List.mem_map_of_mem hi
      have h2 : G.point i ≤ committeeSize r.committee := (framed_holds hfr (G.point i) hin).2
      rw [hl]; omega
    obtain ⟨k, ek, -⟩ := spec_imp_exists (link.placed_spec hfits hc rec.keys hkeys)
    exact ⟨k, ek⟩
  refine ⟨fun r L v => ∃ r0, (∃ ready y, r0 = .Ok (.Batch ready) ∧ y.line = L ∧
      Batch.PreparedK (Task.batch S key n) rec (.Ok (.Ready ready)) y v) ∧ r = SoundStart.mapRes r0, ?_, ?_, ?_⟩
  · rintro r L v ⟨r0, ⟨ready, y, rfl, -⟩, rfl⟩
    exact ⟨_, rfl⟩
  · rintro o L v ⟨r0, ⟨ready, y, rfl, -, hprep⟩, e⟩
    simp only [SoundStart.mapRes, Parts.doneQ, core.result.Result.Ok.injEq] at e
    subst e
    unfold Batch.PreparedK at hprep
    split at hprep
    · next p keep hv1 =>
      obtain ⟨ready', z, hr', htr, -, hrid, -, -, -, -, hRI, hrec⟩ := hprep
      cases hr'
      obtain ⟨-, -, hcalled, -⟩ := savedIn_eq_some.1 hsaved
      refine ⟨p, keep, by rw [hv1]; rfl, by rw [hops]; exact SoundReady.readyAs_of Y ⟨keep, z, htr⟩ hRI.2.2.2, by rw [hops]; exact hrid,
        ?_, ⟨needDuty (Task.batch S key n) tk j (.batch r b), by rw [hready]; exact hRI⟩⟩
      rw [hops]
      show List.ofFn (Rust.fixed 64 ready.key_share.val) = parts.getD 5 []
      rw [hrec, ofFn_fixed 64 _ (by simp), hri.called, hcalled, hparts]
      simp [Asked.parts]
    · exact hprep.elim
  · intro past h hsp
    rw [SoundStarts.run_eq Y hdi]
    refine SoundStart.meets_mapRun_q ?_
    have hne2 : (G.members key.committee).Nonempty := hne
    obtain ⟨hsub, hSne, ht3, hK4a, hK32, hK4d⟩ := hok
    have hco : (G.members key.committee).card ≤ 128 := Linking.Keep.card_on hG key.committee
    have hold : (Task.batch S key n : _root_.MoulinMajority.Task G).partyList.length ≤ 128 := by
      rw [Task.partyList, Finset.length_sort]; exact (Finset.card_le_card hsub).trans hco
    have hnews : (Task.batch S key n : _root_.MoulinMajority.Task G).receiverList = [] := by simp [Task.receiverList, Task.receivers]
    have hall : (allParties (Task.batch S key n : _root_.MoulinMajority.Task G)).length ≤ 128 := by rw [allParties, List.length_append, hnews]; simpa using hold
    have hu := SoundKey.usize_32
    have hnp : NewPoints (Task.batch S key n : _root_.MoulinMajority.Task G) := fun k hk => by simp [hnews] at hk
    have hsm : Small (Task.batch S key n : _root_.MoulinMajority.Task G) := by
      have h3 : (Task.batch S key n : _root_.MoulinMajority.Task G).f ≤ 128 := by
        show (G.threshold key.committee - 1) / 2 ≤ 128
        obtain ⟨-, h4, -⟩ := ((hG.2 key.committee).2.2).resolve_left hne2.ne_empty
        omega
      show ((Task.batch S key n : _root_.MoulinMajority.Task G).partyList ++ (Task.batch S key n : _root_.MoulinMajority.Task G).receiverList).length +
        2 * (Task.batch S key n : _root_.MoulinMajority.Task G).f + 1 ≤ Usize.max
      rw [List.length_append, hnews]; simp only [List.length_nil]; omega
    have hok' : (Task.batch S key n : _root_.MoulinMajority.Task G).Ok := ⟨hsub, hSne, ht3, hK4a, hK32, hK4d⟩
    have hpl1 : ∀ i ∈ (Task.batch S key n : _root_.MoulinMajority.Task G).partyList, 64 * G.point i ≤ r.keys.length := by
      intro i hi
      have hin : G.point i ∈ tk.parties := by rw [hask.parties]; exact List.mem_map_of_mem hi
      have h2 : G.point i ≤ committeeSize r.committee := (framed_holds hfr (G.point i) hin).2
      rw [hrf.keys]; omega
    have hpair : ∀ i ∈ (Task.batch S key n : _root_.MoulinMajority.Task G).partyList, (r.pair (G.point i)).length = 64 := by
      intro i hi
      have := hpl1 i hi
      have h1 := (hG.1 i).1
      simp only [Saved.pair, List.length_take, List.length_drop]; omega
    have hseats : tt.parties.val.length < 2 ^ 20 := by
      have hf := (taskIn_eq_some.1 htk).1
      have e : tt.parties.val.length = tk.parties.length := by
        rw [← hatt]; show _ = (nats tt.parties.val).length; simp [nats]
      rw [e]; have := hf.parties.1; omega
    have hpre : BatchPre (X := Y) (Line.start past (some h)) tt rec ⟨BitVec.ofNat _ place⟩
        (needDuty (Task.batch S key n) tk j (.batch r b)) S key n j parts :=
      { hhost := rfl, hshort := hsp, htr0 := by omega
        hnt := fun f hf _ => by
          have e : (batchH j S key n parts (needDuty (Task.batch S key n) tk j (.batch r b))).l.fields =
              [.nonces, .octets ((Task.batch S key n : _root_.MoulinMajority.Task G).rounders.sort (· ≤ ·))] := rfl
          rw [e] at hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl <;> rfl
        hrnd := fun c hc => ⟨_, _, Audit.rounders_of hc hG hok', by
          have hpo : place < (Task.batch S key n : _root_.MoulinMajority.Task G).partyList.length := by omega
          have hj' : (Task.batch S key n : _root_.MoulinMajority.Task G).partyList[place]? = some j := by
            rwa [List.getElem?_append_left hpo] at hpl
          have hnd : (Task.batch S key n : _root_.MoulinMajority.Task G).partyList.Nodup := Finset.sort_nodup _ _
          rw [hpu, ← Finset.mem_sort (· ≤ ·), Audit.rounders_take hG hok']
          constructor
          · intro hp
            exact List.mem_of_getElem? (by rw [List.getElem?_take, if_pos hp]; exact hj')
          · intro hm
            obtain ⟨k, hk, hkj⟩ := List.getElem_of_mem hm
            rw [List.getElem_take] at hkj
            have hk' : k < (Task.batch S key n : _root_.MoulinMajority.Task G).partyList.length := by simp at hk; omega
            have := (List.Nodup.getElem_inj_iff hnd (hi := hk') (hj := hpo)).1 (by
              rw [hkj]; exact (List.getElem_of_getElem? hj').choose_spec.symm)
            simp at hk; omega⟩
        hcls := by
          refine spec_mono (committee_class_spec (by rw [hrr]; exact hrf.committee)) fun m hm => ?_
          rw [hm, hrr]
          obtain ⟨h3, -, -⟩ := hlaid
          have ht := ((hG.2 key.committee).2.2).resolve_left hne2.ne_empty
          have hm' : Moulin.Proof.Up.most (G.params key.committee) ≤ 128 := by cases G.params key.committee <;> decide
          have e : r.committee[2]? = some (Fin.ofNat 256 (Moulin.Proof.Up.most (G.params key.committee) + 65)) := by
            have := congrArg (·[2]?) h3
            simpa [List.getElem?_take] using this
          unfold committeeClass
          rw [List.getD_eq_getElem?_getD, e]
          simp only [Option.getD_some, Fin.val_ofNat]
          rw [Nat.mod_eq_of_lt (by omega)]
          show _ = Draw.classNo (G.params key.committee)
          cases G.params key.committee <;> rfl
        h32 := (((hG.2 key.committee).2.2).resolve_left hne2.ne_empty).2.2
        hG := hG, htOk := hok', hnp := hnp, hK := by omega, hfits := ⟨hG, hok', hnp, hsm⟩
        hkeys := fun i hi => by
          apply hpair
          unfold Task.partners at hi
          have hi' := List.mem_of_mem_erase hi
          split at hi'
          · rw [hnews, List.append_nil] at hi'; exact hi'
          · exact List.mem_of_mem_take hi'
        hsmall := hsm, hseats := by omega, htotal := by omega
        hsize := by rw [List.length_append, hnews]; simp only [List.length_nil]; omega
        hshows := fun Ss hSs hl => by
          have hf : Ss.flatten.length = 64 * Ss.length := by
            rw [List.length_flatten]
            rw [List.map_congr_left (g := fun _ => 64) (fun y hy => hl y hy), List.map_const', List.sum_replicate, smul_eq_mul,
              Nat.mul_comm]
          have hr : ((Task.batch S key n : _root_.MoulinMajority.Task G).partners j).flatMap
              (batchH j S key n parts (needDuty (Task.batch S key n) tk j (.batch r b))).runs = [] := by
            simp [batchH, Here.begin]
          rw [List.length_append, hr, hf]; simp only [List.length_nil]; omega
        hn16 := by omega, laws := hlaws
        hC := by
          have := Check.checks_of hG hok' (by simp [Task.receivers]) hsm
          have hn0 : n ≠ 0 := by omega
          simpa [Task.attempts, hn0] using this
        hi := hjS
        hkeysOld := fun i hi => hpair i (List.mem_of_mem_erase hi)
        hbig8 := by omega, hw := hw, hsz := hold
        hpk0 := by have := hri.key; rw [hrho, hT, ← hky] at this; exact this
        hshare0 := Check.holdsP_tab.1 hri.share
        hsq0 := Check.holdsQ_tab.1 hri.shareQ
        hK4 := ⟨by omega, hK32⟩
        hold1 := by rw [Task.partyList, Finset.length_sort]; exact Finset.card_pos.2 hSne
        hbig := by omega
        hshowLen := by
          have hp : ((Task.batch S key n : _root_.MoulinMajority.Task G).partners j).length ≤ 128 := by
            unfold Task.partners
            refine List.length_erase_le.trans ?_
            split
            · rw [List.length_append, hnews]; simpa using hold
            · exact (List.length_take_le' _ _).trans hold
          omega
        hrid := fun c ns hc hl _ => by rw [hparts, ← hatt]; exact task_sid_flatten tt hseats c hc hl
        hkl := fun i hi => by rw [← bytes_length, hri.keys]; exact hpl1 i hi
        hnews := hnews }
    have hm := runOn_batch_meetsK (X := Y) (Line.start past (some h)) tt _ rec (hcrew fun h0 => (h0 rfl).elim) (by rw [hpu]; exact hpl)
      ⟨hk, htries, by rw [hatt, hparts]⟩ hri (fun _ => rfl) hpre
    unfold batchH at hm
    rw [show batchRunK Y.K (needDuty (Task.batch S key n) tk j (.batch r b)) key =
      startRun Y.K _ (batchRestK Y.K _ key) from batchRunK_eq _ _ _, startRun_keys] at hm
    exact hm

theorem needOf_reshare {X : Tables} {q : PartyQ D B ApprovalsQ} {tk : Asked} {new : Bool} {r : Saved} {b nr : Bytes}
    (h : q.needOf X tk new = some (.reshare r b nr)) : tk.kind.val = 3 ∧ new = false ∧ q.approvals.resharedTo tk = some nr := by
  unfold PartyQ.needOf at h
  split at h
  · cases h
  · simp [Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  · next hk =>
    obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨nr', hnr, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    exact ⟨hk, rfl, hnr⟩
  · simp [Option.map_eq_some_iff] at h
  · cases h

theorem resharedTo_mem {a : ApprovalsQ} {tk : Asked} {nr : Bytes} (h : a.resharedTo tk = some nr) : ∃ p n, a.old p = some (nr, n) := by
  unfold ApprovalsQ.resharedTo at h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨p, e.2, by rw [he]⟩

end SoundStarts
end Refine.MoulinMajorityFull
