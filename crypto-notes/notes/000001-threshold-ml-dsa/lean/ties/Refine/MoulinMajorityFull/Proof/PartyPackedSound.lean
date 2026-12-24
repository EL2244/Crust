import Refine.MoulinMajorityFull.Proof.PartyPackedRuns
import Refine.MoulinMajorityFull.Proof.PartySoundStartBatch
open Common Refine.MoulinMajorityFull.PackedRun MoulinMajority
open _root_.Rust moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Classical
namespace SoundStarts

theorem framedPacked_holds {tk : Asked} {roster : Bytes} (h : framedPacked tk roster = true) :
    ∀ s ∈ tk.parties, 1 ≤ s ∧ s ≤ committeeSize roster := by
  unfold framedPacked committeeHolds at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem starts_packed (hw : System.Platform.numBits = 64) (Y : MoulinMajority.Rust.Ext) (pq : QParts batch.Ready Signing)
    (hops : pq.ops Y.toTables = Parts.ops Y)
    (hready : ∀ {G' : Setup} (rb : batch.Ready) (H : Here G') keep (dL : Duty G') pool,
      pq.readyIs Y.toTables rb H keep dL pool = SoundReady.ReadyIs rb H keep pool) {G : Setup} {ws : Wires G} {j : Party G}
    {parts : List Bytes} {t : MoulinMajority.Task G} {keys : Party G → ℕ} {q : PartyQ (DutyQ batch.Ready Signing) batch.Ready ApprovalsQ}
    {rd : AdmitReads} {tk : Asked} {new : Bool} {place : ℕ} {r : Saved} {b dd : Bytes}
    (hG : G.Ok) (hlaws : ring.HeldLaws Y) (htk : taskIn dd = some tk) (hpk : packedTask dd = true)
    (hadm : q.admitPacked rd Y.toTables tk new = some (place, .batch r b, true))
    (hts : testsOf Y.toTables ws j dd = some (parts, t, keys)) (hok : t.Ok) (hpl : (t.partyList ++ t.receiverList)[place]? = some j)
    (hws : ∀ x ∈ ws.committees, x.2.2 = Y.toTables.hashed "cohort" [x.2.1] ∧ Laid G x.1 x.2.1)
    (hrecs : ∀ e ∈ ws.stored, e.2.1.length = 64)
    (hrec3 : ∀ e ∈ ws.stored, e.2.1 = tk.keyShare.getD [] → e.1 = j →
      r.rho = e.2.2.1.rho ∧ r.t = e.2.2.1.t ∧ (∃ x ∈ ws.committees, x.1 = e.2.2.1.committee ∧ x.2.1 = r.committee) ∧
        r.party = G.point j ∧ savedIn Y.toTables (tk.keyShare.getD []) b = some r) :
    StartMeets pq Y.toTables (Parts.run Y (dutyOf dd place (.batch r b))) (needDuty t tk j (.batch r b)) t j parts := by
  obtain ⟨rfl, nm, r', b', hnm, hrq, hneed, hplace, hfr, -, -, -, -⟩ := admitPacked_iff.1 hadm
  cases hneed
  have hk4 : tk.kind = 4 := (packedTask_iff htk).1 hpk
  obtain ⟨a, ha, hparts, hask, hback⟩ := asked_of_testsOf hG (sized_of (fun x hx => (hws x hx).1) hrecs) hts
  rw [htk] at ha
  cases ha
  cases t with
  | keygen ρ => exact absurd hk4 (by rw [show tk.kind = 1 from hask.kind]; decide)
  | reshare S key ρ => exact absurd hk4 (by rw [hask.kind.1]; decide)
  | batch S key n =>
  have hnk : n.slots ≠ 0 := by
    intro hk0
    have e := hask.kind.1
    rw [if_pos hk0] at e
    rw [e] at hk4
    exact absurd hk4 (by decide)
  have hfit := (taskIn_eq_some.1 htk).1
  obtain ⟨nt, nk, nw⟩ := n
  simp only at hnk
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnk
  have hS : (Task.batch S key ⟨nt, k' + 1, nw⟩ : MoulinMajority.Task G).partyList.length = tk.parties.length := by
    rw [hask.parties, partyPoints, List.length_map]; rfl
  have hlt0 : place < tk.parties.length := (List.findIdx?_eq_some_iff_findIdx_eq.1 hplace).1
  have hnews : (Task.batch S key ⟨nt, k' + 1, nw⟩ : MoulinMajority.Task G).receiverList = [] := by simp [Task.receiverList, Task.receivers]
  have hjS : j ∈ S := by
    rw [List.getElem?_append_left (lt_of_lt_of_eq hlt0 hS.symm)] at hpl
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
  have hkP : tt.kind = .Packed := by
    have e : kindNo tt.kind = 4 := by
      rw [show kindNo tt.kind = (asked tt).kind from rfl, hatt]; simpa [hnk] using hask.kind.1
    cases h : tt.kind <;> rw [h] at e <;> first | rfl | exact absurd e (by decide)
  have hk : tt.kind = kindOf (Task.batch S key ⟨nt, k' + 1, nw⟩ : MoulinMajority.Task G) := by
    rw [hkP]; simp [kindOf]
  have hs : tt.parties.val.map (·.val) = (Task.batch S key ⟨nt, k' + 1, nw⟩ : MoulinMajority.Task G).partyList.map G.point := by
    show (asked tt).parties = _
    rw [hatt, hask.parties]; rfl
  have hrr : bytes rec.committee.val = r.committee := hri.committee
  have hkw : k' + 1 = tt.k.val ∧ nw = tt.w.val := by
    have hsz := hask.size S key ⟨nt, k' + 1, nw⟩ rfl
    rw [← hatt] at hsz
    simp only [asked, hkP, Option.elim, Prod.mk.injEq, byte_val] at hsz
    exact hsz
  have hcrew := quorum_of_spec (t := Task.batch S key ⟨nt, k' + 1, nw⟩) tt rec.committee none hk hs
    (SoundCarried.committeeHead_of_laid hG (by rw [hrr]; exact hlaid) hne) ⟨by simp [Task.receivers], rfl⟩
    (fun _ => by
      refine ⟨hkw.1.symm, ?_, ?_⟩
      · rw [← hkw.2]
        show min nw (S.sort (· ≤ ·)).length = ((S.sort (· ≤ ·)).take nw).toFinset.card
        rw [List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).sublist (List.take_sublist _ _)), List.length_take]
      · have hpk : tk.pack = some (byte tt.k, byte tt.w) := by rw [← hatt]; simp [asked, hkP]
        have hfr' := hfr
        unfold framedPacked at hfr'
        rw [hpk] at hfr'
        simp only [Bool.and_eq_true, Option.elim] at hfr'
        have hpq := hfr'.1.2.2
        unfold packsQ at hpq
        obtain ⟨-, -, htw, hwm⟩ := of_decide_eq_true hpq
        simp only [byte_val] at htw hwm
        have hT3 : committeeThreshold r.committee = G.threshold key.committee := by
          obtain ⟨h3, -, -⟩ := hlaid
          have e : r.committee[0]? = some (Fin.ofNat 256 (G.threshold key.committee)) := by
            have := congrArg (·[0]?) h3
            simpa [List.getElem?_take] using this
          have ht := ((hG.2 key.committee).2.2).resolve_left hne.ne_empty
          have hco := Linking.Keep.card_on hG key.committee
          unfold committeeThreshold
          rw [List.getD_eq_getElem?_getD, e]
          simp only [Option.getD_some, Fin.val_ofNat]
          exact Nat.mod_eq_of_lt (by omega)
        have e2 : nw = tt.w.val := hkw.2
        have hcard : ((S.sort (· ≤ ·)).take nw).toFinset.card = nw := by
          rw [List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).sublist (List.take_sublist _ _)), List.length_take]
          have e1 : (S.sort (· ≤ ·)).length = tk.parties.length := hS
          rw [e1]; omega
        show 2 * ((G.threshold key.committee - 1) / 2) + 1 ≤ ((S.sort (· ≤ ·)).take nw).toFinset.card
        rw [hcard]
        rw [hT3] at htw
        have ht := ((hG.2 key.committee).2.2).resolve_left hne.ne_empty
        obtain ⟨ht3, -, -⟩ := ht
        omega)
  have htries : tt.attempts.val = nt := by
    have e1 : (asked tt).attempts.val = tt.attempts.val := rfl
    rw [← e1, hatt]; exact hask.attempts
  refine ⟨fun r L v => ∃ r0, (∃ pr y, r0 = .Ok (prepDone pr) ∧ y.line = L ∧
      PreparedP (Task.batch S key ⟨nt, k' + 1, nw⟩) rec (.Ok pr) y v) ∧ r = SoundStart.mapRes r0, ?_, ?_, ?_⟩
  · rintro r L v ⟨r0, ⟨pr, y, rfl, -⟩, rfl⟩
    exact ⟨_, rfl⟩
  · rintro o L v ⟨r0, ⟨pr, y, rfl, -, hprep⟩, e⟩
    unfold PreparedP at hprep
    split at hprep
    · next p keep hv1 =>
      obtain ⟨ready', z, hr', htr, -, hrid, -, -, -, -, hRI, hrec, -⟩ := hprep
      cases hr'
      simp only [SoundStart.mapRes, Parts.doneQ, prepDone, core.result.Result.Ok.injEq] at e
      subst e
      obtain ⟨-, -, hcalled, -⟩ := savedIn_eq_some.1 hsaved
      refine ⟨p, keep, by rw [hv1]; rfl, by rw [hops]; exact SoundReady.readyAs_of Y ⟨keep, z, htr⟩ hRI.2.2.2, by rw [hops]; exact hrid,
        ?_, ⟨needDuty (Task.batch S key ⟨nt, k' + 1, nw⟩) tk j (.batch r b), by rw [hready]; exact hRI⟩⟩
      rw [hops]
      show List.ofFn (_root_.Rust.fixed 64 ready'.key_share.val) = parts.getD 5 []
      rw [hrec, ofFn_fixed 64 _ (by simp), hri.called, hcalled, hparts]
      simp [Asked.parts]
    · next m hv1 =>
      obtain ⟨y', hr', hym⟩ := hprep
      cases hr'
      simp only [SoundStart.mapRes, Parts.doneQ, prepDone, core.result.Result.Ok.injEq] at e
      subst e
      show poolView v.1 = .reshared _
      rw [hv1]; simp [poolView, hym]
  · intro past h hsp
    rw [SoundStarts.run_eq Y hdi]
    refine SoundStart.meets_mapRun_q ?_
    have hne2 : (G.members key.committee).Nonempty := hne
    obtain ⟨hsub, hSne, ht3, hK4a, hK32, hK4d⟩ := hok
    have hco : (G.members key.committee).card ≤ 128 := Linking.Keep.card_on hG key.committee
    have hold : (Task.batch S key ⟨nt, k' + 1, nw⟩ : MoulinMajority.Task G).partyList.length ≤ 128 := by
      rw [Task.partyList, Finset.length_sort]; exact (Finset.card_le_card hsub).trans hco
    have hu := SoundKey.usize_32
    have hnp : NewPoints (Task.batch S key ⟨nt, k' + 1, nw⟩ : MoulinMajority.Task G) := fun k hk => by simp [hnews] at hk
    have hsm : Small (Task.batch S key ⟨nt, k' + 1, nw⟩ : MoulinMajority.Task G) := by
      have h3 : (Task.batch S key ⟨nt, k' + 1, nw⟩ : MoulinMajority.Task G).f ≤ 128 := by
        show (G.threshold key.committee - 1) / 2 ≤ 128
        obtain ⟨-, h4, -⟩ := ((hG.2 key.committee).2.2).resolve_left hne2.ne_empty
        omega
      show ((Task.batch S key ⟨nt, k' + 1, nw⟩ : MoulinMajority.Task G).partyList ++ (Task.batch S key ⟨nt, k' + 1, nw⟩ : MoulinMajority.Task G).receiverList).length + 2 * (Task.batch S key ⟨nt, k' + 1, nw⟩ : MoulinMajority.Task G).f + 1 ≤ Usize.max
      rw [List.length_append, hnews]; simp only [List.length_nil]; omega
    have hok2 : (Task.batch S key ⟨nt, k' + 1, nw⟩ : MoulinMajority.Task G).Ok := ⟨hsub, hSne, ht3, hK4a, hK32, hK4d⟩
    have hpl1 : ∀ i ∈ (Task.batch S key ⟨nt, k' + 1, nw⟩ : MoulinMajority.Task G).partyList, 64 * G.point i ≤ r.keys.length := by
      intro i hi
      have hin : G.point i ∈ tk.parties := by rw [hask.parties]; exact List.mem_map_of_mem hi
      have h2 : G.point i ≤ committeeSize r.committee := (framedPacked_holds hfr (G.point i) hin).2
      rw [hrf.keys]; omega
    have hpair : ∀ i ∈ (Task.batch S key ⟨nt, k' + 1, nw⟩ : MoulinMajority.Task G).partyList, (r.pair (G.point i)).length = 64 := by
      intro i hi
      have := hpl1 i hi
      have h1 := (hG.1 i).1
      simp only [Saved.pair, List.length_take, List.length_drop]; omega
    have hseats : tt.parties.val.length < 2 ^ 20 := by
      have e : tt.parties.val.length = tk.parties.length := by
        rw [← hatt]; show _ = (nats tt.parties.val).length; simp [nats]
      rw [e]; have := hfit.parties.1; omega
    have hpre : PackedPre (X := Y) (Line.start past (some h)) tt rec ⟨BitVec.ofNat _ place⟩
        (needDuty (Task.batch S key ⟨nt, k' + 1, nw⟩) tk j (.batch r b)) S key ⟨nt, k' + 1, nw⟩ j parts :=
      { hhost := rfl, hshort := hsp
        hnt := fun f hf _ => by
          have e : (packedH j S key ⟨nt, k' + 1, nw⟩ parts (needDuty (Task.batch S key ⟨nt, k' + 1, nw⟩) tk j (.batch r b))).l.fields =
              [.nonces, .octets ((Task.batch S key ⟨nt, k' + 1, nw⟩ : MoulinMajority.Task G).rounders.sort (· ≤ ·))] := rfl
          rw [e] at hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl <;> rfl
        htt := htries, hkind := hkP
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
        ok' := ⟨hG, hok2, by simp [Task.slots]⟩, hnp := hnp, laws := hlaws, hi := hjS
        hkeysOld := fun i hi => hpair i (List.mem_of_mem_erase hi)
        hw := hw
        hpk0 := by have := hri.key; rw [hrho, hT, ← hky] at this; exact this
        hshare0 := Check.holdsP_tab.1 hri.share
        hsq0 := Check.holdsQ_tab.1 hri.shareQ
        hrid := fun c ns hc hl _ => by rw [hparts, ← hatt]; exact task_sid_flatten tt hseats c hc hl
        hfits := ⟨hG, hok2, hnp, hsm⟩
        hkl := fun i hi => by rw [← bytes_length, hri.keys]; exact hpl1 i hi
        hnews := hnews }
    have hm := runOn_packed_meets (X := Y) (Line.start past (some h)) tt _ rec (hcrew) (by rw [hpu]; exact hpl)
      hri (fun _ => rfl) hpre
    unfold packedH at hm
    rw [show batchRunK Y.K (needDuty (Task.batch S key ⟨nt, k' + 1, nw⟩) tk j (.batch r b)) key =
      startRun Y.K _ (batchRestK Y.K _ key) from batchRunK_eq _ _ _, startRun_keys] at hm
    exact hm
end SoundStarts
end Refine.MoulinMajorityFull
