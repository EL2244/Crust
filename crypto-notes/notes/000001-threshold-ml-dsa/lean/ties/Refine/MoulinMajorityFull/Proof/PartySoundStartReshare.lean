import Refine.MoulinMajorityFull.Proof.PartySoundStartBatch
open Common Refine.MoulinMajorityFull.SoundCarried Refine.MoulinMajorityFull.SoundKey MoulinMajority
open _root_.Rust moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Classical
namespace SoundStarts

theorem starts_reshare (hw : System.Platform.numBits = 64) (Y : MoulinMajority.Rust.Ext) (pq : QParts batch.Ready Signing) {G : Setup} {ws : Wires G} {j : Party G}
    {parts : List Bytes} {t : MoulinMajority.Task G} {keys : Party G → ℕ} {q : PartyQ (DutyQ batch.Ready Signing) batch.Ready ApprovalsQ}
    {rd : AdmitReads} {tk : Asked} {new : Bool} {place : ℕ} {r : Saved} {b nr dd : Bytes}
    (hG : G.Ok) (hgap : Gapless G) (hkem : ∀ y, Y.valid y = decide (Y.K.key y))
    (hct : ∀ y : Bytes, y.length = 1568 → Y.K.ct y) (henc : ∀ key c, (Y.K.enc key c).1.length = 1568)
    (htake : q.approvals.Take Y.toTables) (htk : taskIn dd = some tk)
    (hadm : q.admit rd Y.toTables tk new = some (place, .reshare r b nr, true))
    (hts : testsOf Y.toTables ws j dd = some (parts, t, keys)) (hok : t.Ok) (hpl : (t.partyList ++ t.receiverList)[place]? = some j)
    (hws : ∀ x ∈ ws.committees, x.2.2 = Y.toTables.hashed "cohort" [x.2.1] ∧ Laid G x.1 x.2.1)
    (hapart : ∀ x ∈ ws.committees, ∀ x' ∈ ws.committees, x.2.2 = x'.2.2 → x = x')
    (hrecs : ∀ e ∈ ws.stored, e.2.1.length = 64)
    (hrec3 : ∀ e ∈ ws.stored, e.2.1 = tk.keyShare.getD [] → e.1 = j →
      r.rho = e.2.2.1.rho ∧ r.t = e.2.2.1.t ∧ (∃ x ∈ ws.committees, x.1 = e.2.2.1.committee ∧ x.2.1 = r.committee) ∧
        r.party = G.point j ∧ savedIn Y.toTables (tk.keyShare.getD []) b = some r)
    (hnew : ∃ x ∈ ws.committees, x.2.1 = nr ∧ tk.new = some x.2.2) :
    StartMeets pq Y.toTables (Parts.run Y (dutyOf dd place (.reshare r b nr))) (needDuty t tk j (.reshare r b nr)) t j parts := by
  obtain ⟨hn, x, hx, hplace, -, -⟩ := admit_parts hadm
  obtain ⟨hk3, rfl, hhand⟩ := needOf_reshare hn
  simp only [PartyQ.partyFits, Option.some.injEq] at hx
  subst hx
  obtain ⟨a, ha, hparts, hask, hback⟩ := asked_of_testsOf hG (sized_of (fun x hx => (hws x hx).1) hrecs) hts
  rw [htk] at ha
  cases ha
  cases t with
  | keygen ρ => exact absurd hk3 (by rw [show tk.kind = 1 from hask.kind]; decide)
  | batch S key n => exact absurd hk3 (by rw [hask.kind.1]; split_ifs <;> decide)
  | reshare S key ρ =>
  have hS : (Task.reshare S key ρ : MoulinMajority.Task G).partyList.length = tk.parties.length := by
    rw [hask.parties, partyPoints, List.length_map]; rfl
  have hlt0 : place < tk.parties.length := by
    simp only [placeIn, Bool.false_eq_true, if_false] at hplace
    exact (List.findIdx?_eq_some_iff_findIdx_eq.1 hplace).1
  have hjS : j ∈ S := by
    rw [List.getElem?_append_left (by omega)] at hpl
    have := List.mem_of_getElem? hpl
    simpa [Task.partyList, Task.parties] using this
  have hok0 := hok
  obtain ⟨hsub, hne, -, hρ, -, hne'⟩ := hok
  obtain ⟨y, hy, hky, -⟩ := hback
  obtain ⟨hyr, hyn, hyh⟩ := heldBy_facts hy
  have hyj : y.1 = j := by
    have := List.find?_some hy
    simp only [decide_eq_true_eq] at this
    exact this.2.2 hjS
  obtain ⟨hrho, hT, ⟨xr, hxr, hxr1, hxr2⟩, hseat, hsaved⟩ := hrec3 y hyr hyn hyj
  obtain ⟨hrf, -, -, -⟩ := savedIn_eq_some.1 hsaved
  obtain ⟨rec, hro, hri⟩ := keyShare_exists Y hsaved
  obtain ⟨p, n0, hpn⟩ := resharedTo_mem hhand
  have hnf := htake.1 p (nr, n0) hpn
  obtain ⟨tt, htt, hatt⟩ := task_exists hw htk
  have hlt := place_lt hG hpl (by exact hsub)
  have hpu : (⟨BitVec.ofNat _ place⟩ : Usize).val = place := by
    show (BitVec.ofNat _ place).toNat = place
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by simp [hw]; omega)
  have hdi : Parts.DutyIs Y (dutyOf dd place (.reshare r b nr))
      (.Reshare tt ⟨BitVec.ofNat _ place⟩ rec (committeeOf nr hnf.1)) := ⟨htt, hpu, hro, committeeOf_val _ _⟩
  have hlaid : Laid G key.committee r.committee := by rw [← hxr2, ← hyh, ← hxr1]; exact (hws xr hxr).2
  obtain ⟨xn, hxn, hxn1, hxn2⟩ := hnew
  have hnewhome : homeIn ws (xn.2.2) = some ρ := by
    have := hask.kind.2.2; rw [hxn2] at this; exact this
  have hlaidNew : Laid G ρ nr := by
    obtain ⟨x', hf, e1⟩ := Option.map_eq_some_iff.1 hnewhome
    have hx' : x' ∈ ws.committees := List.mem_of_find?_eq_some hf
    have e : x'.2.2 = xn.2.2 := by simpa using List.find?_some hf
    have := hapart xn hxn x' hx' e.symm
    subst this; rw [← e1, ← hxn1]; exact (hws xn hxn).2
  have hhome : G.committee j = key.committee := by
    have := hsub hjS; simp only [Setup.members, Task.committee] at this; exact (Finset.mem_filter.1 this).2
  have hk : tt.kind = kindOf (Task.reshare S key ρ : MoulinMajority.Task G) := by
    have e : kindNo tt.kind = 3 := by rw [show kindNo tt.kind = (asked tt).kind from rfl, hatt]; exact hask.kind.1
    show tt.kind = .Resharing
    cases h : tt.kind <;> rw [h] at e <;> first | rfl | exact absurd e (by decide)
  have hs : tt.parties.val.map (·.val) = (Task.reshare S key ρ : MoulinMajority.Task G).partyList.map G.point := by
    show (asked tt).parties = _
    rw [hatt, hask.parties]; rfl
  have hrr : bytes rec.committee.val = r.committee := hri.committee
  have hnrv : bytes (committeeOf nr hnf.1).val = nr := committeeOf_val _ _
  have hheadOld := committeeHead_card hG (v := rec.committee) (by rw [hrr]; exact hlaid) (hne.mono hsub)
  have hcrew := quorum_of_spec (t := Task.reshare S key ρ) tt rec.committee (some (committeeOf nr hnf.1)) hk hs
    ⟨_, hheadOld⟩ (committeeHead_card hG (by rw [hnrv]; exact hlaidNew) hne')
  have hdisj : ∀ i, i ∈ G.members ρ → i ∉ S := fun i hi hiS => hρ (by
    have a1 : G.committee i = key.committee := by
      have := hsub hiS; simp only [Setup.members, Task.committee] at this; exact (Finset.mem_filter.1 this).2
    have a2 : G.committee i = ρ := by simp only [Setup.members] at hi; exact (Finset.mem_filter.1 hi).2
    rw [← a1, a2])
  have hhd : ReshareDuty (Here.begin j (.reshare S key ρ) parts) rec (committeeOf nr hnf.1) r
      (needDuty (Task.reshare S key ρ) tk j (.reshare r b nr)) :=
    { keyShare := hri
      party := hseat
      held := fun i hi _ => by
        have hi' : i ∈ S := hi
        show r.pair (G.point i) = if i ∈ S then r.pair (G.point i) else []
        rw [if_pos hi']
      share := rfl
      oldFits := by rw [hrr]; exact hrf.committee
      newFits := by rw [hnrv]; exact hnf.1
      hostsOld := fun i hi => by
        have hi' : i ∈ S := hi
        show (if i ∈ S then hostAt r.committee (G.point i - 1) else hostAt nr (G.point i - 1)) = hostOf _ i
        rw [if_pos hi', hrr]; rfl
      hostsNew := fun i hi => by
        have hi' : i ∈ G.members ρ := hi
        show (if i ∈ S then hostAt r.committee (G.point i - 1) else hostAt nr (G.point i - 1)) = hostOf _ i
        rw [if_neg (hdisj i hi'), hnrv]; rfl }
  refine ⟨fun r L v => ∃ r0, (∃ b', r0 = .Ok (.Reshared b') ∧ v.1 = .last (bytes b'.val)) ∧ r = SoundStart.mapRes r0, ?_, ?_, ?_⟩
  · rintro r L v ⟨r0, ⟨b', rfl, -⟩, rfl⟩
    exact ⟨_, rfl⟩
  · rintro o L v ⟨r0, ⟨b', rfl, hb⟩, e⟩
    simp only [SoundStart.mapRes, Parts.doneQ, core.result.Result.Ok.injEq] at e
    subst e
    show _ = _
    rw [hb]; rfl
  · intro past h hsp
    rw [SoundStarts.run_eq Y hdi, show startRun Y.K _ (reshareRest Y.K _ key ρ) = reshareRun Y.K _ key ρ from
      (reshareRun_eq _ _ _ _).symm]
    refine SoundStart.meets_mapRun_q ?_
    have hseats : tt.parties.val.length < 2 ^ 20 := by
      have hf := (taskIn_eq_some.1 htk).1
      have e : tt.parties.val.length = tk.parties.length := by
        rw [← hatt]; show _ = (nats tt.parties.val).length; simp [nats]
      rw [e]; have := hf.parties.1; omega
    have hcn : (G.members ρ).card ≤ 128 := Linking.Keep.card_on hG ρ
    have hco : (G.members key.committee).card ≤ 128 := Linking.Keep.card_on hG key.committee
    have hnews : (Task.reshare S key ρ : MoulinMajority.Task G).receiverList = (G.members ρ).sort (· ≤ ·) := rfl
    have hnN : committeeSize nr = (G.members ρ).card := by
      have := committeeN_of_head (committeeHead_card hG (v := committeeOf nr hnf.1)
        (by rw [committeeOf_val]; exact hlaidNew) hne')
      rwa [committeeOf_val] at this
    have hoN : committeeSize r.committee = (G.members key.committee).card := by rw [← hrr]; exact committeeN_of_head hheadOld
    have hnp : NewPoints (Task.reshare S key ρ : MoulinMajority.Task G) := fun k hk => by
      have := points_seq hG hgap ρ k (by rw [← hnews]; exact hk)
      simpa [hnews] using this
    have hsm : Small (Task.reshare S key ρ : MoulinMajority.Task G) := by
      have h1 : (Task.reshare S key ρ : MoulinMajority.Task G).partyList.length ≤ 128 := by
        rw [Task.partyList, Finset.length_sort]; exact (Finset.card_le_card hsub).trans hco
      have h2 : (Task.reshare S key ρ : MoulinMajority.Task G).receiverList.length ≤ 128 := by rw [hnews, Finset.length_sort]; exact hcn
      have h3 : (Task.reshare S key ρ : MoulinMajority.Task G).f ≤ 128 := by
        show (G.threshold key.committee - 1) / 2 ≤ 128
        have := ((hG.2 key.committee).2.2).resolve_left (hne.mono hsub).ne_empty
        have hm : Moulin.Proof.Up.most (G.params key.committee) ≤ 128 := by cases G.params key.committee <;> decide
        omega
      have := SoundKey.usize_32
      show ((Task.reshare S key ρ : MoulinMajority.Task G).partyList ++ (Task.reshare S key ρ : MoulinMajority.Task G).receiverList).length +
        2 * (Task.reshare S key ρ : MoulinMajority.Task G).f + 1 ≤ Usize.max
      rw [List.length_append]; omega
    have hlaidNewLen := hlaidNew
    have hpre : ResharePre (Line.start past (some h)) tt rec (committeeOf nr hnf.1) r
        (needDuty (Task.reshare S key ρ) tk j (.reshare r b nr)) S key ρ j parts :=
      { ok := hG, h64 := hw, hnew := Finset.nonempty_iff_ne_empty.1 hne', htok := hok0, hnp := hnp, hs := hsm,
        hf := ⟨hG, hok0, hnp, hsm⟩, hkem := hkem, hct := hct, hout := rfl, hhostl := rfl, hshort := hsp, henc := henc,
        hbig := by
          rw [allParties, List.length_append, Task.partyList, Finset.length_sort, hnews, Finset.length_sort]
          have := (Finset.card_le_card hsub).trans hco; omega
        hshow := by simp [Here.begin]
        hparts := by rw [hatt, hparts]
        hseats := hseats
        hro := fun i hi => by
          rw [hrr, hoN]
          have hh : G.committee i = key.committee := by
            have := hsub hi; simp only [Setup.members, Task.committee] at this; exact (Finset.mem_filter.1 this).2
          have := hgap i; rwa [hh] at this
        hrn := fun i hi => by
          rw [hnrv, hnN]
          have hh : G.committee i = ρ := by simpa [Task.receivers, Setup.members] using hi
          have := hgap i; rwa [hh] at this
        hnh := fun nv hnv => by
          have e1 : (asked tt).new = some (bytes nv.val) := by simp [asked, hnv]
          rw [hatt, hxn2] at e1
          have e2 : xn.2.2 = bytes nv.val := Option.some.inj e1
          rw [← e2, hnrv, ← hxn1]; exact (hws xn hxn).1
        hrt := by
          rw [hnrv]
          obtain ⟨h3, -, -⟩ := hlaidNewLen
          have ht := ((hG.2 ρ).2.2).resolve_left hne'.ne_empty
          have hm : Moulin.Proof.Up.most (G.params ρ) ≤ 128 := by cases G.params ρ <;> decide
          have e : nr[0]? = some (Fin.ofNat 256 (G.threshold ρ)) := by
            have := congrArg (·[0]?) h3
            simpa [List.getElem?_take] using this
          unfold committeeThreshold
          rw [List.getD_eq_getElem?_getD, e]
          simp only [Option.getD_some, Fin.val_ofNat]
          exact Nat.mod_eq_of_lt (by omega)
        hdn := fun i hi => by
          have hi' : i ∉ S := hi
          show (if i ∈ S then r.pair (G.point i) else []) = []
          rw [if_neg hi']
        hfit := hrf
        hpt := fun i hi => by
          rw [hoN]
          have hh : G.committee i = key.committee := by
            have := hsub hi; simp only [Setup.members, Task.committee] at this; exact (Finset.mem_filter.1 this).2
          have := hgap i; rwa [hh] at this
        hp1 := fun i => (hG.1 i).1 }
    exact runOn_reshare_meets (X := Y) (homeIn ws) (Line.start past (some h)) tt _ rec _ (hcrew fun h0 => (h0 rfl).elim) (by rw [hpu]; exact hpl)
      (by rw [hatt]; exact hask) hjS hhd hpre
end SoundStarts
end Refine.MoulinMajorityFull
