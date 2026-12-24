import Refine.MoulinMajorityFull.Proof.ClaimKeeps
import Refine.MoulinMajorityFull.Proof.PartySoundKey
import Refine.MoulinMajorityFull.Proof.PartySoundStart
import Refine.MoulinMajorityFull.Proof.PartySoundStarts
open Common Refine.MoulinMajorityFull.SoundCarried Refine.MoulinMajorityFull.SoundKey MoulinMajority
open _root_.Rust moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Classical
namespace SoundStarts
variable {D B : Type}

theorem needOf_join {X : Tables} {q : PartyQ D B ApprovalsQ} {tk : Asked} {new : Bool} {jq : JoinQ}
    (h : q.needOf X tk new = some (.join jq)) : tk.kind.val = 3 ∧ new = true ∧ q.approvals.joined tk = some jq := by
  unfold PartyQ.needOf at h
  split at h
  · cases h
  · simp [Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  · simp [Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  · next _ hk =>
    obtain ⟨j', hj, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    exact ⟨hk, rfl, hj⟩
  · cases h

theorem joined_mem {a : ApprovalsQ} {tk : Asked} {jq : JoinQ} (h : a.joined tk = some jq) : ∃ p n, a.new p = some (jq, n) := by
  unfold ApprovalsQ.joined at h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨p, e.2, by rw [he]⟩

theorem starts_join (hw : System.Platform.numBits = 64) (Y : MoulinMajority.Rust.Ext) (pq : QParts batch.Ready Signing) {G : Setup} {ws : Wires G} {j : Party G}
    {parts : List Bytes} {t : MoulinMajority.Task G} {keys : Party G → ℕ} {q : PartyQ (DutyQ batch.Ready Signing) batch.Ready ApprovalsQ}
    {rd : AdmitReads} {tk : Asked} {new : Bool} {place : ℕ} {jq : JoinQ} {dd : Bytes}
    (hG : G.Ok) (hgap : Gapless G) (hkem : ∀ y, Y.valid y = decide (Y.K.key y))
    (hct : ∀ y : Bytes, y.length = 1568 → Y.K.ct y) (henc : ∀ key c, (Y.K.enc key c).1.length = 1568)
    (htake : q.approvals.Take Y.toTables) (htk : taskIn dd = some tk) (hadm : q.admit rd Y.toTables tk new = some (place, .join jq, true))
    (hts : testsOf Y.toTables ws j dd = some (parts, t, keys)) (hok : t.Ok) (hpl : (t.partyList ++ t.receiverList)[place]? = some j)
    (hws : ∀ x ∈ ws.committees, x.2.2 = Y.toTables.hashed "cohort" [x.2.1] ∧ Laid G x.1 x.2.1)
    (hapart : ∀ x ∈ ws.committees, ∀ x' ∈ ws.committees, x.2.2 = x'.2.2 → x = x')
    (hrecs : ∀ e ∈ ws.stored, e.2.1.length = 64)
    (hjw : (∃ x ∈ ws.committees, x.2.1 = jq.new ∧ tk.new = some x.2.2) ∧ (∃ x ∈ ws.committees, x.2.2 = tk.committee ∧ x.2.1 = jq.old) ∧
      ∀ e ∈ ws.stored, e.2.1 = tk.keyShare.getD [] → (∃ x ∈ ws.committees, x.2.2 = tk.committee ∧ x.1 = e.2.2.1.committee) →
        jq.key = List.ofFn e.2.2.1.rho ++ packT e.2.2.1.t) :
    StartMeets pq Y.toTables (Parts.run Y (dutyOf dd place (.join jq))) (needDuty t tk j (.join jq)) t j parts := by
  obtain ⟨hn, x, hx, hplace, -, hpass⟩ := admit_parts hadm
  obtain ⟨hk3, rfl, hjoined⟩ := needOf_join hn
  simp only [PartyQ.partyFits, Option.map_eq_some_iff] at hx
  obtain ⟨sidx, hsi, rfl⟩ := hx
  obtain ⟨hroster, -⟩ := passes_committee hpass
  obtain ⟨a, ha, hparts, hask, hback⟩ := asked_of_testsOf hG (sized_of (fun x hx => (hws x hx).1) hrecs) hts
  rw [htk] at ha
  cases ha
  cases t with
  | keygen ρ => exact absurd hk3 (by rw [show tk.kind = 1 from hask.kind]; decide)
  | batch S key n => exact absurd hk3 (by rw [hask.kind.1]; split <;> decide)
  | reshare S key ρ =>
  obtain ⟨p, n0, hpn⟩ := joined_mem hjoined
  have hfo := (htake.2 p (jq, n0) hpn).1
  have hfn := (htake.2 p (jq, n0) hpn).2
  obtain ⟨tt, htt, hatt⟩ := task_exists hw htk
  have hlt := place_lt hG hpl hask.within
  have hpu : (⟨BitVec.ofNat _ place⟩ : Usize).val = place := by
    show (BitVec.ofNat _ place).toNat = place
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by simp [hw]; omega)
  have hS : (Task.reshare S key ρ : MoulinMajority.Task G).partyList.length = tk.parties.length := by
    rw [hask.parties, partyPoints, List.length_map]; rfl
  have hpl' : place = tk.parties.length + sidx - 1 := by
    simp only [placeIn, if_true, Option.some.injEq] at hplace; omega
  have hs1 := partyOf_pos hsi
  have hjn : j ∈ (Task.reshare S key ρ : MoulinMajority.Task G).receivers := by
    rw [List.getElem?_append_right (by omega)] at hpl
    have := List.mem_of_getElem? hpl
    simpa [Task.receiverList] using this
  have hok0 := hok
  obtain ⟨hsub, hne, -, hρ, -, hne'⟩ := hok
  have hjS : j ∉ S := fun hjS => hρ (by
    have e1 : G.committee j = key.committee := by
      have := hsub hjS; simp only [Setup.members, Task.committee] at this; exact (Finset.mem_filter.1 this).2
    have e2 : G.committee j = ρ := by simpa [Task.receivers, Setup.members] using hjn
    rw [← e1, e2])
  obtain ⟨⟨xn, hxn, hxn1, hxn2⟩, hjold, hjkey⟩ := hjw
  have hnewhome : homeIn ws (xn.2.2) = some ρ := by
    have := hask.kind.2.2; rw [hxn2] at this; exact this
  have hlaidNew : Laid G ρ jq.new := by
    obtain ⟨x', hf, e1⟩ := Option.map_eq_some_iff.1 hnewhome
    have hx' : x' ∈ ws.committees := List.mem_of_find?_eq_some hf
    have e : x'.2.2 = xn.2.2 := by simpa using List.find?_some hf
    have := hapart xn hxn x' hx' e.symm
    subst this; rw [← e1, ← hxn1]; exact (hws xn hxn).2
  obtain ⟨xo, hfo', e1⟩ := Option.map_eq_some_iff.1 hask.committee
  have hxo : xo ∈ ws.committees := List.mem_of_find?_eq_some hfo'
  have exo : xo.2.2 = tk.committee := by simpa using List.find?_some hfo'
  obtain ⟨xo', hxo', hxo1, hxo2⟩ := hjold
  have := hapart xo hxo xo' hxo' (exo.trans hxo1.symm)
  subst this
  have hlaidOld : Laid G key.committee jq.old := by rw [← hxo2]; have := (hws xo hxo).2; rw [e1] at this; exact this
  obtain ⟨y, hy, hky, -⟩ := hback
  obtain ⟨hyr, hyn, hyh⟩ := heldBy_facts hy
  have hjk : jq.key = List.ofFn key.rho ++ packT key.t := by
    rw [hky]; exact hjkey y hyr hyn ⟨xo, hxo, exo, by rw [e1, hyh]; rfl⟩
  obtain ⟨k, hkey⟩ := SoundKey.key_exists Y.toTables key.rho key.t
  let j' : resharing.approval.Joining := ⟨committeeOf jq.old hfo.1, committeeOf jq.new hfn.1, ⟨k⟩⟩
  have hj' : JoinIs Y.toTables j' jq :=
    ⟨⟨committeeOf_val _ hfo.1, hfo.1⟩, ⟨committeeOf_val _ hfn.1, hfn.1⟩, ⟨key.rho, key.t, hkey, hjk.symm⟩⟩
  have hdi : Parts.DutyIs Y (dutyOf dd place (.join jq)) (.Join tt ⟨BitVec.ofNat _ place⟩ j') := ⟨htt, hpu, hj'⟩
  have hk : tt.kind = kindOf (Task.reshare S key ρ : MoulinMajority.Task G) := by
    have e : kindNo tt.kind = 3 := by rw [show kindNo tt.kind = (asked tt).kind from rfl, hatt]; exact hask.kind.1
    show tt.kind = .Resharing
    cases h : tt.kind <;> rw [h] at e <;> first | rfl | exact absurd e (by decide)
  have hs : tt.parties.val.map (·.val) = (Task.reshare S key ρ : MoulinMajority.Task G).partyList.map G.point := by
    show (asked tt).parties = _
    rw [hatt, hask.parties]; rfl
  have hvo : bytes j'.old.val = jq.old := hj'.old.1
  have hvn : bytes j'.new.val = jq.new := hj'.new.1
  have hcrew := quorum_of_spec (t := Task.reshare S key ρ) tt j'.old (some j'.new) hk hs
    (committeeHead_of_laid hG (by rw [hvo]; exact hlaidOld) (hne.mono hsub))
    (committeeHead_card hG (by rw [hvn]; exact hlaidNew) hne')
  have hjd : JoinDuty (Here.begin j (.reshare S key ρ) parts) tt j' (needDuty (Task.reshare S key ρ) tk j (.join jq)) :=
    { oldFits := by rw [hvo]; exact hfo.1
      newFits := by rw [hvn]; exact hfn.1
      hostsOld := fun i hi => by
        have hi' : i ∈ S := hi
        show (if i ∈ S then hostAt jq.old (G.point i - 1) else hostAt jq.new (G.point i - 1)) = hostOf _ i
        rw [if_pos hi', hvo]; rfl
      hostsNew := fun i hi => by
        have hiS : i ∉ S := fun hiS => hρ (by
          have a1 : G.committee i = key.committee := by
            have := hsub hiS; simp only [Setup.members, Task.committee] at this; exact (Finset.mem_filter.1 this).2
          have a2 : G.committee i = ρ := by
            have hi' : i ∈ G.members ρ := hi
            simp only [Setup.members] at hi'; exact (Finset.mem_filter.1 hi').2
          rw [← a1, a2])
        show (if i ∈ S then hostAt jq.old (G.point i - 1) else hostAt jq.new (G.point i - 1)) = hostOf _ i
        rw [if_neg hiS, hvn]; rfl
      committee := hvn.symm
      point := rfl
      origin := by rw [hatt]; rfl
      share := rfl
      keys := rfl }
  refine ⟨fun r L b => ∃ r0, (∃ b', r0 = .Ok (.Key b') ∧ b.1 = .done (bytes b'.val)) ∧ r = SoundStart.mapRes r0, ?_, ?_, ?_⟩
  · rintro r L b ⟨r0, ⟨b', rfl, -⟩, rfl⟩
    exact ⟨_, rfl⟩
  · rintro o L b ⟨r0, ⟨b', rfl, hb⟩, e⟩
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
    have hnN : committeeSize jq.new = (G.members ρ).card := by
      have := committeeN_of_head (committeeHead_card hG (v := committeeOf jq.new hfn.1)
        (by rw [committeeOf_val]; exact hlaidNew) hne')
      rwa [committeeOf_val] at this
    have hoN : committeeSize jq.old = (G.members key.committee).card := by
      have := committeeN_of_head (committeeHead_card hG (v := committeeOf jq.old hfo.1)
        (by rw [committeeOf_val]; exact hlaidOld) (hne.mono hsub))
      rwa [committeeOf_val] at this
    have hhj : G.committee j = ρ := by simpa [Task.receivers, Setup.members] using hjn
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
    have hok' : (Task.reshare S key ρ : MoulinMajority.Task G).Ok := hok0
    have hpre : JoinPre (Line.start past (some h)) tt j' S key ρ j parts :=
      { ok := hG, h64 := hw, hnew := Finset.nonempty_iff_ne_empty.1 hne', htok := hok', hnp := hnp, hs := hsm,
        hf := ⟨hG, hok', hnp, hsm⟩, hkem := hkem, hct := hct, hout := rfl, hhostl := rfl, hshort := hsp, henc := henc,
        hbig := by
          rw [allParties, List.length_append, Task.partyList, Finset.length_sort, hnews, Finset.length_sort]
          have := (Finset.card_le_card hsub).trans hco; omega
        hshow := by simp [Here.begin]
        hparts := by rw [hatt, hparts]
        hseats := hseats
        hro := fun i hi => by
          rw [committeeOf_val, hoN]
          have hh : G.committee i = key.committee := by
            have := hsub hi; simp only [Setup.members, Task.committee] at this; exact (Finset.mem_filter.1 this).2
          have := hgap i; rwa [hh] at this
        hrn := fun i hi => by
          rw [committeeOf_val, hnN]
          have hh : G.committee i = ρ := by simpa [Task.receivers, Setup.members] using hi
          have := hgap i; rwa [hh] at this
        hkey := hkey
        hgap := hgap
        hNn := by rw [committeeOf_val, hnN, hnews, Finset.length_sort]
        hon := fun i hi => by rw [hhj] at hi; rw [hnews]; exact (Finset.mem_sort _).2 hi
        hcount := by rw [hhj, hnews, Finset.length_sort] }
    exact runOn_join_meets (X := Y) (homeIn ws) (Line.start past (some h)) tt _ j' (hcrew (fun h => (h rfl).elim)) (by rw [hpu]; exact hpl)
      (by rw [hatt]; exact hask) hjS hjd hpre
end SoundStarts
end Refine.MoulinMajorityFull
