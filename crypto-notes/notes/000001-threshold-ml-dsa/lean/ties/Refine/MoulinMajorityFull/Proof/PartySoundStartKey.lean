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

theorem starts_key (hw : System.Platform.numBits = 64) (Y : MoulinMajority.Rust.Ext) (pq : QParts batch.Ready Signing) {G : Setup} {ws : Wires G} {j : Party G}
    {parts : List Bytes} {t : MoulinMajority.Task G} {keys : Party G → ℕ} {q : PartyQ (DutyQ batch.Ready Signing) batch.Ready ApprovalsQ}
    {rd : AdmitReads} {tk : Asked} {new : Bool} {place : ℕ} {roster dd : Bytes}
    (hG : G.Ok) (hfit : Words.committeeTakes Y.toTables q.committee) (htk : taskIn dd = some tk)
    (hadm : q.admit rd Y.toTables tk new = some (place, .key roster, true))
    (hts : testsOf Y.toTables ws j dd = some (parts, t, keys)) (hpl : (t.partyList ++ t.receiverList)[place]? = some j)
    (hws : ∀ x ∈ ws.committees, x.2.2 = Y.toTables.hashed "cohort" [x.2.1] ∧ Laid G x.1 x.2.1)
    (hapart : ∀ x ∈ ws.committees, ∀ x' ∈ ws.committees, x.2.2 = x'.2.2 → x = x')
    (hrecs : ∀ e ∈ ws.stored, e.2.1.length = 64) (hmine : ∃ x ∈ ws.committees, x.2.1 = q.committee)
    (hkem : ∀ y, Y.valid y = decide (Y.K.key y)) (hct : ∀ y : Bytes, y.length = 1568 → Y.K.ct y)
    (henc : ∀ key c, (Y.K.enc key c).1.length = 1568) (hok : t.Ok) (hgap : Gapless G) (hlaws : ring.HeldLaws Y) :
    StartMeets pq Y.toTables (Parts.run Y (dutyOf dd place (.key roster))) (needDuty t tk j (.key roster)) t j parts := by
  obtain ⟨hn, x, hx, hplace, -, hpass⟩ := admit_parts hadm
  obtain ⟨rfl, hk1, rfl⟩ := needOf_key hn
  simp only [PartyQ.partyFits, Option.map_eq_some_iff] at hx
  obtain ⟨sidx, -, rfl⟩ := hx
  obtain ⟨hroster, -⟩ := passes_committee hpass
  obtain ⟨a, ha, hparts, hask, -⟩ := asked_of_testsOf hG (sized_of (fun x hx => (hws x hx).1) hrecs) hts
  rw [htk] at ha
  cases ha
  cases t with
  | batch S key n => exact absurd hk1 (by rw [hask.kind.1]; split <;> decide)
  | reshare S key ρ => exact absurd hk1 (by rw [hask.kind.1]; decide)
  | keygen ρ =>
  obtain ⟨tt, htt, hatt⟩ := task_exists hw htk
  have hlt := place_lt hG hpl hask.within
  have hpu : (⟨BitVec.ofNat _ place⟩ : Usize).val = place := by
    show (BitVec.ofNat _ place).toNat = place
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by simp [hw]; omega)
  have hfits := hfit.1
  have hdi : Parts.DutyIs Y (dutyOf dd place (.key q.committee)) (.Key tt ⟨BitVec.ofNat _ place⟩ (committeeOf q.committee hfits)) :=
    ⟨htt, hpu, committeeOf_val _ _⟩
  have hhome : homeIn ws (Y.toTables.hashed "cohort" [q.committee]) = some ρ := by rw [← hroster]; exact hask.committee
  have hlaid := laid_mine hws hapart hmine hhome
  have hne : (G.members ρ).Nonempty := by
    have h1 := (List.getElem?_eq_some_iff.1 hpl).1
    rw [List.length_append, Task.partyList, Finset.length_sort] at h1
    have : (Task.keygen (G := G) ρ).receiverList.length = 0 := by simp [Task.receiverList, Task.receivers]
    rw [this] at h1
    exact Finset.card_pos.1 (by simp only [Task.parties] at h1; omega)
  have hk : tt.kind = kindOf (Task.keygen (G := G) ρ) := by
    have e : kindNo tt.kind = 1 := by rw [show kindNo tt.kind = (asked tt).kind from rfl, hatt]; exact hask.kind
    show tt.kind = .KeyGeneration
    cases h : tt.kind <;> rw [h] at e <;> first | rfl | exact absurd e (by decide)
  have hs : tt.parties.val.map (·.val) = (Task.keygen (G := G) ρ).partyList.map G.point := by
    show (asked tt).parties = _
    rw [hatt, hask.parties]; rfl
  have hcrew := quorum_of_spec (t := Task.keygen (G := G) ρ) tt (committeeOf q.committee hfits) none hk hs
    (committeeHead_of_laid hG (v := committeeOf q.committee hfits) (by rw [committeeOf_val]; exact hlaid) hne)
    ⟨by simp [Task.receivers], rfl⟩ (fun h => (h rfl).elim)
  refine ⟨fun r L b => ∃ r0, (∃ b', r0 = .Ok (.Key b') ∧ b.1 = .done (bytes b'.val)) ∧ r = SoundStart.mapRes r0, ?_, ?_, ?_⟩
  · rintro r L b ⟨r0, ⟨b', rfl, -⟩, rfl⟩
    exact ⟨_, rfl⟩
  · rintro o L b ⟨r0, ⟨b', rfl, hb⟩, e⟩
    simp only [SoundStart.mapRes, Parts.doneQ, core.result.Result.Ok.injEq] at e
    subst e
    show _ = _
    rw [hb]; rfl
  · intro past h hsp
    rw [SoundStarts.run_eq Y hdi, show startRun Y.K _ (keyRest Y.K _) = keyRun Y.K _ from (keyRun_eq _ _).symm]
    refine SoundStart.meets_mapRun_q ?_
    have hseats : tt.parties.val.length < 2 ^ 20 := by
      have hf := (taskIn_eq_some.1 htk).1
      have e : tt.parties.val.length = tk.parties.length := by
        rw [← hatt]; show _ = (nats tt.parties.val).length; simp [nats]
      rw [e]; have := hf.parties.1; omega
    have hjo : j ∈ (Task.keygen (G := G) ρ).parties := by
      have := List.mem_of_getElem? hpl
      simp only [Task.receiverList, Task.receivers, Finset.sort_empty, List.append_nil, Task.partyList, Finset.mem_sort] at this
      exact this
    have hnp : NewPoints (Task.keygen (G := G) ρ) := fun k hk => by simp [Task.receiverList, Task.receivers] at hk
    have hsm : Small (Task.keygen (G := G) ρ) := by
      have h1 : (Task.keygen (G := G) ρ).partyList.length ≤ 128 := by
        rw [Task.partyList, Finset.length_sort]; exact Linking.Keep.card_on hG _
      have h2 : (Task.keygen (G := G) ρ).receiverList.length = 0 := by simp [Task.receiverList, Task.receivers]
      have h3 : (Task.keygen (G := G) ρ).f ≤ 128 := by
        show (G.threshold ρ - 1) / 2 ≤ 128
        have := ((hG.2 ρ).2.2).resolve_left hne.ne_empty
        have hm : Moulin.Proof.Up.most (G.params ρ) ≤ 128 := by cases G.params ρ <;> decide
        have hc := Linking.Keep.card_on hG ρ
        omega
      have := SoundKey.usize_32
      show ((Task.keygen (G := G) ρ).partyList ++ (Task.keygen (G := G) ρ).receiverList).length + 2 * (Task.keygen (G := G) ρ).f + 1 ≤ Usize.max
      rw [List.length_append, h2]; omega
    have hrn : committeeSize q.committee = (G.members ρ).card := by
      have := committeeN_of_head (committeeHead_card hG (v := committeeOf q.committee hfits)
        (by rw [committeeOf_val]; exact hlaid) hne)
      rwa [committeeOf_val] at this
    have hpt : ∀ i ∈ allParties (Task.keygen (G := G) ρ), 1 ≤ G.point i ∧ G.point i ≤ committeeSize q.committee := by
      intro i hi
      simp only [allParties, Task.receiverList, Task.receivers, Finset.sort_empty, List.append_nil, Task.partyList, Finset.mem_sort,
        Task.parties] at hi
      have hh : G.committee i = ρ := by simp only [Setup.members] at hi; exact (Finset.mem_filter.1 hi).2
      refine ⟨(hG.1 i).1, ?_⟩
      rw [hrn, ← hh]; exact hgap i
    exact runOn_key_meets (X := Y) hG hw hlaws (homeIn ws) (Line.start past (some h)) tt _ _ rfl hcrew (by rw [hpu]; exact hpl)
      (by rw [hatt]; exact hask) (by rw [hatt]; exact hparts) (committeeOf_val _ _) hfits hlaid hhome
      (fun _ => rfl) rfl rfl rfl hkem hct henc rfl rfl hsp hseats hjo hok hnp hsm ⟨hG, hok, hnp, hsm⟩ hpt
      (by show (asked tt).committee = _; rw [hatt, hroster]; rfl) hgap
end SoundStarts
end Refine.MoulinMajorityFull
