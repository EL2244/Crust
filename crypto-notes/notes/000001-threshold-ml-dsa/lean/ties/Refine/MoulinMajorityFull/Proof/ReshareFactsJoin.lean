import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.DealTakeFinal
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.KeyRunBase
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.LinkK1RoundBase
import Refine.MoulinMajorityFull.Proof.OpenFit
import Refine.MoulinMajorityFull.Proof.OpenSpecEntry
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
import Refine.MoulinMajorityFull.Proof.QuorumOf
import Refine.MoulinMajorityFull.Proof.ReplayForm
import Refine.MoulinMajorityFull.Proof.ReshareDealParty
import Refine.MoulinMajorityFull.Proof.ReshareDuty
import Refine.MoulinMajorityFull.Proof.ReshareFields
import Refine.MoulinMajorityFull.Proof.ReshareSentVals
import Refine.MoulinMajorityFull.Proof.Slots
import Refine.MoulinMajorityFull.Proof.WireReaders
import MoulinMajority.Proof.PostPlan
open _root_.Rust MoulinMajority
open moulin_majority_full.resharing
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
open Refine.MoulinMajorityFull.Check (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem join_hosts (hok : G.Ok) {H : Here G} {task1 : task.Task} {joining : approval.Joining} {d : Duty G}
    (hd : JoinDuty H task1 joining d) (hro : ∀ j ∈ H.l.task.parties, G.point j ≤ committeeSize (bytes joining.old.val))
    (hrn : ∀ j ∈ H.l.task.receivers, G.point j ≤ committeeSize (bytes joining.new.val)) (place : ℕ)
    (h2 : [joining.old, joining.new].length = (2#usize : Usize).val) :
    ∀ q, q < (allParties H.l.task).length → q ≠ place → ∀ s : U8,
      s.val = G.point ((allParties H.l.task).getD q H.l.party) →
      key_share.Committee.key (if H.l.task.partyList.length ≤ q then (Array.make 2#usize [joining.old, joining.new] h2).val[1]!
        else (Array.make 2#usize [joining.old, joining.new] h2).val[0]!) s
        ⦃ k => bytes k.val = d.hostKey ((allParties H.l.task).getD q H.l.party) ⦄ := by
  intro q hq _ s hs
  have hget : (allParties H.l.task).getD q H.l.party = (allParties H.l.task)[q] := List.getD_eq_getElem _ _ hq
  rw [hget] at hs ⊢
  have h1 : 1 ≤ s.val := by rw [hs]; exact (hok.1 _).1
  by_cases hq0 : H.l.task.partyList.length ≤ q
  · rw [if_pos hq0]
    have hj : (allParties H.l.task)[q] ∈ H.l.task.receivers := by
      have : (allParties H.l.task)[q] = H.l.task.receiverList[q - H.l.task.partyList.length]'(by simp [allParties] at hq; omega) := by
        simp only [allParties]; rw [List.getElem_append_right hq0]
      rw [this]; exact (Finset.mem_sort _).1 (List.getElem_mem _)
    refine spec_mono (committee_key_spec hd.newFits s h1 (by rw [hs]; exact hrn _ hj)) fun k hk => ?_
    rw [hk, hd.hostsNew _ hj, hostOf, hs]
  · rw [if_neg hq0]
    have hj : (allParties H.l.task)[q] ∈ H.l.task.parties := by
      have : (allParties H.l.task)[q] = H.l.task.partyList[q]'(by omega) := by
        simp only [allParties]; rw [List.getElem_append_left]
      rw [this]; exact (Finset.mem_sort _).1 (List.getElem_mem _)
    refine spec_mono (committee_key_spec hd.oldFits s h1 (by rw [hs]; exact hro _ hj)) fun k hk => ?_
    rw [hk, hd.hostsOld _ hj, hostOf, hs]

omit X in
theorem join_keys {H : Here G} {task1 : task.Task} {joining : approval.Joining} {d : Duty G}
    (hd : JoinDuty H task1 joining d) {keys : secret.Secret (alloc.vec.Vec U8)}
    (hl : (bytes keys.val).length = 64 * (allParties H.l.task).length) :
    (bytes keys.val).length = 64 * (allParties H.l.task).length ∧ ∀ p j, partyOfPlace H.l.task p = some j → j ≠ H.l.party →
      d.keys j ≠ [] → blockAt 64 p (bytes keys.val) = d.keys j :=
  ⟨hl, fun _ j _ _ hn => absurd (by rw [hd.keys]) hn⟩

omit X in
theorem join_k64 {H : Here G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} {d : Duty G} (hk : H.l.task = .reshare S key ρ)
    (ht : H.l.task.Ok) (htr : H.l.attempts = 0) (hn : H.l.n = 0) (hi : H.l.party ∈ H.l.task.receivers) :
    ∀ j ∈ allParties H.l.task, j ≠ H.l.party → j ∉ targetsOf H → (d.keys j).length = 64 := by
  have hsn : H.l.party ∈ H.l.task.receiverList := (Finset.mem_sort _).2 hi
  have hso : H.l.party ∉ H.l.task.partyList := fun h => olds_news_disjoint ht h hsn
  have hnd : (H.l.task.partyList ++ H.l.task.receiverList).Nodup := allParties_nodup ht
  have htg : targetsOf H = (H.l.task.partyList ++ H.l.task.receiverList).erase H.l.party := by
    have hF : H.l.fields = [.nonces, .ciphertexts H.l.task.partyList H.l.task.receiverList, .ciphertexts H.l.task.receiverList (H.l.task.partyList ++ H.l.task.receiverList)] := by
      rw [Coordinator.Again.fields_of htr, hn, hk]; simp [Task.rounds]
    unfold targetsOf
    rw [hF]
    simp [Field.senders, Field.targets, hso, hsn]
  intro j hj hne hnt
  rw [htg] at hnt
  exact absurd (hnd.mem_erase_iff.2 ⟨hne, hj⟩) hnt

omit X in
theorem kept_tabs {H : Here G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} (hk : H.l.task = .reshare S key ρ)
    (hi : H.l.party ∈ H.l.task.receivers) {pts : dealt.Points} (h : dealPts pts H) :
    Tab IsP pts.kept.val (2944 + 16) (fun k => (H.l.task.plan.points H.l.task H.l.party H.own true k).1) ∧
    Tab IsQ pts.kept_q.val (1280 + 32) (fun k => (H.l.task.plan.points H.l.task H.l.party H.own true k).2) := by
  obtain ⟨-, h2, -, -, -, -, g3, g4⟩ := h
  have hs : H.l.party ∈ H.l.task.holders true := by
    have hne : H.l.task.receivers ≠ ∅ := Finset.ne_empty_of_mem hi
    simp only [Task.holders, if_true, if_neg hne]
    exact (Finset.mem_sort _).2 hi
  obtain ⟨m1, m2⟩ := h2 hs
  have c : H.l.task.plan.count H.l.task true = (2960, 1312) := by rw [hk]; rfl
  rw [c] at m1 m2
  exact ⟨show Tab IsP pts.kept.val 2960 _ from reshare_tab_of_map g3 m1, show Tab IsQ pts.kept_q.val 1312 _ from reshare_tab_of_map g4 m2⟩

end Refine.MoulinMajorityFull
