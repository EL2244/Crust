import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.DealTakeFinal
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.LinkK1RoundBase
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
import Refine.MoulinMajorityFull.Proof.QuorumOf
import Refine.MoulinMajorityFull.Proof.ReplayForm
import Refine.MoulinMajorityFull.Proof.ReshareDuty
import Refine.MoulinMajorityFull.Proof.Slots
import Refine.MoulinMajorityFull.Proof.TaskGame
import Refine.MoulinMajorityFull.Proof.WireReaders
import Refine.MoulinMajorityFull.Proof.WireRounds
import MoulinMajority.Proof.PostPlan
open Common _root_.Rust MoulinMajority
open moulin_majority_full.key_share
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem share_holds {H : Here G} {record1 : KeyShare} {new : Committee} {r : Saved} {d : Duty G}
    (hd : ReshareDuty H record1 new r d) :
    HoldsP (alloc.vec.Vec.deref record1.share).val 2944 d.share ∧
      HoldsQ (alloc.vec.Vec.deref record1.share_q).val 1280 d.share := by
  rw [hd.share]
  exact ⟨by simpa [alloc.vec.Vec.deref] using hd.keyShare.share, by simpa [alloc.vec.Vec.deref] using hd.keyShare.shareQ⟩

theorem reshare_ctx {H : Here G} {task1 : task.Task} {a2 : Std.Array U8 64#usize} (hnew : H.l.task.receivers ≠ ∅)
    (hparts : H.l.parts = (asked task1).parts) (ha2 : bytes a2.val = X.hashed "task" (asked task1).parts) :
    bytes a2.val = if H.l.task.receivers = ∅ then H.l.parts.getD 3 [] else List.ofFn (X.hashOf "task" H.l.parts) := by
  rw [if_neg hnew, ha2, hparts]; rfl

theorem reshare_sid {H : Here G} {task1 : task.Task} (hparts : H.l.parts = (asked task1).parts)
    (hseats : task1.parties.val.length < 2 ^ 20) :
    ∀ (c : Slice U8) (ns : List Bytes), bytes c.val = ns.flatten → (∀ y ∈ ns, y.length = 64) →
      ns.length = (allParties H.l.task).length → task1.rid c ⦃ r => bytes r.val = List.ofFn (X.hashOf "rid" (H.l.parts ++ ns)) ⦄ :=
  fun c ns e long _ => by rw [hparts]; exact task_sid_flatten task1 hseats c e long

theorem reshare_hosts (hok : G.Ok) {H : Here G} {record1 : KeyShare} {new : Committee} {r : Saved} {d : Duty G}
    (hd : ReshareDuty H record1 new r d) (hro : ∀ j ∈ H.l.task.parties, G.point j ≤ committeeSize (bytes record1.committee.val))
    (hrn : ∀ j ∈ H.l.task.receivers, G.point j ≤ committeeSize (bytes new.val)) (place : ℕ)
    (h2 : [record1.committee, new].length = (2#usize : Usize).val) :
    ∀ q, q < (allParties H.l.task).length → q ≠ place → ∀ s : U8,
      s.val = G.point ((allParties H.l.task).getD q H.l.party) →
      Committee.key (if H.l.task.partyList.length ≤ q then (Array.make 2#usize [record1.committee, new] h2).val[1]!
        else (Array.make 2#usize [record1.committee, new] h2).val[0]!) s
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
theorem reshare_degree {c : quorum.Quorum} {t : MoulinMajority.Task G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} (hc : QuorumIs c t)
    (hk : t = .reshare S key ρ) {d : Bytes} (hrt : committeeThreshold d = G.threshold ρ) : c.new_f.val = (committeeThreshold d - 1) / 2 := by
  rw [hc.newF, hk, hrt]; rfl

theorem reshare_new_some {home : Bytes → Option ℕ} {task1 : task.Task} {t : MoulinMajority.Task G} {S : Finset (Party G)} {key : KeyInfo}
    {ρ : ℕ} (ht : AskedIs X.toTables home (asked task1) t) (hk : t = .reshare S key ρ) :
    ∃ nv, task1.new = some nv ∧ home (bytes nv.val) = some ρ := by
  have k := ht.kind
  rw [hk] at k
  obtain ⟨-, -, hb⟩ := k
  simp only [asked] at hb
  cases e : task1.new with
  | none => rw [e] at hb; simp at hb
  | some nv => rw [e] at hb; exact ⟨nv, rfl, by simpa using hb⟩

theorem reshare_placed_keys {H : Here G} {record1 : KeyShare} {new : Committee} {r : Saved} {d : Duty G}
    (hd : ReshareDuty H record1 new r d) (ht : H.l.task.Ok)
    (hdn : ∀ j, j ∉ H.l.task.parties → d.keys j = []) {keys : secret.Secret (alloc.vec.Vec U8)}
    (hp : (bytes keys.val).length = 64 * (allParties H.l.task).length ∧
      ∀ k (hk : k < H.l.task.partyList.length), blockAt 64 k (bytes keys.val) =
        blockAt 64 (G.point H.l.task.partyList[k] - 1) (bytes record1.keys.val.val)) :
    (bytes keys.val).length = 64 * (allParties H.l.task).length ∧ ∀ p j, partyOfPlace H.l.task p = some j → j ≠ H.l.party →
      d.keys j ≠ [] → blockAt 64 p (bytes keys.val) = d.keys j := by
  refine ⟨hp.1, fun p j hj hne hnil => ?_⟩
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 (show (H.l.task.partyList ++ H.l.task.receiverList)[p]? = some j from hj)
  by_cases hpo : p < H.l.task.partyList.length
  · have ej : H.l.task.partyList[p] = j := by rw [← hget, List.getElem_append_left hpo]
    have hjo : j ∈ H.l.task.parties := ej ▸ (Finset.mem_sort _).1 (List.getElem_mem _)
    rw [hp.2 p hpo, ej, hd.keyShare.keys]
    exact hd.held j hjo hne
  · have hpn : p - H.l.task.partyList.length < H.l.task.receiverList.length := by simp at hlt; omega
    have ej : H.l.task.receiverList[p - H.l.task.partyList.length] = j := by
      rw [← hget, List.getElem_append_right (by omega)]
    have hjn' : j ∈ H.l.task.receiverList := ej ▸ List.getElem_mem _
    have hjn : j ∉ H.l.task.parties := fun hjo => olds_news_disjoint ht ((Finset.mem_sort _).2 hjo) hjn'
    exact absurd (hdn j hjn) hnil

theorem reshare_k64 {H : Here G} {record1 : KeyShare} {new : Committee} {r : Saved} {d : Duty G} {S : Finset (Party G)}
    {key : KeyInfo} {ρ : ℕ} (hd : ReshareDuty H record1 new r d) (hk : H.l.task = .reshare S key ρ) (ht : H.l.task.Ok)
    (htr : H.l.attempts = 0) (hn : H.l.n = 0) (hi : H.l.party ∈ H.l.task.parties) (hfit : r.Fits)
    (hpt : ∀ j ∈ H.l.task.parties, G.point j ≤ committeeSize r.committee)
    (hp1 : ∀ j, 1 ≤ G.point j) :
    ∀ j ∈ allParties H.l.task, j ≠ H.l.party → j ∉ targetsOf H → (d.keys j).length = 64 := by
  have hso : H.l.party ∈ H.l.task.partyList := (Finset.mem_sort _).2 hi
  have hsn : H.l.party ∉ H.l.task.receiverList := olds_news_disjoint ht hso
  have htg : targetsOf H = H.l.task.receiverList := by
    have hF : H.l.fields = [.nonces, .ciphertexts H.l.task.partyList H.l.task.receiverList, .ciphertexts H.l.task.receiverList (H.l.task.partyList ++ H.l.task.receiverList)] := by
      rw [Coordinator.Again.fields_of htr, hn, hk]; simp [Task.rounds]
    unfold targetsOf
    rw [hF]
    simp [Field.senders, Field.targets, hso, hsn, List.erase_of_not_mem hsn]
  intro j hj hne hnt
  rw [htg] at hnt
  have hjo : j ∈ H.l.task.parties := by
    rcases List.mem_append.1 hj with h | h
    · exact (Finset.mem_sort _).1 h
    · exact absurd h hnt
  rw [← hd.held j hjo hne, Saved.pair, List.length_take, List.length_drop, hfit.keys]
  have := hpt j hjo
  have := hp1 j
  omega

theorem reshare_placed {x : link.Link} {H : Here G} {record1 : KeyShare} {new : Committee} {r : Saved} {d : Duty G}
    (hd : ReshareDuty H record1 new r d) (ht : H.l.task.Ok) (f : LinkFits H.l.task) (hc : QuorumIs x.quorum.val H.l.task)
    (hdn : ∀ j, j ∉ H.l.task.parties → d.keys j = [])
    (hfit : r.Fits) (hpt : ∀ j ∈ H.l.task.parties, G.point j ≤ committeeSize r.committee) :
    link.placed record1.keys x.quorum.val ⦃ keys => (bytes keys.val).length = 64 * (allParties H.l.task).length ∧
      ∀ p j, partyOfPlace H.l.task p = some j → j ≠ H.l.party → d.keys j ≠ [] → blockAt 64 p (bytes keys.val) = d.keys j ⦄ := by
  have hlen : ∀ j ∈ H.l.task.partyList, 64 * G.point j ≤ record1.keys.val.val.length := by
    intro j hj
    have e := congrArg List.length hd.keyShare.keys
    simp only [bytes, List.length_map] at e
    rw [e, hfit.keys]
    have := hpt j ((Finset.mem_sort _).1 hj)
    omega
  exact spec_mono (placed_main f hc record1.keys hlen) fun keys h => reshare_placed_keys hd ht hdn ⟨h.1, h.2.1⟩

omit X in
theorem start_runs {x : link.Link} {H : Here G} (hrk : x.run_keys.val = []) (hr : ∀ j, H.runs j = []) :
    ∀ p j, partyOfPlace H.l.task p = some j → j ∈ H.l.task.partners H.l.party → blockAt 64 p (bytes x.run_keys.val) = H.runs j :=
  fun p j _ _ => by rw [hrk, hr]; simp [blockAt, bytes]

end Refine.MoulinMajorityFull
