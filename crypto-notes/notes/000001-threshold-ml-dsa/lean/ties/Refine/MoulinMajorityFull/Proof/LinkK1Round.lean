import Refine.MoulinMajorityFull.Proof.LinkFormed
import Refine.MoulinMajorityFull.Proof.LinkK1RoundBase
open Common _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std moulin_majority_full
variable {G : Setup}
theorem k1_round [X : MoulinMajority.Rust.Ext] (ok : G.Ok) (H : Here G) (ht : H.l.task.Ok) (hltr : H.l.attempts = 0)
    (hk : (∃ ρ, H.l.task = .keygen ρ) ∨ (∃ S key ρ, H.l.task = .reshare S key ρ)) (hn0 : H.l.n = 0) {p : ℕ}
    (hp : p < (allParties H.l.task).length) (hseat : (allParties H.l.task)[p] = H.l.party) (d : Duty G) (y1 y2 : Bytes)
    (henc : ∀ key c, (X.K.enc key c).1.length = 1568) {step : Step} {b : Message G} {echo : Finset (Party G)}
    {lists spread : Bool} (fields : alloc.vec.Vec wire.Field)
    (hfields : ∃ kept, List.Forall₂ (FieldIs H.l.task 0 kept) fields.val (H.staged step).l.fields)
    (dt : alloc.vec.Vec (alloc.vec.Vec U8))
    (hdt : dt.val.map (fun v => bytes v.val) = ((X.toTables.source y2).read 0 64) :: List.replicate (fields.val.length - 1)
      ((capsOf (fun q => d.hostKey ((allParties H.l.task).getD q H.l.party)) (X.toTables.source y1) 0 (madePlaces H.l.task p)).flatMap (·.1))) :
    Round X.toTables fields dt (setupH X.K d H (X.toTables.source y1) (X.toTables.source y2)) b echo lists spread step := by
  have hff : (H.staged step).l.fields = H.l.task.rounds.getD 0 [] := by
    simp [Here.staged, Link.fields, hltr, hn0]
  have hff1 : ((setupH X.K d H (X.toTables.source y1) (X.toTables.source y2)).staged step).l.fields =
      H.l.task.rounds.getD 0 [] := by
    simp [setupH, Here.staged, Link.fields, hltr, hn0]
  have hl0 : H.l.fields = H.l.task.rounds.getD 0 [] := by simp [Link.fields, hltr, hn0]
  obtain ⟨kept, hF⟩ := hfields
  rw [hff] at hF
  have hlen : dt.val.length = fields.val.length := by
    have e := congrArg List.length hdt
    simp only [List.length_map, List.length_cons, List.length_replicate] at e
    have : 1 ≤ fields.val.length := by
      rw [hF.length_eq]
      rcases hk with ⟨ρ, hρ⟩ | ⟨S, key, ρ, hρ⟩ <;> simp [hρ, Task.rounds]
    omega
  have ht1 : (setupH X.K d H (X.toTables.source y1) (X.toTables.source y2)).l.task = H.l.task := rfl
  have hn1 : (setupH X.K d H (X.toTables.source y1) (X.toTables.source y2)).l.n = 0 := hn0
  have hfl : ∀ f ∈ H.l.task.rounds.getD 0 [], f = .nonces ∨ ∃ by' to', f = .ciphertexts by' to' := by
    rcases hk with ⟨ρ, hρ⟩ | ⟨S, key, ρ, hρ⟩ <;> simp [hρ, Task.rounds]
  have hF2 : ∀ by' to', Field.ciphertexts by' to' ∈ H.l.task.rounds.getD 0 [] → H.l.party ∈ by' →
      (Field.ciphertexts by' to' : MoulinMajority.Field G).targets H.l.task H.l.party = targetsOf H := by
    intro by' to' hmem hin
    unfold targetsOf
    rw [hl0]
    have hsA : H.l.party ∈ H.l.task.partyList ++ H.l.task.receiverList := hseat ▸ List.getElem_mem hp
    have hdis : ∀ j ∈ H.l.task.partyList, j ∉ H.l.task.receiverList := fun j hj => olds_news_disjoint ht hj
    revert hmem hin hsA hdis
    generalize H.l.party = i
    rcases hk with ⟨ρ, hρ⟩ | ⟨S, key, ρ, hρ⟩ <;> rw [hρ] <;> intro hmem hin hsA hdis
    · simp [Task.rounds] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      simp [Task.rounds, Field.senders, Field.targets, hin, hsA]
    · simp [Task.rounds] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hn : i ∉ (Task.reshare S key ρ : MoulinMajority.Task G).receiverList := hdis i hin
        simp [Task.rounds, Field.senders, Field.targets, hin, hsA, hn]
      · have ho : i ∉ (Task.reshare S key ρ : MoulinMajority.Task G).partyList := fun h => hdis i h hin
        simp [Task.rounds, Field.senders, Field.targets, hin, hsA, ho]
  have hsentE : ∀ j, (setupH X.K d H (X.toTables.source y1) (X.toTables.source y2)).sent j =
      sentAt (capsList d.hostKey (X.toTables.source y1) (targetsOf H)) j := by
    intro j
    have e0 := setup_fold_eq (fun i pos => X.K.enc (d.hostKey i) (fix 32 ((X.toTables.source y1).read pos 32)))
      (targetsOf H) [] 0 0
    simp only [List.nil_append] at e0
    simp only [setupH, sentAt, capsList]
    unfold targetsOf at e0
    rw [e0]
    rfl
  have hmadeLt : ∀ q ∈ madePlaces H.l.task p, q < (allParties H.l.task).length := fun q hq => by
    unfold madePlaces at hq; exact List.mem_range.1 (List.mem_of_mem_filter hq)
  have htargets : targetsOf H = (madePlaces H.l.task p).map fun q => (allParties H.l.task).getD q H.l.party := by
    have hm := made_parties ht hk hp
    rw [hseat, ← hl0] at hm
    apply List.map_injective_iff.2 (Option.some_injective (Party G))
    rw [List.map_map, ← show (madePlaces H.l.task p).map ((allParties H.l.task)[·]?) = (targetsOf H).map some from hm]
    refine List.map_congr_left fun q hq => ?_
    simp [List.getElem?_eq_getElem (hmadeLt q hq), List.getD_eq_getElem _ _ (hmadeLt q hq)]
  have hnd : ((madePlaces H.l.task p).map fun q => (allParties H.l.task).getD q H.l.party).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb e => ?_) (List.Nodup.filter _ List.nodup_range)
    rw [List.getD_eq_getElem _ _ (hmadeLt a ha), List.getD_eq_getElem _ _ (hmadeLt b hb)] at e
    exact ((allParties_nodup ht).getElem_inj_iff).1 e
  have htt : H.l.task.attempts = 0 := by rcases hk with ⟨ρ, hρ⟩ | ⟨S, key, ρ, hρ⟩ <;> rw [hρ] <;> rfl
  refine round_of_formed X.toTables ⟨kept, by rw [hff1, ht1, hn1]; exact hF⟩ hlen ?_ ?_ ?_ ?_
    fun i _ f hf m => by
      rw [hff1] at hf; rcases hfl f (List.mem_of_getElem? hf) with rfl | ⟨_, _, rfl⟩ <;> cases m
  · intro i hi f hf hs
    rw [hff1] at hf
    have hdi : ∀ (hi' : i < dt.val.length), bytes (dt.val[i]'hi').val =
        if i = 0 then (X.toTables.source y2).read 0 64 else (capsOf (fun q => d.hostKey ((allParties H.l.task).getD q H.l.party))
          (X.toTables.source y1) 0 (madePlaces H.l.task p)).flatMap (·.1) := fun hi' => by
      have e := congrArg (fun l => l[i]?) hdt
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some] at e
      rcases i with _ | i
      · simpa using e
      · simp only [List.getElem?_cons_succ, List.getElem?_replicate] at e
        split_ifs at e with hh <;> simp_all
    rcases hfl f (List.mem_of_getElem? hf) with rfl | ⟨by', to', rfl⟩
    · have hi0 : i = 0 := by
        rcases hk with ⟨ρ, hρ⟩ | ⟨S, key, ρ, hρ⟩ <;> rw [hρ] at hf <;> rcases i with _ | _ | _ | i <;>
          simp [Task.rounds] at hf ⊢
      subst hi0
      intro l
      rw [hdi, if_pos rfl]
      show EndsP X.toTables (pure _) l _ l
      convert endsP_pure (X := X.toTables) _ l using 3
      simp [setupH, Here.staged, htt]
    · have hi0 : i ≠ 0 := by
        intro h; subst h
        rcases hk with ⟨ρ, hρ⟩ | ⟨S, key, ρ, hρ⟩ <;> rw [hρ] at hf <;> simp [Task.rounds] at hf
      have hs1 : (setupH X.K d H (X.toTables.source y1) (X.toTables.source y2)).l.party = H.l.party := rfl
      rw [hs1, ht1] at hs
      have e := hF2 by' to' (List.mem_of_getElem? hf) (by simpa [Field.senders] using hs)
      intro l
      rw [hdi, if_neg hi0]
      show EndsP X.toTables (pure _) l _ l
      convert endsP_pure (X := X.toTables) _ l using 3
      show _ = ((Field.ciphertexts by' to' : MoulinMajority.Field G).targets H.l.task H.l.party).flatMap
        fun j => ((setupH X.K d H (X.toTables.source y1) (X.toTables.source y2)).sent j).1
      rw [e]
      simp only [hsentE]
      rw [htargets]
      exact (caps_bytes d.hostKey (X.toTables.source y1) (allParties H.l.task) H.l.party (madePlaces H.l.task p) hnd).symm
  ·
    refine ⟨fun _ => by simp [setupH, Stream.read], fun by' to' hm hin j hj => ?_, fun by' hm => ?_, fun by' hm => ?_⟩
    · rw [hff1] at hm
      have hs1 : (setupH X.K d H (X.toTables.source y1) (X.toTables.source y2)).l.party = H.l.party := rfl
      rw [hs1] at hin hj
      have e := hF2 by' to' hm hin
      simp only [Field.targets] at e
      rw [e] at hj
      show ((setupH X.K d H (X.toTables.source y1) (X.toTables.source y2)).sent j).1.length = 1568
      rw [hsentE]
      exact sentAt_length _ _ _ j hj henc
    · rw [hff1] at hm; rcases hfl _ hm with h | ⟨_, _, h⟩ <;> cases h
    · rw [hff1] at hm; rcases hfl _ hm with h | ⟨_, _, h⟩ <;> cases h
  · intro i f hf hs htc
    rw [hff1] at hf
    rcases hfl f (List.mem_of_getElem? hf) with rfl | ⟨by', to', rfl⟩ <;> simp [tagCount] at htc
  · intro cr i hi w xf hf
    rw [hff1] at hf
    rcases hfl _ (List.mem_of_getElem? hf) with h | ⟨by', to', h⟩ <;> cases h

end Refine.MoulinMajorityFull
