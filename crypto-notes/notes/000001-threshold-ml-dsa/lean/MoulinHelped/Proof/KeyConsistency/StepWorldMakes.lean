import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Proof.Invariants.Mate
noncomputable section
namespace MoulinHelped.Key.SW
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem rid_task {d : Transcript G} {I : SessionId G} (h : d.sid = some I) : I.1 = d.task := by
  unfold Transcript.sid at h
  cases e : d.past.getLast? with
  | none => simp [e] at h
  | some r => simp only [e, Option.map_some, Option.some.injEq] at h; rw [← h]

theorem makes_le (passed : AllCommitted) (planned : Planned) (ok : G.Ok) {w : World G} (hw : w.Sane Task.plan) :
    (w.committed.map (·.1)).countP (fun I => I.1 matches .keygen _) ≤ G.maxKeys := by
  let P : PrepRun G → Prop := fun b => b.transcript.task.IsLeader b.party ∧ b.transcript.task.cap.1 = (Task.keygen (G := G) 0).cap.1
  let T : Finset (SessionId G) := ((w.committed.map (·.1)).filter fun I => I.1 matches .keygen _).toFinset
  let S : Finset (PrepRun G) := (w.runs.filter fun b => decide (P b)).toFinset
  have key : ∀ I ∈ T, ∃ b ∈ w.runs, b.transcript.sid = some I ∧ P b := by
    intro I hI
    simp only [T, List.mem_toFinset, List.mem_filter] at hI
    obtain ⟨hm, hk⟩ := hI
    obtain ⟨a, ha, hr, hκ⟩ := (hw.passed.2 I).1 hm
    obtain ⟨κ, hκ'⟩ := Option.isSome_iff_exists.1 hκ
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
    obtain ⟨-, hs⟩ := (hw.runs c a hc).task
    have ht := rid_task hr
    obtain ⟨ρ, hρ⟩ : ∃ ρ, I.1 = .keygen ρ := by
      revert hk; cases I.1 <;> simp
    rw [ht] at hρ
    have hne : (a.transcript.task.parties \ G.corrupt).Nonempty := ⟨a.party, by
      simp only [Finset.mem_sdiff, Finset.mem_union] at hs ⊢
      refine ⟨hs.1.resolve_right ?_, hs.2⟩
      rw [hρ]; simp [Task.receivers]⟩
    obtain ⟨h, hh⟩ := Finset.min_of_nonempty hne
    have hmem : h ∈ (a.transcript.task.parties ∪ a.transcript.task.receivers) \ G.corrupt := by
      have := Finset.mem_of_min hh
      simp only [Finset.mem_sdiff, Finset.mem_union] at this ⊢
      exact ⟨.inl this.1, this.2⟩
    obtain ⟨b, hb, -⟩ := passed G Task.plan w ok (planned G ok) hw a ha κ hκ' h hmem
    obtain ⟨hbr, hbs, -, hbd⟩ := mate_spec hb
    have hbt := mate_task hb
    refine ⟨b, hbr, hbd.trans hr, ?_, ?_⟩
    · show (b.transcript.task.holders \ G.corrupt).min = some b.party
      rw [hbt, hbs]; rw [hρ] at hh ⊢; exact hh
    · rw [hbt, hρ]; rfl
  have sub : T.image some ⊆ S.image fun b => b.transcript.sid := by
    intro o ho
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 ho
    obtain ⟨b, hb, hr, hp⟩ := key I hI
    exact Finset.mem_image.2 ⟨b, List.mem_toFinset.2 (List.mem_filter.2 ⟨hb, decide_eq_true hp⟩), hr⟩
  have nd : ((w.committed.map (·.1)).filter fun I => I.1 matches .keygen _).Nodup := hw.passed.1.filter _
  calc (w.committed.map (·.1)).countP (fun I => I.1 matches .keygen _)
      = T.card := by rw [List.countP_eq_length_filter, List.toFinset_card_of_nodup nd]
    _ = (T.image some).card := (Finset.card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ (S.image fun b => b.transcript.sid).card := Finset.card_le_card sub
    _ ≤ S.card := Finset.card_image_le
    _ ≤ (w.runs.filter fun b => decide (P b)).length := List.toFinset_card_le _
    _ = w.runs.countP fun b => decide (P b) := (List.countP_eq_length_filter ..).symm
    _ ≤ (Task.keygen (G := G) 0).cap.2 := hw.count.2.2 _
    _ = G.maxKeys := rfl

end MoulinHelped.Key.SW
