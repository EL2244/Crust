-- Counterpart under static corruption: `MoulinMajority.Proof.FlowStage`.
import MoulinMajority.Adaptive.Static.Proof.FlowStLevel
import MoulinMajority.Adaptive.Static.Proof.FlowStMember
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable {G : Setup} {β : Type}
attribute [local simp] PartySteps.st_fly_after_cons PartySteps.st_done_after PartySteps.st_fail_after PartySteps.st_after_nil PartySteps.stShape_fly' PartySteps.stShape_fail' PartySteps.stShape_done'

theorem walk_reach (p : Program Affine β) (n : Bool → ℕ) (seen : List OpenedRelation) (γ : List (Got G)) :
    walk p n seen (γ.map (·.1)) = (reach p n seen γ).bind fun x => x.getLeft?.map fun y => (y.1, y.2.1, y.2.2.map (·.1)) := by
  exact walk_reach' p n seen γ

theorem PartySteps.after_append_st {O Q α : Type} {R : Q → Type} (p : PartySteps G O Q R α) (l l' : List (Got G)) :
    p.after (l ++ l') = (p.after l).after l' := by
  induction l generalizing p with
  | nil => simp
  | cons g l ih =>
    cases p with
    | send s k => exact ih _
    | _ => cases l' <;> rfl
variable {P : Plan} {t : Task G} {i : Party G} {γ : List (Got G)}
theorem member_fly (hk : t.slots = 0) {s : Outgoing G (PartyState G)} : (∃ k, (P.party t i).after γ = .send s k) ↔
    ∃ σ, P.stage t γ = some (.inl σ) ∧ s = P.sentAt t i (γ.length + 1) σ := by
  constructor
  · rintro ⟨k, h⟩
    have := st_member_shape (P := P) (t := t) (i := i) hk γ
    rw [h] at this
    rcases e : P.stage t γ with _ | ⟨σ | κ⟩ <;> rw [e] at this <;> simp [PartySteps.stShape] at this
    exact ⟨σ, rfl, this⟩
  · rintro ⟨σ, e, rfl⟩
    have := st_member_shape (P := P) (t := t) (i := i) hk γ
    rw [e] at this
    exact PartySteps.stShape_fly.2 (by simpa using this)
theorem member_done (hk : t.slots = 0) {κ : PrepResult G} : (P.party t i).after γ = .done κ ↔ P.stage t γ = some (.inr κ) := by
  rw [PartySteps.stShape_done, st_member_shape hk]
  rcases e : P.stage t γ with _ | ⟨σ | κ'⟩ <;> simp
theorem member_fail (hk : t.slots = 0) : (P.party t i).after γ = .fail ↔ P.stage t γ = none := by
  rw [PartySteps.stShape_none, st_member_shape hk]
  rcases e : P.stage t γ with _ | ⟨σ | κ'⟩ <;> simp
theorem member_lock (hk : t.slots = 0) {echo : Finset (Party G)} {κ : PrepResult G} {s k} (h : P.stage t γ = some (.inl (.lock echo κ)))
    (h' : (P.party t i).after γ = .send s k) : ∀ r l, k r l = .done κ := by
  intro r l
  have h3 := member_done (i := i) hk |>.2 ((stage_lock h).2 (r, l))
  rw [PartySteps.after_append_st, h'] at h3
  simpa using h3
theorem stage_done {κ : PrepResult G} (h : P.stage t γ = some (.inr κ)) :
    ∃ n echo, n < γ.length ∧ P.stage t (γ.take n) = some (.inl (.lock echo κ)) := by
  exact stage_done' h
theorem sentAt_spread (n : ℕ) (σ : Stage G) : (P.sentAt t i n σ).spread = false := by cases σ <;> rfl
theorem sentAt_echo (i' : Party G) (n : ℕ) (σ : Stage G) : (P.sentAt t i n σ).echo = (P.sentAt t i' n σ).echo ∧
    (P.sentAt t i n σ).step = (P.sentAt t i' n σ).step := by
  cases σ <;> simp [Plan.sentAt, listSent]
theorem stage_lock_echo {echo : Finset (Party G)} {κ : PrepResult G} (ht : t.Ok) (h : P.stage t γ = some (.inl (.lock echo κ))) :
    echo = t.parties ∪ t.receivers := by
  exact (stage_lock h).1
theorem stage_kept {d : Transcript G} {κ : PrepResult G} (h : P.stage d.task d.gots = some (.inr κ)) :
    (d.task.receivers = ∅ → ∃ y ∈ P.trace d, κ = P.ended d.task y.1 (d.reply 3)) ∧ (d.task.receivers ≠ ∅ → κ = P.handKept d.task) := by
  have hg : d.gots = d.past.reverse.map fun r => (r, r.list) := rfl
  rcases hr : d.past.reverse with _ | ⟨r₁, _ | ⟨r₂, rest⟩⟩
  · rw [hg, hr] at h; simp [Plan.stage] at h
  · rw [hg, hr] at h; simp [Plan.stage] at h
  rw [hg, hr] at h
  simp only [List.map_cons, Plan.stage] at h
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · rw [if_pos hn] at h
    rcases rest with _ | ⟨r₃, rest⟩
    · simp [Plan.engineStage] at h
    simp only [List.map_cons, Plan.engineStage] at h
    split_ifs at h with hs
    rcases e' : reach (P.program (signsOf r₃.sum) (candidateOf d.task r₃)) P.start (squares P r₃) (rest.map fun r => (r, r.list))
      with _ | ⟨⟨out, seen, γ'⟩⟩ | ⟨⟨c, cur, s⟩⟩
    · rw [e'] at h; simp at h
    · rw [e'] at h
      obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl⟩ := checkStage_inr h
      have hlen : 3 ≤ d.past.length := by rw [← List.length_reverse, hr]; simp
      have hrep : d.reply 3 = r₃ := by simp [Transcript.reply, hr]
      have hw := walk_reach' (P.program (signsOf r₃.sum) (candidateOf d.task r₃)) P.start (squares P r₃) (rest.map fun r => (r, r.list))
      rw [e'] at hw
      simp only [List.map_map, Function.comp_def, List.map_id', Option.bind_some, Sum.getLeft?_inl, Option.map_some] at hw
      refine ⟨(out, seen, γ'.map (·.1)), ?_, by rw [hrep]⟩
      unfold Plan.trace
      rw [if_pos hlen, hrep, hr]
      exact hw
    · rw [e'] at h; simp at h
  · rw [if_neg hn] at h
    split_ifs at h <;> simp_all
end MoulinMajority.Adaptive
