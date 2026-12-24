-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.Base`.
import MoulinMajority.Adaptive.Static.Model.Game
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset
variable {G : Setup} {t : Task G}

theorem Task.packed (h : t.slots ≠ 0) : ∃ S key K k w, t = .batch S key ⟨K, k + 1, w⟩ := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _
  all_goals first | exact ⟨_, _, _, _, _, rfl⟩ | exact absurd rfl h
theorem Task.keepers_plain (h : t.slots = 0) : t.signers = t.parties := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _
  all_goals first | rfl | exact absurd h (Nat.succ_ne_zero _)
theorem Task.after_plain (h : t.slots = 0) : t.afterCommit = t := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _
  all_goals first | rfl | exact absurd h (Nat.succ_ne_zero _)
theorem Task.audits_plain (h : t.slots = 0) : t.audits = t.attempts := if_pos h
theorem Task.cands_plain (h : t.slots = 0) : t.candidates = 2 * t.attempts := by rw [Task.candidates, Task.audits_plain h, two_mul]
theorem Task.hands_plain (h : t.slots = 0) (n : ℕ) (old new : Bool → Party G → Vals) :
    t.receives n old new = if n = 1 then new else old := if_pos h
theorem Plan.cx_plain (h : t.slots = 0) (P : Plan) (i : Party G) (o : PartyState G) : P.nonceMask t i o = P.points t i o true := if_pos h
theorem Plan.cx_packed (h : t.slots ≠ 0) (P : Plan) (i : Party G) (o : PartyState G) : P.nonceMask t i o = Packed.nonceMask t i o := if_neg h
theorem Transcript.after_plain {d : Transcript G} (h : d.task.slots = 0) : d.afterCommit = d := if_pos h
theorem Task.new_packed (h : t.slots ≠ 0) : t.receivers = ∅ := by obtain ⟨S, key, K, k, w, rfl⟩ := Task.packed h; rfl
theorem Task.plain_of_new (h : t.receivers ≠ ∅) : t.slots = 0 := not_not.1 fun e => h (Task.new_packed e)
theorem Task.plain_of_tries (ht : t.Ok) (h : t.attempts = 0) : t.slots = 0 := not_not.1 fun e => by
  obtain ⟨S, key, K, k, w, rfl⟩ := Task.packed e
  have := ht.2.2.2.1
  change K = 0 at h; omega
@[simp] theorem Task.k_make (ρ : ℕ) : (Task.keygen ρ : Task G).slots = 0 := rfl
@[simp] theorem Task.k_hand (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) : (Task.reshare S key ρ : Task G).slots = 0 := rfl
@[simp] theorem Task.k_batch (S : Finset (Party G)) (key : KeyInfo) (K : Size) : (Task.batch S key K : Task G).slots = K.slots := rfl
theorem Task.keepers_subset (t : Task G) : t.signers ⊆ t.parties := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _
  any_goals exact subset_rfl
  intro j hj
  exact (Finset.mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))

variable (t)
theorem Task.after_facts : t.afterCommit.slots = 0 ∧ t.afterCommit.parties = t.signers ∧ t.afterCommit.receivers = t.receivers ∧ t.afterCommit.committee = t.committee ∧
    t.afterCommit.attempts = t.attempts ∧ t.afterCommit.cap = t.cap := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem Task.after_k : t.afterCommit.slots = 0 := t.after_facts.1
@[simp] theorem Task.after_old : t.afterCommit.parties = t.signers := t.after_facts.2.1
@[simp] theorem Task.after_new : t.afterCommit.receivers = t.receivers := t.after_facts.2.2.1
@[simp] theorem Task.after_home : t.afterCommit.committee = t.committee := t.after_facts.2.2.2.1
@[simp] theorem Task.after_tries : t.afterCommit.attempts = t.attempts := t.after_facts.2.2.2.2.1
@[simp] theorem Task.after_f : t.afterCommit.f = t.f := by rw [Task.f, Task.after_home]; rfl
@[simp] theorem Task.after_row : t.afterCommit.row = t.row := by rw [Task.row, Task.after_home]; rfl
@[simp] theorem Transcript.after_t (d : Transcript G) : d.afterCommit.task = d.task.afterCommit := by
  unfold Transcript.afterCommit; split
  · rw [Task.after_plain ‹_›]
  · rfl
variable {t}
theorem Task.Ok.after (hG : G.Ok) (ht : t.Ok) : t.afterCommit.Ok := by
  by_cases h : t.slots = 0
  · rwa [Task.after_plain h]
  obtain ⟨S, key, K, k, w, rfl⟩ := Task.packed h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ht
  obtain ⟨-, -, hw, hS⟩ := h7.resolve_left fun e => Nat.succ_ne_zero _ e.1
  have card : #(Task.batch S key ⟨K, k + 1, w⟩ : Task G).signers = w := by
    show #((S.sort (· ≤ ·)).take w).toFinset = w
    rw [List.toFinset_card_of_nodup ((S.sort_nodup _).sublist (List.take_sublist _ _)), List.length_take, Finset.length_sort]
    omega
  have t3 : 3 ≤ G.threshold key.committee := by
    obtain ⟨j, hj⟩ := h2
    exact (((hG.2 key.committee).2.2.resolve_left (Finset.ne_empty_of_mem (h1 hj)))).1
  refine ⟨(Task.keepers_subset _).trans h1, Finset.card_pos.1 ?_, ?_, h4, h5, h6, .inl ⟨rfl, rfl⟩⟩
  · show 0 < #(Task.batch S key ⟨K, k + 1, w⟩ : Task G).signers
    have : G.threshold key.committee ≤ w := hw
    omega
  · show G.threshold key.committee ≤ #(Task.batch S key ⟨K, k + 1, w⟩ : Task G).signers
    rw [card]; exact hw
end MoulinMajority.Adaptive
