-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.UpAfter`.
import MoulinHelped.Adaptive.Static.Model.Steps
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset
variable {G : Setup} {t : Task G} {d : Transcript G} {j : Party G}

theorem Task.after_make {ρ : ℕ} : t.afterCommit = .keygen ρ ↔ t = .keygen ρ := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> simp [Task.afterCommit]
theorem Task.after_hand {S key ρ} : t.afterCommit = .reshare S key ρ ↔ t = .reshare S key ρ := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> simp [Task.afterCommit]
theorem Task.after_batch {S key K} (h : t = .batch S key K) : ∃ K' : Size, t.afterCommit = .batch t.holders key K' ∧ K'.attempts = K.attempts := by
  subst h
  rcases K with ⟨K, _ | k, w⟩
  exacts [⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩]
theorem Task.batch_of_after {S key K} (h : t.afterCommit = .batch S key K) : ∃ S' K', t = .batch S' key K' ∧ K'.attempts = K.attempts := by
  rcases t with _ | ⟨S', key', K', _ | k, w⟩ | _
  all_goals cases h
  exacts [⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩]
theorem Task.plain_of_make {ρ : ℕ} (h : t = .keygen ρ) : t.slots = 0 := h ▸ rfl
theorem Task.plain_of_hand {S key ρ} (h : t = .reshare S key ρ) : t.slots = 0 := h ▸ rfl
theorem Task.after_after (t : Task G) : t.afterCommit.afterCommit = t.afterCommit := Task.after_plain t.after_k
theorem State.share_after (s : State G) (h : j ∈ t.holders ∪ t.receivers) : s.share t.afterCommit j = s.share t j := by
  by_cases hk : t.slots = 0
  · rw [Task.after_plain hk]
  obtain ⟨S, key, K, k, w, T, rfl⟩ := Task.packed hk
  have h' : j ∈ (Task.batch S key ⟨K, k + 1, w, T⟩ : Task G).holders := by simpa [Task.receivers] using h
  exact (if_pos h').trans (if_pos (Task.holders_subset _ h')).symm

theorem leads_holder (h : t.IsLeader j) : j ∈ t.holders \ G.corrupt := Finset.mem_of_min h

theorem Transcript.after_cons (h : d.task.slots ≠ 0 → 7 ≤ d.past.length) (r : Broadcast G) :
    (⟨d.task, r :: d.past⟩ : Transcript G).afterCommit = ⟨d.afterCommit.task, r :: d.afterCommit.past⟩ := by
  by_cases hk : d.task.slots = 0
  · rw [after_plain hk, after_plain (d := ⟨d.task, r :: d.past⟩) hk]
  have h7 := h hk
  simp only [Transcript.afterCommit, hk, if_false, reply, List.reverse_cons, List.getD_eq_getElem?_getD]
  rw [List.take_append_of_le_length (by simp; omega), List.drop_append_of_le_length (by simp; omega),
    List.getElem?_append_left (by simp; omega)]
  simp
theorem Transcript.after_length (hk : d.task.slots ≠ 0) (h : 5 ≤ d.past.length) : d.afterCommit.past.length + 1 = d.past.length := by
  simp only [Transcript.afterCommit, hk, if_false, List.length_reverse, List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega
theorem Transcript.after_last (h : d.task.slots ≠ 0 → 1 ≤ d.past.length) : d.afterCommit.past.getLast? = d.past.getLast? := by
  by_cases hk : d.task.slots = 0
  · rw [after_plain hk]
  have h1 := h hk
  simp only [Transcript.afterCommit, hk, if_false, List.getLast?_reverse]
  rw [← List.head?_reverse]
  rcases e : d.past.reverse with _ | ⟨x, l⟩
  · rw [← List.length_reverse, e] at h1; cases h1
  · rfl
def SessionId.after (I : SessionId G) : SessionId G := (I.1.afterCommit, fun j => if j ∈ I.1.holders ∪ I.1.receivers then I.2.1 j else none, I.2.2)
theorem Transcript.after_rid {I : SessionId G} (h : d.sid = some I) : d.afterCommit.sid = some I.after := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  have long : 1 ≤ d.past.length := List.length_pos_iff.2 fun e => by rw [e] at hr; cases hr
  simp only [Transcript.sid, after_last fun _ => long, hr, Option.map_some, SessionId.after, after_t, Task.after_old, Task.after_new]
  refine congrArg some (Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl))
  dsimp only
  split_ifs with h1 h2
  · rfl
  · exact absurd (union_subset_union d.task.holders_subset subset_rfl h1) h2
  · rfl
theorem Transcript.after_step {base : Transcript G} (len : d.past.length = base.past.length + 1) (up : d.upto base.past.length = base)
    (h : base.task.slots ≠ 0 → 7 ≤ base.past.length) :
    d.afterCommit.past.length = base.afterCommit.past.length + 1 ∧ d.afterCommit.upto base.afterCommit.past.length = base.afterCommit := by
  obtain ⟨t, _ | ⟨r, l⟩⟩ := d
  · cases len
  have : base = ⟨t, l⟩ := by
    rw [← up]; simp only [upto, len, Nat.add_sub_cancel_left, List.drop_one, List.tail_cons]
  subst this
  rw [after_cons (d := ⟨t, l⟩) h]
  exact ⟨rfl, by simp only [upto, List.length_cons, Nat.add_sub_cancel_left, List.drop_one, List.tail_cons]⟩
end MoulinHelped.Adaptive
