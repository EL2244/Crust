-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.UpAfter`.
import MoulinMajority.Adaptive.Static.Model.Steps
import MoulinMajority.Adaptive.Static.Proof.AlgZero
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset
variable {G : Setup} {t : Task G} {d : Transcript G} {j : Party G}

theorem Task.after_make {ρ : ℕ} : t.afterCommit = .keygen ρ ↔ t = .keygen ρ := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> simp [Task.afterCommit]
theorem Task.after_hand {S key ρ} : t.afterCommit = .reshare S key ρ ↔ t = .reshare S key ρ := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> simp [Task.afterCommit]
theorem Task.after_batch {S key K} (h : t = .batch S key K) : ∃ K' : Size, t.afterCommit = .batch t.signers key K' ∧ K'.attempts = K.attempts := by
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
theorem State.share_after (s : State G) (h : j ∈ t.signers ∪ t.receivers) : s.share t.afterCommit j = s.share t j := by
  by_cases hk : t.slots = 0
  · rw [Task.after_plain hk]
  obtain ⟨S, key, K, k, w, rfl⟩ := Task.packed hk
  have h' : j ∈ (Task.batch S key ⟨K, k + 1, w⟩ : Task G).signers := by simpa [Task.receivers] using h
  exact (if_pos h').trans (if_pos (Task.keepers_subset _ h')).symm

theorem sort_sdiff (s u : Finset (Party G)) : (s \ u).sort (· ≤ ·) = (s.sort (· ≤ ·)).filter (· ∉ u) := by
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm) (Finset.pairwise_sort _ _)
    ((Finset.pairwise_sort _ _).sublist List.filter_sublist) ?_
  refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ((Finset.sort_nodup _ _).filter _)).2 fun x => ?_
  simp
theorem sort_keepers (t : Task G) : ∃ w, t.signers.sort (· ≤ ·) = (t.parties.sort (· ≤ ·)).take w := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _
  any_goals exact ⟨_, (List.take_length).symm⟩
  refine ⟨w, List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm) (Finset.pairwise_sort _ _)
    ((Finset.pairwise_sort _ _).sublist (List.take_sublist _ _)) ?_⟩
  refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ((Finset.sort_nodup _ _).sublist (List.take_sublist _ _))).2 fun x => ?_
  rw [Finset.mem_sort]
  exact List.mem_toFinset
theorem honest_keepers (hG : G.Ok) (ht : t.Ok) : t.f + 1 ≤ #(t.signers \ G.corrupt) := by
  have h1 := (f_bounds hG (ht.after hG)).2
  have h2 := corrupt_le hG (ht.after hG)
  have h3 := card_sdiff_add_card_inter t.signers G.corrupt
  rw [Task.after_f, Task.after_old] at h1 h2
  omega
theorem least_keepers (hG : G.Ok) (ht : t.Ok) :
    ((t.signers \ G.corrupt).sort (· ≤ ·)).take (t.f + 1) = ((t.parties \ G.corrupt).sort (· ≤ ·)).take (t.f + 1) := by
  obtain ⟨w, hw⟩ := sort_keepers t
  have pre : (t.signers \ G.corrupt).sort (· ≤ ·) <+: (t.parties \ G.corrupt).sort (· ≤ ·) := by
    rw [sort_sdiff, sort_sdiff, hw]; exact (List.take_prefix _ _).filter _
  obtain ⟨l, hl⟩ := pre
  rw [← hl, List.take_append_of_le_length (by rw [Finset.length_sort]; exact honest_keepers hG ht)]
theorem total_keepers (hG : G.Ok) (ht : t.Ok) (v : Party G → OutputShares) : secretOf t.signers t.f v = secretOf t.parties t.f v := by
  unfold secretOf; rw [least_keepers hG ht]
theorem min_keepers (hG : G.Ok) (ht : t.Ok) : (t.signers \ G.corrupt).min = (t.parties \ G.corrupt).min := by
  obtain ⟨h, hh⟩ := leads_exists hG ht
  have e := least_keepers hG ht
  have mem : h ∈ t.signers \ G.corrupt := by
    have h0 : h ∈ ((t.parties \ G.corrupt).sort (· ≤ ·)).take (t.f + 1) := by
      have hm := Finset.mem_of_min hh
      obtain ⟨x, l, hx⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ((Finset.mem_sort (· ≤ ·)).2 hm))
      have le : x ≤ h := by
        have p := Finset.pairwise_sort (t.parties \ G.corrupt) (· ≤ ·)
        have m := (Finset.mem_sort (· ≤ ·)).2 hm
        rw [hx] at p m
        exact (List.mem_cons.1 m).elim (fun e => e.ge) fun m => List.rel_of_pairwise_cons p m
      have ge : h ≤ x := Finset.min_le_of_eq ((Finset.mem_sort (· ≤ ·)).1 (hx ▸ List.mem_cons_self)) hh
      rw [hx, le_antisymm ge le, List.take_succ_cons]; exact List.mem_cons_self
    rw [← e] at h0
    exact (Finset.mem_sort _).1 (List.mem_of_mem_take h0)
  have hh' : (t.parties \ G.corrupt).min = (h : WithTop (Party G)) := hh
  rw [hh']
  refine le_antisymm (Finset.min_le mem) (hh' ▸ Finset.min_mono (sdiff_subset_sdiff t.keepers_subset subset_rfl))
theorem Task.leads_after (hG : G.Ok) (ht : t.Ok) : t.afterCommit.IsLeader j ↔ t.IsLeader j := by
  unfold Task.IsLeader; rw [Task.after_old, min_keepers hG ht]
theorem leads_keeper (hG : G.Ok) (ht : t.Ok) (h : t.IsLeader j) : j ∈ t.signers \ G.corrupt :=
  Task.after_old t ▸ Finset.mem_of_min ((Task.leads_after hG ht).2 h)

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
def SessionId.after (I : SessionId G) : SessionId G := (I.1.afterCommit, fun j => if j ∈ I.1.signers ∪ I.1.receivers then I.2.1 j else none, I.2.2)
theorem Transcript.after_rid {I : SessionId G} (h : d.sid = some I) : d.afterCommit.sid = some I.after := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  have long : 1 ≤ d.past.length := List.length_pos_iff.2 fun e => by rw [e] at hr; cases hr
  simp only [Transcript.sid, after_last fun _ => long, hr, Option.map_some, SessionId.after, after_t, Task.after_old, Task.after_new]
  refine congrArg some (Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl))
  dsimp only
  split_ifs with h1 h2
  · rfl
  · exact absurd (union_subset_union d.task.keepers_subset subset_rfl h1) h2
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
end MoulinMajority.Adaptive
