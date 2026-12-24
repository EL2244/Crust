import MoulinMajority.Proof.KeyConsistency.AboveKeepsReply
import MoulinMajority.Proof.KeyConsistency.StepWorldTots
noncomputable section
namespace MoulinMajority.Key.SW
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem idxOf_last {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a : α) (h : a ∉ l) : (l ++ [a]).idxOf? a = some l.length := by
  unfold List.idxOf?
  rw [List.findIdx?_append]
  have : List.findIdx? (fun x => x == a) l = none :=
    List.findIdx?_eq_none_iff.2 (fun x hx => by rw [beq_eq_false_iff_ne]; rintro rfl; exact h hx)
  simp [this]
theorem idxOf_mem {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a : α) (h : a ∈ l) : ∃ n, l.idxOf? a = some n := by
  apply Option.isSome_iff_exists.1
  unfold List.idxOf?
  rw [List.findIdx?_isSome]
  exact List.any_eq_true.2 ⟨a, h, by simp⟩
theorem mem_of_lookup_isSome {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} (h : (l.lookup a).isSome) :
    a ∈ l.map (·.1) := by
  by_contra hn
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [List.lookup] at h
    split at h
    · rename_i e; exact hn (by simp at e; simp [e])
    · exact ih h fun m => hn (by simp only [List.map_cons, List.mem_cons]; exact .inr m)

theorem hk_reply {z : Upst G} (hs : z.1.Sane Task.plan) {c : ℕ} {r : Broadcast G} {p : Private G} :
    ∀ (a : PrepRun G) (k : PreCommit G (PrepResult G)), z.1.runs[c]? = some a → z.1.hears c r p = some (.inr k) →
      ∀ t ∈ (tabLaw z.1 ⟨a.transcript.task, r :: a.transcript.past⟩).support,
        ∃ m ∈ ({ z.1 with tables := t } : World G).index ⟨a.transcript.task, r :: a.transcript.past⟩, m < G.maxRuns := by
  intro a k hc _ t ht
  obtain ⟨I, hI⟩ : ∃ I, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I :=
    Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 (by simp))
  obtain ⟨hcnt1, hcnt2, -⟩ := hs.count
  have hcnt3 := List.countP_le_length (p := fun b : PrepRun G => decide (b.transcript.past ≠ [])) (l := z.1.runs)
  unfold tabLaw at ht
  rw [hI] at ht
  simp only at ht
  split_ifs at ht with hl
  · rw [PMF.mem_support_pure_iff] at ht
    subst ht
    have hmem := mem_of_lookup_isSome hl
    obtain ⟨n, hn⟩ := idxOf_mem (z.1.tables.reverse.map (·.1)) I (by simpa [List.map_reverse] using hmem)
    refine ⟨n, by simp only [World.index, hI, Option.bind_some]; exact hn, ?_⟩
    have := idxOf_lt _ _ _ hn
    simp at this
    omega
  · obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ht
    have hnm : I ∉ z.1.tables.map (·.1) := not_mem_of_lookup (Option.not_isSome_iff_eq_none.1 hl)
    have hp : a.transcript.past = [] := by
      by_contra hne
      have e : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = a.transcript.sid := rid_stays' rfl (List.suffix_cons _ _) hne
      have hi := ((hs.runs c a hc).mate hne).2
      simp only [World.index, ← e, hI, Option.bind_some] at hi
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hi
      have := idxOf_lt _ _ _ hn
      by_contra
      have : (z.1.tables.reverse.map (·.1)).idxOf? I = none :=
        List.idxOf?_eq_none_iff.2 (by simpa [List.map_reverse] using hnm)
      rw [this] at hn; cases hn
    refine ⟨z.1.tables.length, ?_, ?_⟩
    · simp only [World.index, hI, Option.bind_some, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      rw [idxOf_last _ _ (by simpa [List.map_reverse] using hnm)]
      simp
    · have hlt : z.1.runs.countP (fun b : PrepRun G => decide (b.transcript.past ≠ [])) < z.1.runs.length := by
        rw [List.countP_eq_length_filter]
        exact List.length_filter_lt_length_iff_exists.2 ⟨a, List.mem_of_getElem? hc, by simp [hp]⟩
      omega
end MoulinMajority.Key.SW
