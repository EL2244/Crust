import Refine.Freshet.Statement.Prepare.Keyed
/-! # The marks of a dealer and the list of secrets -/
noncomputable section
namespace Refine.Freshet.Whole
open Common Spec Prepare Classical _root_.Freshet

theorem any_some {l : List Mark} {s z} (h : (Mark.any l s z).isSome) : ∃ k ∈ l, (k s z).isSome := by
  simpa [Mark.any, List.findSome?_isSome_iff] using h
theorem on_some {s p v s' z} (h : (Mark.on s p v s' z).isSome) : s' = s ∧ p z := by
  by_contra c
  simp [Mark.on, c] at h
theorem marksKeyed : MarksKeyed := by
  intro _ Y g T a κ l R x req y r got t N hs hN secret
  have listed : ∀ m ∉ Y.C, ∀ k ∈ [pair t.sid (l + 1) (m + 1) ++ secret m, link Y.O t.sid (l + 1) (m + 1) (secret m),
      sieve Y.O t.sid (l + 1) (m + 1) (secret m)], k ∈ newSecrets l (N κ l) := fun m hm k hk => by
    rw [hN]
    exact List.mem_flatMap.2 ⟨m, List.mem_filter.2 ⟨List.mem_finRange m, by simpa using hm⟩, hk⟩
  refine ⟨fun s z h => ?_, fun m hm => listed m hm _ (by simp)⟩
  obtain ⟨k, hk, h⟩ := any_some h
  rw [← hs] at hk
  rcases List.mem_append.1 hk with hk | hk
  · rcases List.mem_cons.1 hk with rfl | hk
    · exact .inr (.inr (.inr (.inr ⟨_, (on_some h).2, .inr ⟨κ, l, .inl ⟨R.seed, by rw [hN]; rfl, rfl⟩⟩⟩)))
    rcases List.mem_cons.1 hk with rfl | hk
    · exact .inl (on_some h).1
    obtain ⟨b, -, hk⟩ := List.mem_flatMap.1 hk
    rcases List.mem_pair.1 hk with rfl | rfl
    exacts [.inr (.inl (on_some h).1), .inr (.inr (.inl (on_some h).1))]
  · obtain ⟨m, -, hk⟩ := List.mem_flatMap.1 hk
    rcases List.mem_cons.1 hk with rfl | hk
    · obtain ⟨e, rfl⟩ := on_some h
      by_cases hm : m ∈ Y.C
      · exact .inr (.inr (.inr (.inl ⟨m, hm, e, rfl⟩)))
      · exact .inr (.inr (.inr (.inr ⟨_, List.prefix_rfl, .inl (listed m hm _ (by simp [secret]))⟩)))
    · split at hk
      · cases hk
      · rename_i hm
        obtain rfl := List.mem_singleton.1 hk
        obtain ⟨k, hk, h⟩ := any_some h
        obtain ⟨b, -, hk⟩ := List.mem_flatMap.1 hk
        rcases List.mem_pair.1 hk with rfl | rfl
        · obtain ⟨-, rfl⟩ := on_some h
          exact .inr (.inr (.inr (.inr ⟨_, List.prefix_append _ _, .inl (listed m hm _ (by simp [secret]))⟩)))
        · exact .inr (.inr (.inr (.inr ⟨_, (on_some h).2, .inr ⟨κ, l, .inr ⟨m, hm, ⟨t.sid, r[0]!, r[m.val + 2]!, secret m, R.grain m, R.leaf m⟩,
            by rw [hN]; rfl, b, id, rfl⟩⟩⟩)))

end Refine.Freshet.Whole
