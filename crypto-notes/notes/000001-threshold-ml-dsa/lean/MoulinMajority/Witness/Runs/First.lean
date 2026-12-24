import MoulinMajority.Witness.Runs.Starts
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

def numbered (n : ℕ) (j : Party G) : ℕ := n + (t.parties.sort (· ≤ ·)).idxOf j

theorem numbered_inj (n : ℕ) : Set.InjOn (numbered t n) t.parties := by
  intro i hi j hj h
  simp only [numbered, Nat.add_left_cancel_iff] at h
  exact (List.idxOf_inj ((mem_sort _).2 hi)).1 h

theorem first_half (w₀ w : World G) (hw : w.runs = w₀.runs ++ (t.parties.sort (· ≤ ·)).map (runAt t T δ r 0))
    (hnamed : ∀ b ∈ w₀.runs, b.own.1.named = fun _ => none) (hun : w.tables.lookup (rid₀ t T δ r) = none) :
    Half t T δ r (numbered t w₀.runs.length) 0 ∅ w := by
  refine ⟨fun j hj => ?_, fun b hb => ?_, fun h => by simp at h, fun _ => hun, fun i hi m hm s k hs hie => ?_⟩
  · have hmem : j ∈ t.parties.sort (· ≤ ·) := (mem_sort _).2 hj
    simp only [notMem_empty, if_false, hw, numbered]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_idxOf hmem]
    rfl
  · rw [hw, List.mem_append] at hb
    rcases hb with hb | hb
    · exact hnamed b hb
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
      obtain ⟨k, -, hr⟩ := runAt_zero t T δ r i
      rw [hr]; rfl
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    obtain ⟨k', hk', -⟩ := runAt_zero t T δ r i
    simp only [after, L, replies, List.map_nil, PartySteps.after_nil, hk', PartySteps.send.injEq] at hs
    rw [← hs.1] at hie; simp at hie
end MoulinMajority.Witness
