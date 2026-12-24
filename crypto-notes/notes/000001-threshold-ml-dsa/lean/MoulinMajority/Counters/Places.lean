import MoulinMajority.Sealed.Adaptive.Layer
/-! # Each rounding candidate has a seed

Seeds are numbered below 64. A process starts only on a task that passes its tests; such a task has at most 64 candidates. -/
namespace MoulinMajority.Adaptive.Sealed
open Classical
/-- **Seeds.** On a task that passes its tests, a rounding party has one seed for each candidate. -/
theorem places_whole {G : Setup} (t : Task G) (h : t.Ok) (i : Party G) (hi : i ∈ t.rounders) :
    (places t i).map (·.1) = List.range t.candidates := by
  have hK : t.attempts ≤ 32 := by
    rcases t with _ | ⟨S, key, K, k, w⟩ | _
    exacts [Nat.zero_le _, h.2.2.2.2.1, Nat.zero_le _]
  have : t.candidates ≤ 64 := by unfold Task.candidates Task.audits; split_ifs <;> omega
  have all : ∀ n ≤ 64, ((List.finRange 64).filter (·.1 < n)).map (·.1) = List.range n := by decide +kernel
  rw [places, if_pos hi, all _ this]
end MoulinMajority.Adaptive.Sealed
