import Refine.GlazeLevers.Statement.Coin
import Refine.GlazeLevers.Proof.Coin.Facts
/-! # Lengths of shares and claims -/
namespace Refine.GlazeLevers.Lanes
variable {y : Lanes} {L : Layout}
theorem differences_length : (y.differences L).length = 5 * L.squares := by simp [differences, List.length_flatMap]; omega
theorem shares_length (a) : (y.shares L a).length = 5 * L.squares := by rw [shares, List.length_map, differences_length]
theorem claims_few (g : L.Good) (h : y.Fits L) (spare df lam lk) : GlazeLasting.Check.Few (y.claims L spare df lam lk) := by
  have := g.squares_le
  refine ⟨by simp [claims, differences_length]; omega, fun c hc => ?_⟩
  simp only [claims, List.mem_append, List.mem_map, List.mem_ofFn] at hc
  rcases hc with (⟨⟨d, i⟩, m, rfl⟩ | ⟨j, rfl⟩) | ⟨l, -, rfl⟩
  · simp only [differences] at m
    obtain ⟨l, hl, s, hs, rfl⟩ := by simpa only [List.mem_flatMap, List.mem_map, List.mem_range] using List.fst_mem_of_mem_zipIdx m
    obtain ⟨-, -, five, each⟩ := h
    obtain ⟨a, -, -, -, b⟩ := each y.lanes[l]! (by rw [getElem!_pos y.lanes l (by omega)]; exact List.getElem_mem _)
    have := (b y.lanes[l]!.forms[s]! (by rw [getElem!_pos y.lanes[l]!.forms s (by omega)]; exact List.getElem_mem _)).1
    simp only [List.length_cons, List.length_map]; omega
  · simp
  · simp [equation]; omega
end Refine.GlazeLevers.Lanes
