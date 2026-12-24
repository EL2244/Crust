import Refine.FrazilRobust.Proof.Profile.Facts
import Refine.Frazil.Proof.Profile.Levels
import Refine.Frazil.Proof.Commit.Chains
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Rust Refine.SeedEngine Refine.Frazil Refine.Frazil.Proof Classical
open _root_.MoulinTables (lead index)
open _root_.MoulinCores (Picked)

theorem rows_holds : Rows := ⟨fun _ => robust_iff, fun p h => ⟨h.served, h.bytes, by rw [h.lanes, h.heldBits, h.cells, h.ringBits, h.ringBits],
  fun _ a x ha hx => noise_spec p a x h.tabled ha (by rw [hx, h.cheaters])⟩⟩

/-- The known seeds and the level of the two rows that the other forms lack. -/
theorem leads : ∀ x ∈ threes.map (fun x => (x.1, x.2.1)) ++ [(4367, 392901316350), (170543, 393892486559)], (x.2 : ℝ) = 2 ^ 40 * lead x.1 := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact threes_hold y hy
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact lead_three 4367 392901316350 66090846567433 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact lead_three 170543 393892486559 412969732547071 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem levels_holds : Levels := by
  intro p h r
  have hp := h.tabled
  have k : known p = p.n.val.choose p.f.val - 1 := by rw [known, setCount, h.kind.2.2.2.2.1]
  have m := (hp.mem_firm h.firm.1).2
  rw [const_eq] at m
  have l := leads (known p, p.level.val) (k ▸ (by decide +kernel : ∀ x ∈ firmRows, (x.2.2.1.choose x.2.2.2.1 - 1, x.2.2.2.2.2[3]!) ∈
    threes.map (fun x => (x.1, x.2.1)) ++ [(4367, 392901316350), (170543, 393892486559)]) _ m)
  refine ⟨l, fun D => by rw [index_eq l, firstCell, h.cells]; rfl, ?_⟩
  obtain ⟨f0, f1, -⟩ := panel_facts hp
  obtain ⟨i, i1, i2, i3, i4⟩ := chain_place hp (a := 0) (by omega)
  obtain ⟨j, j1, j2, j3, j4⟩ := chain_place hp (a := 1) (by omega)
  have root (n : ℕ) (V : ℝ) : 2 ^ n * √V = √((2 ^ n) ^ 2 * V) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [← h.cheaters]
  have p0 : Picked (2 ^ 17 * √((r.smooth₁ + 32 * 1183 ^ 2) / (panelSize p 0 - p.cheaters.val : ℕ))) (noiseChain p 0) := by
    refine picked (by omega) (root _ _) ?_ (by omega) i3 i4
    have : ((panelSize p 0 - p.cheaters.val : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
    simp [r, spreadOf, scaleOf, h.ringBits, h.half, rowOf, h.kind.2.1, MoulinTables.Row.k₁, MoulinTables.Row.k₂, MoulinTables.Row.n,
      MoulinTables.Row.smooth₁, MoulinTables.Row.step₁, q]
    norm_num
  have p1 : Picked (2 ^ 16 * √((r.smooth₂ + 1200 ^ 2) / (panelSize p 1 - p.cheaters.val : ℕ))) (noiseChain p 1) := by
    refine picked (by omega) (root _ _) ?_ (by omega) j3 j4
    have : ((panelSize p 1 - p.cheaters.val : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
    simp [r, spreadOf, scaleOf, h.ringBits, h.half, rowOf, h.kind.2.1, MoulinTables.Row.k₂, MoulinTables.Row.n,
      MoulinTables.Row.smooth₂, MoulinTables.Row.step₂, q]
    norm_num
  have e0 : (noiseChain p 0).1 = i := by rw [noiseChain, chainTo_eq (by omega) i3 i4]
  have e1 : (noiseChain p 1).1 = j := by rw [noiseChain, chainTo_eq (by omega) j3 j4]
  exact ⟨⟨⟨e0 ▸ i1, e0 ▸ i2, (MoulinCores.ChainRows.Picked.le p0).1⟩, e1 ▸ j1, e1 ▸ j2, (MoulinCores.ChainRows.Picked.le p1).1⟩, p0, p1⟩

end Refine.FrazilRobust.Proof
