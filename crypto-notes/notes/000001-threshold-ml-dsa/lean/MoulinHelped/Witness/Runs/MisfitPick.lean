import MoulinHelped.Witness.Runs.CorruptQuad
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped

theorem cover_nil {G : Setup} (z : Search G) (n : ℤ) (hn : 0 ≤ n) : z.cover [] n = some ∅ := by
  obtain ⟨h1, h2⟩ := z.least [] n
  cases hc : z.cover [] n with
  | none => exact absurd (h2 hc ∅ (by simp [IsCover])) (by simpa using hn)
  | some U =>
    have := (h1 U (by simp [hc])).1.2 ∅ (by simp [IsCover])
    simp only [card_empty, Nat.le_zero, card_eq_zero] at this
    rw [this]

theorem first3 : ((univ : Finset (Fin 4)).sort (· ≤ ·)).take 3 = [0, 1, 2] := by
  rw [Fin.sort_univ]; rfl

theorem pick_fresh (z : Search quad) :
    (({} : Selector quad).pick 0 z).2 = some (((univ : Finset (Party quad)) \ ∅).sort (· ≤ ·) |>.take (quad.threshold 0)) := by
  simp [Selector.pick, leave, among, apart, quad_on0]
  rw [cover_nil z _ (by simp [quad, Setup.minBatch])]
  rfl

end MoulinHelped.Witness
