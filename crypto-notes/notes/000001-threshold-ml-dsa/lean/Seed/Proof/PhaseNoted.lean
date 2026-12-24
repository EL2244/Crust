import Seed.Proof.PhaseMove
/-! # What noting and catching up leave alone -/
noncomputable section
namespace Seed.Phase
open Classical Finset
variable {F : Type} [Field F] {τ : Types} (q : Plan F τ) (m : Member F τ) (x : Inbox F τ)

theorem split_noted : ∃ sn tw, noted q m x = { m with seen := sn, twice := tw } := by
  unfold noted
  split
  · split_ifs
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
theorem split_late (c s) : ∃ sn tw, late q m x c s = { m with seen := sn, twice := tw } := by
  unfold late
  split_ifs <;> exact ⟨_, _, rfl⟩
theorem split_late₂ (c s c' s') : ∃ sn tw, late q (late q m x c s) x c' s' = { m with seen := sn, twice := tw } := by
  obtain ⟨a, b, e⟩ := split_late q m x c s
  obtain ⟨a', b', e'⟩ := split_late q (late q m x c s) x c' s'
  exact ⟨a', b', by rw [e', e]⟩
theorem split_note₂ (c s c' s') : ∃ sn tw, note q (late q m x c s) x c' s' = { m with seen := sn, twice := tw } := by
  obtain ⟨a, b, e⟩ := split_late q m x c s
  exact ⟨_, _, by rw [e]; rfl⟩
theorem split_catchUp : ∃ J sn tw, catchUp q m x = { m with joins := J, seen := sn, twice := tw } ∧
    (m.joins.isSome → J = m.joins) := by
  unfold catchUp
  obtain ⟨a, b, e⟩ := split_note₂ q m x (.name (nameOf q m)) .join (.name (nameOf q m)) .decide
  dsimp only
  rw [e]
  split_ifs
  · exact ⟨_, a, b, rfl, fun _ => rfl⟩
  · generalize hn : ({ ({ m with seen := a, twice := b } : Member F τ) with joins := _ } : Member F τ) = n
    obtain ⟨a', b', e'⟩ := split_late₂ q n x (.run (runOf q n)) .deal (.run (runOf q n)) .state
    rw [e']
    obtain ⟨a'', b'', e''⟩ := split_note₂ q { n with seen := a', twice := b' } x
      (.counted (recorded q { n with seen := a', twice := b' })) .spread
      (.counted (recorded q { n with seen := a', twice := b' })) .gather
    rw [e'', ← hn]
    refine ⟨_, a'', b'', rfl, fun h => ?_⟩
    obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 h
    simp [hJ]
variable {q m} {H : Tables F τ} {e : Env F τ} {y : Step → F → Option (Got F τ)}
theorem Move.not_reveal {n s b ps sl} (h : Move q H e m y n s b ps sl) : m.last ≠ some .reveal := by
  intro a
  cases h
  case reveal t hl ht _ _ => cases a.symm.trans hl; cases ht
  case digits t _ _ hl ht _ _ _ _ => cases a.symm.trans hl; cases ht
  all_goals simp_all
end Seed.Phase
