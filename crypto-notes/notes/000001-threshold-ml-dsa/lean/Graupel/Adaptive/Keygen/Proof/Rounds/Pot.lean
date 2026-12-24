import MoulinUnaided.Statement.Tosses
import Common.Tools.Law
/-! # All rounds on real messages: what a call of the ideal tosses changes -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds
open Classical Function Common MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
variable {P : Plan} {z : State P}

/-- The commitments and the settled tosses are the same. -/
def Same (z z' : State P) : Prop := z'.vowed = z.vowed ∧ z'.done = z.done
theorem Same.trans {z' z'' : State P} (a : Same z z') (b : Same z' z'') : Same z z'' := ⟨b.1.trans a.1, b.2.trans a.2⟩
theorem hash_same {x r} (m : r ∈ (Tosses.hash x z).support) : Same z r.2 := by
  cases x <;> (obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact ⟨rfl, rfl⟩)
theorem total_same {s k r l a y} (m : y ∈ (total s k r l a z).support) : Same z y.2 := by
  induction l generalizing a z with
  | nil => rw [(PMF.mem_support_pure_iff ..).1 m]; exact ⟨rfl, rfl⟩
  | cons j l ih =>
    obtain ⟨x, hx, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    dsimp only at m
    split_ifs at m
    · exact (hash_same hx).trans (ih m)
    · rw [(PMF.mem_support_pure_iff ..).1 m]; exact hash_same hx
theorem expand_same {s a y} (m : y ∈ (expand s a z).support) : Same z y.2 := by
  obtain ⟨x, hx, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  split_ifs at m
  · obtain ⟨_, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact (hash_same hx).trans (hash_same hu)
  · rw [(PMF.mem_support_pure_iff ..).1 m]; exact hash_same hx
/-- A reader on the view of a settled toss gets its value or nothing. -/
theorem read_step {s k r y} (m : y ∈ (host false (.read s k r) z).support) :
    Same z y.2 ∧ ∀ v, z.done s = some (k, v) → y.1 = none ∨ y.1 = some v := by
  obtain ⟨x, hx, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  have same := total_same hx
  split at m
  · rw [(PMF.mem_support_pure_iff ..).1 m]; exact ⟨same, fun _ _ => .inl rfl⟩
  · rename_i k' v _ e
    rw [same.2] at e
    split_ifs at m with q
    · rw [(PMF.mem_support_pure_iff ..).1 m]
      exact ⟨same, fun v' e' => .inr (by cases e.symm.trans e'; rfl)⟩
    · exact ⟨same.trans (expand_same m), fun v' e' => by cases e.symm.trans e'; exact absurd rfl q⟩
  · rename_i e
    rw [same.2] at e
    exact ⟨same.trans (expand_same m), fun v' e' => nomatch e.symm.trans e'⟩
theorem reveal_step {s j k y} (plain : ∀ c, z.vowed (s, j) ≠ some (c, none)) (m : y ∈ (host false (.reveal s j k) z).support) : y.2 = z := by
  simp only [host] at m
  split at m
  · rw [(PMF.mem_support_pure_iff ..).1 m]
  · exact absurd ‹_› (plain _)
  · rw [(PMF.mem_support_pure_iff ..).1 m]
/-- A commitment is new or it was made before. It has no opening yet exactly if it is late. -/
theorem commit_step {s j y} (m : y ∈ (host false (.commit s j) z).support) : y.2.done = z.done ∧
    (∀ x, x ≠ (s, j) → y.2.vowed x = z.vowed x) ∧ (y.2.vowed (s, j) = z.vowed (s, j) ∧ z.vowed (s, j) ≠ none ∨
      z.vowed (s, j) = none ∧ ∃ o, y.2.vowed (s, j) = some (y.1, o) ∧ (o = none ↔ j ∈ P.late s)) := by
  simp only [host] at m
  split at m
  · rename_i e
    rw [(PMF.mem_support_pure_iff ..).1 m]; exact ⟨rfl, fun _ _ => rfl, .inl ⟨rfl, by simp [e]⟩⟩
  rename_i e
  by_cases q : j ∈ P.late s
  swap
  · rw [if_pos (.inr q)] at m
    obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨r, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨(hash_same hx).2, fun _ ne => update_of_ne ne .., .inr ⟨e, some r, update_self .., by simpa using q⟩⟩
  · rw [if_neg (by simpa using q)] at m
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨rfl, fun _ ne => update_of_ne ne .., .inr ⟨e, none, update_self .., by simpa using q⟩⟩
/-- The opening of the one late commitment, on a view that lists it, settles the toss. -/
theorem opening_step {s j k c v u y} (one : P.late s = {j}) (listed : P.list s k j = c) (m : y ∈ (opening s j k c v u z).support) :
    y.2.vowed (s, j) = some (c, some y.1) ∧ (∀ x, x ≠ (s, j) → y.2.vowed x = z.vowed x) ∧
      y.2.done s = some (k, v, if P.seeded s then u else default) ∧ ∀ x, x ≠ s → y.2.done x = z.done x := by
  obtain ⟨r, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  dsimp only
  rw [if_pos (by simp [one, listed])]
  exact ⟨update_self .., fun _ ne => update_of_ne ne .., by simp only [update_self], fun _ ne => by simp only [update_of_ne ne]⟩
end Graupel.Adaptive.Keygen.Rounds
