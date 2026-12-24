import SeedEngine.Proof.Game.MidSteps
/-! Small changes of state that keep the invariant. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

namespace Plain

theorem put_self {β : Type} (s : G.H → ℕ → β) (i : G.H) (n : ℕ) (b : β) : put s i n b i n = b := by simp [put]

theorem put_ne {β : Type} (s : G.H → ℕ → β) {i i' : G.H} {n n' : ℕ} (b : β) (ne : ¬ (i' = i ∧ n' = n)) :
    put s i n b i' n' = s i' n' := by
  unfold put
  by_cases hi : i' = i
  · subst hi
    rw [update_self, update_of_ne (fun e => ne ⟨rfl, e⟩)]
  · rw [update_of_ne hi]

/-- An entry that is handed in changes nothing else. -/
theorem give (hs : Inv X M m Γ none) (f : Option (G.Read → G.Entry)) :
    Inv X M (m.1, { m.2.1 with F := { m.2.1.F with entry := put m.2.1.F.entry i n f } }, m.2.2) Γ none where
  base := { hs.base with }
  run i' n' h hh := by
    obtain ⟨B, T, hB, hT, hr⟩ := hs.run i' n' h hh
    exact ⟨B, T, hB, hT, { hr with count := by simpa using hr.count }⟩
  idle := hs.idle
  name rid B hB := by
    obtain ⟨T, hT, hn⟩ := hs.name rid B hB
    exact ⟨T, hT, { hn with }⟩
  blank := hs.blank
  sent := hs.sent
  told := hs.told
  made := hs.made
  holds := hs.holds

/-- A run that is joining or live is over. -/
theorem ended (hs : Inv X M m Γ none) (hh : Γ.hist i n = some h) (hr : m.1.runs i n ≠ .over) :
    Inv X M ({ m.1 with runs := put m.1.runs i n .over },
      { m.2.1 with F := { m.2.1.F with stand := put m.2.1.F.stand i n .over } }, m.2.2) Γ none where
  base := { hs.base with }
  run i' n' h' hh' := by
    obtain ⟨B, T, hB, hT, hr⟩ := hs.run i' n' h' hh'
    refine ⟨B, T, hB, hT, { hr with count := by simpa using hr.count, state := ?_ }⟩
    by_cases e : i' = i ∧ n' = n
    · obtain ⟨rfl, rfl⟩ := e
      simp only [put_self]
      exact .inl trivial
    · simp only [put_ne _ _ e]
      exact hr.state
  idle i' n' hn := by
    have e : ¬ (i' = i ∧ n' = n) := by rintro ⟨rfl, rfl⟩; rw [hh] at hn; cases hn
    simp only [put_ne _ _ e]
    exact hs.idle i' n' hn
  name rid B hB := by
    obtain ⟨T, hT, hn⟩ := hs.name rid B hB
    refine ⟨T, hT, { hn with first := fun g ys e => ?_ }⟩
    obtain ⟨v, a1, a2, a3, a4, a5, a6, ⟨i', n', h', out, b1, b2, b3, b4⟩, a8⟩ := hn.first g ys e
    have ne : ¬ (i' = i ∧ n' = n) := by rintro ⟨rfl, rfl⟩; exact hr b3
    exact ⟨v, a1, a2, a3, a4, a5, a6, ⟨i', n', h', out, b1, b2, by simp only [put_ne _ _ ne]; exact b3,
      by simp only [put_ne _ _ ne]; exact b4⟩, a8⟩
  blank := hs.blank
  sent := hs.sent
  told := hs.told
  made := hs.made
  holds := hs.holds

end Plain

end SeedEngine.Proof.Game
