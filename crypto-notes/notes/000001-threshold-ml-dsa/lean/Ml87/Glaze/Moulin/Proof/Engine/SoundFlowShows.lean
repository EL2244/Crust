import Ml87.Glaze.Moulin.Engine.Party
import Ml87.Glaze.Moulin.Proof.Engine.Old
-- A copy of `Moulin.Proof.Engine.SoundFlowShows`, cut to what is used here, with no constant changed.
open Shared.Circuit
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β : Type}

theorem leaf_run_bind {p : Steps G β} {f : β → Steps G α} {b : α} (hl : Leaf (p >>= f).run (some b)) :
    ∃ a, Leaf p.run (some a) ∧ Leaf (f a).run (some b) := by
  rw [OptionT.run_bind] at hl
  obtain ⟨o, ho, hl⟩ := leaf_bind.1 hl
  rcases o with _ | a
  · simp only [pure] at hl; exact absurd (leaf_pure.1 hl) (by simp)
  · exact ⟨a, ho, hl⟩
theorem leaf_run_pure {a b : α} (hl : Leaf (pure a : Steps G α).run (some b)) : b = a := by
  have := leaf_pure.1 hl; simpa using this
theorem leaf_shows (D : Scene G) (j : Party G) (σ : Var → Fq) (given : Dealt) (ok : Form → Prop) :
    ∀ (P : Rounds G β) (n : ℕ) (h : Heard G) (seen : List (Form × Fq)) (b : β) (h' : Heard G)
      (seen' : List (Form × Fq)), P.Within ok n → Leaf (D.shows j σ given P h seen).run (some (b, h', seen')) →
      ∃ zs, seen' = seen ++ zs ∧ zs.length ≤ n ∧ ∀ z ∈ zs, ok z.1
  | .done b0, n, h, seen, b, h', seen', _, hl => by
    rw [Scene.shows] at hl
    cases leaf_run_pure hl
    exact ⟨[], by simp, by simp, by simp⟩
  | .step toss say v k, n, h, seen, b, h', seen', hw, hl => by
    rw [Scene.shows] at hl
    dsimp only at hl
    obtain ⟨r, -, hl⟩ := leaf_run_bind hl
    obtain ⟨u, -, hl⟩ := leaf_run_bind hl
    obtain ⟨zs, rfl, hzs, hok⟩ := leaf_shows D j σ given ok _ _ _ _ b h' seen' (hw.2.2 _) hl
    refine ⟨v.zip r.body.vals ++ zs, by simp, ?_, ?_⟩
    · have := List.length_zip (l₁ := v) (l₂ := r.body.vals)
      have := hw.1
      simp only [List.length_append]; omega
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact hw.2.1 _ (List.of_mem_zip hz).1
      · exact hok z hz
end Moulin.Engine.Sound
