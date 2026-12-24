import Rime.BoundSessions.Proof.Game.Sessions.CapsBase
import Rime.BoundSessions.Statement.Claims
open Common.Hop
namespace Rime.BoundSessions.Model
export Rime.Model (Counts Tests Output)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Caps

end Rime.BoundSessions.Model.Caps
noncomputable section
namespace Rime.BoundSessions.Model.Caps
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n}

def Grows (s s' : State ρ W) : Prop := s.runs.map (·.1) <+: s'.runs.map (·.1) ∧ s.log <:+ s'.log
theorem Grows.refl (s : State ρ W) : Grows s s := ⟨List.prefix_refl _, List.suffix_refl _⟩
theorem Grows.within {s s' : State ρ W} {k : Counts} {least : Prop} (h : Grows s s') (w : Within k least s') :
    Within k least s := by
  obtain ⟨⟨r, hr⟩, l, hl⟩ := h
  obtain ⟨a, ⟨j, hj, b, c⟩, d, e⟩ := w
  refine ⟨?_, ⟨j, hj, b, ?_⟩, ?_, fun gid => ?_⟩
  · have := congrArg List.length hr; simp at this; omega
  · rw [count_party] at c ⊢; rw [← hr, List.countP_append] at c; omega
  · rw [← hl, List.countP_append] at d; omega
  · obtain ⟨e₁, e₂⟩ := e gid
    rw [← hl, under_append] at e₁ e₂
    rw [List.countP_append] at e₁; rw [contents_append] at e₂
    exact ⟨by omega, (card_le_card subset_union_right).trans e₂⟩
theorem answer_grows (x : Tests) (y : Move ρ W) (s : State ρ W) : Leaves (fun r => Grows s r.2) (answer x y s) := by
  have same : Grows s s := Grows.refl s
  cases y with
  | name p => show Grows s _; split <;> exact same
  | start j =>
    simp only [answer]
    split
    · split
      · exact leaves_bind (leaves_true _) fun o _ => ⟨by simp, List.suffix_refl _⟩
      · exact same
    · exact same
  | deliver m r =>
    simp only [answer]
    split
    · next h => exact leaves_bind (leaves_true _) fun o _ => ⟨by rw [parties_set _ _ h], List.suffix_refl _⟩
    · exact same
  | recover j r =>
    simp only [answer]
    split
    · split
      · exact leaves_bind (leaves_true _) fun o _ => same
      · exact same
    · exact same
  | ack j gid =>
    simp only [answer]
    split
    · exact leaves_bind (leaves_true _) fun o _ => leaves_map _ fun _ => same
    · exact same
  | request m y =>
    simp only [answer]
    split
    · exact leaves_map _ fun _ => ⟨List.prefix_refl _, List.suffix_append _ _⟩
    · exact same
theorem answer_over (x : Tests) (k : Counts) (least : Prop) (y : Move ρ W) {s : State ρ W} (h : ¬ Within k least s) :
    Leaves (fun r => ¬ Within k least r.2) (answer x y s) :=
  by simpa using leaves_bind (P' := fun r => ¬ Within k least r.2) (f := pure) (answer_grows x y s) fun r g w => h (g.within w)
theorem final_over (k : Counts) (least : Prop) (weak : Bool) (f : Output ρ W × ℕ) {s : State ρ W} (h : ¬ Within k least s) :
    Leaves (· = false) (final k least weak f s) := by
  unfold final
  cases s.description with
  | none => exact rfl
  | some p =>
    refine leaves_bind (leaves_true _) fun o _ => ?_
    cases o with
    | none => exact rfl
    | some g => exact leaves_bind (leaves_true _) fun a _ => decide_eq_false fun w => h w.2.2.1
end Rime.BoundSessions.Model.Caps
