import MoulinHelped.Adaptive.OnBytes.Witness.Spec
import Common.Threshold.Proof.Simulate
/-! # A first reply on unchanged ciphertexts passes the step that makes the keys -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ δ : Type}

/-- The code never refuses. -/
def Sure (p : W G β) : Prop := ∀ w, Leaves (fun r => r.1.isSome) (p w)
theorem Sure.pure (b : β) : Sure (G := G) (pure b) := fun _ => rfl
theorem Sure.bind {p : W G β} {f : β → W G γ} (h : Sure p) (h' : ∀ b, Sure (f b)) : Sure (p >>= f) := fun w => by
  refine Leaves.bind (h w) ?_
  rintro ⟨_ | b, w₁⟩ v
  · cases v
  · exact h' b w₁
theorem Sure.down (x : Vault G) : Sure (down x) := fun _ _ => rfl
theorem Sure.map {p : W G β} (f : β → γ) (h : Sure p) : Sure (f <$> p) := h.bind fun _ => .pure _
theorem Sure.need {c : Prop} (h : c) : Sure (G := G) (need' c) := by unfold need'; rw [if_pos h]; exact .pure _
theorem Sure.mapM {f : δ → W G β} : ∀ l : List δ, (∀ a ∈ l, Sure (f a)) → Sure (l.mapM f)
  | [], _ => .pure _
  | a :: l, h => by
    rw [List.mapM_cons]
    exact (h a List.mem_cons_self).bind fun _ => (Sure.mapM l fun b m => h b (List.mem_cons_of_mem _ m)).bind fun _ => .pure _
theorem unchangedPasses : UnchangedPasses := fun G k l x w h => by
  have ok : l.task.receivers = ∅ ∨ ∀ i ∈ (x.ps.filter fun ((_, j), ct) => ¬ ∃ b ∈ x.peerLink w j, b.parts = l.parts ∧ (b.sent l.party).1 = ct).map (·.1.2),
      i ∈ w.fallen := .inr fun i m => by
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
    obtain ⟨m₁, m₂⟩ := List.mem_filter.1 my
    exact (h y m₁).2.resolve_right (by simpa using m₂)
  show Sure (l.keyed k x w)
  unfold Link.keyed
  dsimp only
  split_ifs
  all_goals
    refine Sure.bind (by first | exact .pure _ | exact .down _) fun y => (Sure.need ok).bind fun _ => (Sure.mapM _ fun a m => ?_).bind fun _ =>
      (Sure.mapM _ fun _ _ => .map _ (.down _)).bind fun _ => .pure _
    exact (Sure.need (h a m).1).bind fun _ => .map _ (.down _)
end MoulinHelped.Adaptive.OnBytes.Witness
