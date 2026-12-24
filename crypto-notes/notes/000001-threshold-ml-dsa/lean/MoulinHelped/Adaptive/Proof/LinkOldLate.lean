import MoulinHelped.Adaptive.Proof.LinkOldWave
/-! # Lemmas of the static proof, for the relation with real tags -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad] [MoulinHelped.Adaptive.Link.Side]
namespace MoulinHelped.Adaptive.Link
open Moulin.Proof.Box
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_call)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G}
  {l : List KeyState} {C : Crowd G} {j : Party G} {β : Type}
theorem less_share (t : Task G) (j : Party G) : (s.down γ l).share t j =
    (s.share t j).map fun y => if j ∈ t.parties then y - vanishing t.committee j • t.fullKey l else y := by
  have h (key : KeyInfo) : ((s.down γ l).stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2) =
      ((s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2)).map fun y => y - vanishing key.committee j • fullKey l key.keyNo := by
    rw [State.down, List.find?_map, Option.map_map, Option.map_map]
    refine Option.map_congr fun x hx => ?_
    have hp := List.find?_some hx
    simp only [comp, decide_eq_true_eq] at hp
    obtain ⟨rfl, rfl⟩ := hp; rfl
  rcases t with _ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
  · simp [State.share, Task.fullKey]
  all_goals
    unfold State.share; dsimp only; split_ifs with hj
    · rw [h]; rfl
    · rfl
theorem less_takes : (s.down γ l).takes = s.takes := by
  funext t j; rw [State.takes, less_share, Option.isSome_map]; rfl
theorem less_put (c : ℕ) (a : OnlineRun G) : (s.down γ l).put c (a.less γ) = (s.put c a).down γ l := by
  simp only [State.put, State.down, List.map_set]
end MoulinHelped.Adaptive.Link
