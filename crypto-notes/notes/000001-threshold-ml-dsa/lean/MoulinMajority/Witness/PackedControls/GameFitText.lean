import MoulinMajority.Proof.Packed.FlowAll
import MoulinMajority.Witness.Packed.Build
import MoulinMajority.Witness.PackedControls.WalkPlan
open Common
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Fit
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup}

theorem sentAt_entry' (t : Task G) (γ : ℕ → Broadcast G) (i : Party G) (n : ℕ) (o : PartyState G) (j j' : Party G) :
    ((sentAt t γ i n).body o).entry j = ((sentAt t γ i n).body o).entry j' := by
  obtain l | rfl | rfl | ⟨l, l'⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | l := flight_cases n
  · rw [sentAt_one l]; rfl
  · rfl
  · rfl
  · rw [sentAt_show l l']; dsimp only; split_ifs <;> rfl
  all_goals first | rfl | (rw [sentAt_lock l]; rfl)

def textCopy : Walk.Copy where
  mem := fun P t i => P.party t i
  sent := fun t γ i n => sentAt t γ i n
  stages := stages
  shape := fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  one := fun _ _ _ => sentAt_one le_rfl
  entry := fun t γ i n o j j' => sentAt_entry' t γ i n o j j'
  congr := fun _ _ _ i _ h => sentAt_congr i h
  causal := causal

variable {t : Task G} (r : ℕ → Broadcast G) (T : Table G) (K : Party G → Party G → PairStreams × PairStreams) (δ : Party G → ℕ → Pair)
theorem buildS_text (hC : G.corrupt = ∅) (hS : t.parties = univ) : ∀ n,
    Walk.buildS t r T K δ (fun _ _ _ => 0) (Walk.saidC t textCopy) (Walk.textGives t) n = Wit.build t r T δ n
  | 0 => by
    simp only [Walk.buildS, Wit.build]
    congr 1
    funext j
    simp [Walk.own₀C, Wit.own₀, Wit.honestT, hC]
  | n + 1 => by
    have ih := buildS_text hC hS n
    have hs : Walk.saidC t textCopy = fun γ o n j => said t γ o n j := by
      funext γ o n j; simp [Walk.saidC, textCopy, hS, said]
    simp only [Walk.buildS, Wit.build, ih]
    rw [hs]
    have hr : Walk.replyS t r (fun γ o n j => said t γ o n j) = Wit.replyOf t r := rfl
    have hf : ∀ γ o, Walk.fillS t (fun _ _ _ => 0) (fun γ o n j => said t γ o n j) (Walk.textGives t) γ o (n + 1) =
        Wit.fillOf t γ o (n + 1) := by
      intro γ o; funext j; simp only [Walk.fillS, Wit.fillOf, add_zero]; rfl
    rw [hr, hf]
end MoulinMajority.Packed.Ablation.Game.Fit
