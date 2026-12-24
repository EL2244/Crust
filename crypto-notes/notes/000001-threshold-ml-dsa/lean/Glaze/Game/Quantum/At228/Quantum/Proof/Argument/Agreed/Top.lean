import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Plan
/-! # The board rarely differs: the parts give the claim -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able Single Takes binds notes upTo)
end Glaze.Game.At228.Argument
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open At228.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal

theorem agreed_of_parts (hS : Shifted) (hT : Tallied) (hE : Timely) (hL : Taped) (hF : Four') (hP : Priced) : Agreed := by
  intro Γ C cap q d h m 𝒟 row caps uses
  obtain ⟨δ₁, δ₂, δ₃, δ₄, e₁, e₂, e₃, e₄, cover⟩ := hF Γ
  have split (ω) {A B B' : Prop → Diary Γ → Prop → Prop} (i : ∀ a L e, A a L e → B a L e ∨ B' a L e) :
      fed C cap 𝒟 ω A ≤ fed C cap 𝒟 ω B + fed C cap 𝒟 ω B' := Env.pr_le_add_of_imp _ _ fun r _ => i _ _ _
  refine (hS Γ C cap q d h m 𝒟 row caps uses).trans ((split [] (B := fun a _ e => a ∧ ¬ e) (B' := fun _ _ e => e) fun _ _ _ => by tauto).trans
    (add_le_add (hL Γ C cap 𝒟 _ (2 ^ 12 * cap) _ fun ω hω => ?_) (hE Γ C cap q d h m 𝒟 (hT Γ C cap q d h m 𝒟 row caps uses))))
  have P := fun δ => hP Γ C cap q d h m 𝒟 row caps uses δ ω hω
  rw [← e₁, ← e₂, ← e₃, ← e₄]
  refine (split ω (B := fun a L e => (δ₁.Bad a L e ∨ δ₂.Bad a L e) ∨ δ₃.Bad a L e) (B' := δ₄.Bad) fun a L e k => ?_).trans
    (add_le_add ((split ω fun _ _ _ => id).trans (add_le_add ((split ω fun _ _ _ => id).trans (add_le_add (P δ₁) (P δ₂))) (P δ₃))) (P δ₄))
  by_cases hit : ∃ z, L.trail.Struck z
  · obtain ⟨z, hit⟩ := hit
    rcases cover z hit.1 with u | u | u | u
    exacts [.inl (.inl (.inl (.inl ⟨z, u, hit⟩))), .inl (.inl (.inr (.inl ⟨z, u, hit⟩))), .inl (.inr (.inl ⟨z, u, hit⟩)), .inr (.inl ⟨z, u, hit⟩)]
  · exact .inr (.inr ⟨k.1, k.2, hit⟩)

end Glaze.Game.At228.Quantum.Argument.Agree
