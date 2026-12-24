import Rime.Estimates.Repair.Proof.KeyGeneration.EndSort
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.«Sort»
open Classical Function Shared.Games Common
variable {G : Setting} {T : Signer G} {Γ : Type}
def sideCode (code : (β : Type) → β → Γ) : (z : _) → Aside T z → Γ
  | .inr (.inr (.pad _ j d)), y => code (Dig × (Fin (dealtBy j).length → Wide)) (d, y)
  | z, r => code (Aside T z) r
theorem coded' (T : Signer G) (ld : Party G) {j : ℕ} (l : width G ≤ j) (Γ : Type) [AddCommGroup Γ] (code : (β : Type) → β → Γ) :
    ((∀ x : Point G, Injective (code x.Ans)) → ∀ z, Injective (code (Aside T z)) → Injective (sideCode code z)) ∧
    Hop.Sorted Call.isOra Dealt.Call.isOra (fun x => code x.Reply) (fun y => code y.Reply) (sideCode code) (readsOf (T := T) ld) j := by
  refine ⟨fun h z one => ?_, fun t x hx => (sorts G T ld Γ (fun x => code x.Reply) (fun y => code y.Reply) (sideCode code)
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => ⟨0, fun _ => (zero_add _).symm⟩⟩ t x hx).imp id (Hop.Last.ends_mono · l)⟩
  rcases z with e | z | z
  · exact e.elim
  · exact one
  · cases z
    case pad V i d => exact fun a b e => congrArg Prod.snd (h (.image V i 0) (a₁ := (d, a)) (a₂ := (d, b)) e)
    all_goals exact one
end Rime.Estimates.Repair.Still.Keygen.«Sort»
