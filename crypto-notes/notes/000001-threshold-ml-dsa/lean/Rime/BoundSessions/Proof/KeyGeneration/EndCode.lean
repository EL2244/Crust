import Common.Hops.Statement.Solver
import Rime.BoundSessions.Proof.KeyGeneration.EndSort
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Last alone width)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Wide
export Rime.Wide (of read)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Keygen.«Sort»
open Classical Function Shared.Games Common
variable {G : Setting} {T : Signer G} {Γ : Type}
def sideCode (code : (β : Type) → β → Γ) : (z : _) → Aside T z → Γ
  | .inr (.inr (.pad _ j d)), y => code (Dig × (Fin (dealtBy j).length → Wide)) (d, y)
  | z, r => code (Aside T z) r
theorem coded' (T : Signer G) (C' : PieceSet G) (ld : Party G) {j : ℕ} (l : width G ≤ j) (Γ : Type) [AddCommGroup Γ] (code : (β : Type) → β → Γ) :
    ((∀ x : Point G, Injective (code x.Ans)) → ∀ z, Injective (code (Aside T z)) → Injective (sideCode code z)) ∧
    Sorted Call.isOra Dealt.Call.isOra (fun x => code x.Reply) (fun y => code y.Reply) (sideCode code) (readsOf (T := T) C' ld) j := by
  refine ⟨fun h z one => ?_, fun t x hx => (sorts G T C' ld Γ (fun x => code x.Reply) (fun y => code y.Reply) (sideCode code)
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => ⟨0, fun _ => (zero_add _).symm⟩⟩ t x hx).imp id (Last.ends_mono · l)⟩
  rcases z with e | z | z
  · exact e.elim
  · exact one
  · cases z
    case pad V i d => exact fun a b e => congrArg Prod.snd (h (.image V i 0) (a₁ := (d, a)) (a₂ := (d, b)) e)
    all_goals exact one
theorem coded (T : Signer G) (C' : PieceSet G) (ld : Party G) {j : ℕ} (l : width G ≤ j) :
    Coded Call.isOra Dealt.Call.isOra (readsOf (T := T) C' ld) j := fun Γ _ code =>
  ⟨sideCode code, fun h => (coded' T C' ld l Γ code).1 fun x => h (.ora (.h x)) rfl, (coded' T C' ld l Γ code).2⟩
end Rime.BoundSessions.Keygen.«Sort»
