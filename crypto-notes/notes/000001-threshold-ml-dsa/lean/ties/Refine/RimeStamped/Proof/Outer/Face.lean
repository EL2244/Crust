import Refine.RimeStamped.Proof.Outer.Plan
import Rime.Mldsa87.Proof.Game.Face
/-! # The face on both hashes draws nothing, and answers a call of a hash from one cell -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Model
open Classical Shared.Games Common Rime.Mldsa87.Encoding
open MaskedForm.Model (Drawless)
open MaskedForm.Model.Small (drawless_via hash_countable shake_drawless)
variable {ρ : Row} {W : World ρ.n}

theorem text_drawless (C : Whole.Coding (signer ρ W)) (z) : Drawless (C.text z) := by cases z <;> exact fun _ => trivial
attribute [local irreducible] each Wide.expandA in
theorem bytes_drawless (C : Whole.Coding (signer ρ W)) (z) : Drawless (Wide.bytes C z) := by
  cases z with
  | o y => exact fun _ => trivial
  | a rho => exact shake_drawless C.L rho
theorem steady (w : Wire (setting ρ W)) (whole) : (shakes w whole).Steady := by
  refine ⟨?_, ?_, fun z => drawless_via (text_drawless _ z) (bytes_drawless _)⟩
  · rintro (_ | z)
    · exact inferInstanceAs (Countable Wide.Stream)
    · exact hash_countable _ z
  · rintro (_ | _) <;> exact fun _ => trivial
theorem hosts (w : Wire (setting ρ W)) (whole x k least c o) : ∃ (z : (shakes w whole).Z) (m : (shakes w whole).V z → (shakes w whole).Rep o),
    ∀ s, (game x (shakes w whole) k least c).host (.inl o) s = .ask (.inr z) fun r => .ret (m r, s) := by
  rcases o with p | y
  · exact ⟨.inl p, id, fun _ => rfl⟩
  · exact ⟨.inr (.o y), Whole.shown _ whole y, fun _ => rfl⟩
end Rime.Mldsa87.StampedTie.Model
