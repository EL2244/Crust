import Rime.OpenForm.Proof.Plan
import Rime.Proof.Game.Face
/-! # The face on both hashes draws nothing, and answers a call of a hash from one cell -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Shared.Games Common Rime.Encoding
open Rime.Open (setting signer)
open Model (Drawless)
open Model.Small (drawless_each drawless_via hash_countable)
variable {ℓ : Line} {W : World ℓ.n}

theorem text_drawless (C : Whole.Coding (signer ℓ W)) (z) : Drawless (C.text z) := by cases z <;> exact fun _ => trivial
theorem bytes_drawless (C : Whole.Coding (signer ℓ W)) (z) : Drawless (Wide.bytes C z) := by
  cases z
  · exact fun _ => trivial
  · exact drawless_each fun _ => drawless_each fun _ _ => trivial
theorem steady (w : Wire (setting ℓ W)) : (shakes w).Steady := by
  refine ⟨?_, ?_, fun z => drawless_via (text_drawless _ z) (bytes_drawless _)⟩
  · rintro (_ | z)
    · exact inferInstanceAs (Countable Wide.Stream)
    · exact hash_countable _ z
  · rintro (_ | _) <;> exact fun _ => trivial
theorem hosts (w : Wire (setting ℓ W)) (x k least c o) : ∃ (z : (shakes w).Z) (m : (shakes w).V z → (shakes w).Rep o),
    ∀ s, (game x (shakes w) k least c).host (.inl o) s = .ask (.inr z) fun r => .ret (m r, s) := by
  rcases o with p | y
  · exact ⟨.inl p, id, fun _ => rfl⟩
  · exact ⟨.inr (.o y), Whole.shown _ false y, fun _ => rfl⟩
end Rime.Tie.OpenTie.Outer
