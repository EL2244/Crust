import NistP.Vartime.Lattice.P384Fns
import NistP.Vartime.Lattice.P521Fns
/-! # The premise of `reduces` can be met: both tables are well formed -/
namespace NistP.Vartime.Lattice
open NistP.Word Isa.Word

theorem implemented : (∃ F, Implements F P384.code) ∧ ∃ F, Implements F P521.code :=
  ⟨⟨_, close_implements ⟨fun _ _ => [], fun _ _ => True⟩ _ (by decide +kernel)⟩, _, close_implements ⟨fun _ _ => [], fun _ _ => True⟩ _ (by decide +kernel)⟩

end NistP.Vartime.Lattice
