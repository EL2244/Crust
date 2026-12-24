import Rime.Counted.Proof.Library.Absorb.Base
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
namespace Cost.Circuit
open Shared.Games Shared.GamesRime Common Cost.Val Cost.Circuit.Ab
variable {A x y x' y' u u' : Ab} {w w' s s' i j k k' n l l' : ℕ}

instance : Wid (kn (num i)) i.size i.size := ⟨le_rfl, le_rfl⟩
instance : Wid (cell w s x y) w s := ⟨le_rfl, le_rfl⟩
instance (priority := 1100) : Txt (Ab.nat w s) (s + 3 + w / 2 ^ 64) := ⟨by simp only [txt, Val.size, Nat.size_zero]; omega⟩
instance (priority := 1100) : Wire (Ab.nat w s) (w + 2) := ⟨le_rfl⟩
instance : Live (reg w) := ⟨fun _ ⟨_, _, _, e⟩ => e ▸ rfl⟩

end Cost.Circuit
