import Ml87.Glaze.Game.Statement.Sizes
import Ml87.Glaze.Game.Honest.Main
import Ml87.Glaze.Game.Witness.Specified
/-! # Each size of a key signs -/
namespace Glaze.Game.Witness
open Finset

theorem eachSizeSigns : EachSizeSigns := fun ρ h L a even d hd S id M hS ls last hl =>
  let ⟨r, _, sound⟩ := family_sound h L
  Honest.signs₃ (ρ.written L) _ _ _ ∅ ⟨S, id, 1, M⟩ last r h (familySizes.2.1 ρ h L) rfl sound
    ⟨hS.symm, (one_mul ρ.K).trans_lt (rows_block ρ h).2, (one_mul ρ.K).le, le_rfl, ls⟩ Nat.one_pos le_rfl hl (notMem_empty _) a even d hd

end Glaze.Game.Witness
