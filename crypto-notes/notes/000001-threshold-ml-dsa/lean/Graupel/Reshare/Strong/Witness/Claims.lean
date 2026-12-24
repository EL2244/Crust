import Graupel.Reshare.Strong.Witness.Dealt
import Graupel.Reshare.Strong.Witness.Excuses
import Graupel.Reshare.Strong.Witness.Generated
import Graupel.Reshare.Strong.Witness.Honest
/-! # Graupel across resharing: the controls for the strong form by points, joined -/
namespace Graupel.Reshare.Strong.Control
theorem lists : OffWins ∧ TwiceLoses ∧ Beside := ⟨offWins, twiceLoses, beside⟩
theorem dealt : Dealt.Claims := ⟨Dealt.same, Dealt.plainWins, Dealt.onePoint, Dealt.excuses, Dealt.won, Dealt.twinsWin,
  Dealt.rejectedPicks, Dealt.truePicks, Dealt.honestLoses, Dealt.honestLost⟩
theorem generated : Generated.Claims :=
  ⟨Generated.same, Generated.plainWins, Generated.onePoint, Generated.excuses, Generated.won, Generated.twinsWin,
    Generated.picks⟩
end Graupel.Reshare.Strong.Control
