import MoulinMajority.Sealed.Adaptive.Moves.Witness.Won
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Controls
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Voids
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Excuses
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Shown
import MoulinMajority.Sealed.Adaptive.Moves.Witness.ShownTags
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Near
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Signs
/-! # Witnesses and controls for key runs on bytes under the sealed layer with falls: the theorems -/
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Main
theorem fallShows : FallShows := Witness.fallShows
theorem movesAcrossFalls : MovesAcrossFalls := Witness.movesAcrossFalls
theorem chosenExists : ChosenExists := Witness.chosenExists
theorem chosenNear : ChosenNear := Witness.chosenNear
theorem signsAfterMove : SignsAfterMove := Witness.signsAfterMove
theorem met : Met := Witness.met
theorem canBeWon : CanBeWon := Witness.canBeWon
theorem canBeWonQuantum : CanBeWonQuantum := Witness.canBeWonQuantum
theorem pastBound : PastBound := Witness.pastBound
theorem needsHash : NeedsHash := Witness.needsHash
theorem needsSum : NeedsSum := Witness.needsSum
theorem needsKeys : NeedsKeys := Witness.needsKeys
theorem untrusted : Untrusted := Witness.untrusted
theorem spoilt : Spoilt := Witness.spoilt
theorem lasts : Lasts := Witness.lasts
theorem kemShown : KemShown := Witness.kemShown
theorem tagsOnBytes : TagsOnBytes := Witness.tagsOnBytes
theorem newExcuses : NewExcuses := Witness.newExcuses
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Main
