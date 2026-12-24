import Graupel.Seeded.Proof.Check
import Graupel.Seeded.Proof.Decode
import Graupel.Seeded.Proof.Noise
/-! # Seeded Graupel: the theorems -/
namespace Graupel.Seeded.Main

theorem trueValues : TrueValues := Seeded.trueValues
theorem oneTranscript : OneTranscript := Seeded.oneTranscript
theorem checkedForm : CheckedForm := Seeded.checkedForm
theorem decodes : Decodes := Seeded.decodes
theorem pointSplits : PointSplits := Seeded.pointSplits
theorem takenIsOpened : TakenIsOpened := Seeded.takenIsOpened
theorem hiddenPiece : HiddenPiece := Seeded.hiddenPiece
theorem gateIsTrue : GateIsTrue := Seeded.gateIsTrue
theorem quorum : Quorum := Seeded.quorum
theorem noCheaperNoise : NoCheaperNoise := Seeded.noCheaperNoise

end Graupel.Seeded.Main
