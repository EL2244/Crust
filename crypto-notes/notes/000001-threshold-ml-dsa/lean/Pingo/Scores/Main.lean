import Pingo.Scores.Statement
import Pingo.Scores.Proof.Rotations
import Pingo.Scores.Proof.Real

/-! # Pingo, the scores: the theorems -/
namespace Pingo.Scores

theorem rankUniform : RankUniform := Proof.rankUniform
theorem shellLargest : ShellLargest := Proof.shellLargest
theorem shellChance : ShellChance := Proof.shellChance
theorem edges : Edges := Proof.edges
theorem endsHold : Ends := Proof.ends'
theorem radius : Radius := Proof.radius
theorem latentDensity : LatentDensity := Proof.latentDensity
theorem latentFloor : LatentFloor := Proof.latentFloor
theorem dither : Dither := Proof.dither
theorem rounding : Rounding := Proof.rounding
theorem scoreLawHolds : ScoreLaw := Proof.scoreLaw'
theorem lazy : Lazy := Proof.lazy
theorem tiltedNonce : TiltedNonce := Proof.tiltedNonce
theorem realNonce : RealNonce := Proof.realNonce
theorem oneSigner : OneSigner := Proof.oneSigner
theorem factors : Factors := Proof.factors
theorem shown : Shown := Proof.shown
theorem weights : Weights := Proof.weights
theorem release : Release := Proof.release
theorem realRelease : RealRelease := Proof.realRelease
theorem independent : Independent := Proof.independent
theorem largest : Largest := Proof.largest'
theorem meanLack : MeanLack := Proof.meanLack
theorem lackFigures : LackFigures := Proof.lackFigures
theorem meets : Meets := Proof.meets
theorem fromRotations : FromRotations := Proof.fromRotations

end Pingo.Scores
