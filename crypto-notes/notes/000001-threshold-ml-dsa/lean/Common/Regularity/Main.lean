import Common.Regularity.Proof.Fourier
import Common.Regularity.Proof.Few
import Common.Regularity.Proof.FineMean
import Common.Regularity.Proof.FineEnv
/-! # The claims on the regularity of A y -/
namespace Common.Regularity.Main

theorem oneMatrix : OneMatrix := Regularity.oneMatrix
theorem pieces : Pieces := Regularity.pieces
theorem envY : EnvY := Regularity.envY
theorem envF : EnvF := Regularity.envF
theorem meanFine : MeanFine := ⟨fun A => (fineLe A).1, mean_fine_le fewSlots shapeF⟩
end Common.Regularity.Main
