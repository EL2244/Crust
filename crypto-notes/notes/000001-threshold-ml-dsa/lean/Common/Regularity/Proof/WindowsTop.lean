import Common.Regularity.Proof.WindowsMean
import Common.Regularity.Proof.WindowsRuns
import Common.Regularity.Proof.WindowsPart
import Common.Regularity.Proof.WindowsDirichlet
/-! # The mean of the bound for windows, with no hypothesis -/
namespace Common.Regularity.Windows

theorem meanEta : MeanEta := meanEta_of runs partMean dirichlet

end Common.Regularity.Windows
