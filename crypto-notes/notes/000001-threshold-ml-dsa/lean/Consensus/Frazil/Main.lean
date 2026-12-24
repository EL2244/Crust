import Consensus.Frazil.Proof.Registration
import Consensus.Frazil.Proof.Chance
import Consensus.Frazil.Proof.Rate
import Consensus.Frazil.Proof.Client
/-! # Frazil beside consensus: the theorems -/
namespace Consensus.Frazil

theorem registers : Registration.Registers := Registration.registers_holds
theorem apart : Registration.Apart := Registration.apart_holds
theorem rare : Registration.Rare := Registration.rare_holds
theorem rareFigure : Registration.Figure := Registration.figure_holds
theorem count : Rate.One := Rate.one_holds
theorem countMany : Rate.Many := Rate.many_holds
theorem heights : Rate.Table := Rate.table_holds
theorem format : Format := format_holds
theorem client : Client := client_holds

end Consensus.Frazil
