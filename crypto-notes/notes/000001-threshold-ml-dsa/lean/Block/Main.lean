import Block.Proof.Core.All
import Block.Proof.Second.Top
import Block.Proof.Composed
import Block.Proof.Wide
/-! # The theorems on blocks over ideal preprocessing, a trusted coin and ideal channels -/
namespace Block

theorem core_simulated : Core.Simulated := Core.simulated
theorem to_core : ToCore := toCore_holds
theorem online : Online := online_of toCore_holds Core.simulated
theorem reduction_counts : Counted := counted
theorem composes : Composes := composes_of online counted
theorem wide_signer : WideSigner := wideSigner
theorem secure : Lines := lines_of composes
theorem secure_wide : WideLines := wideLines_of composes wide_signer
theorem added_terms : Small := small
theorem in_numbers : Figure := figure_of secure secure_wide

end Block
