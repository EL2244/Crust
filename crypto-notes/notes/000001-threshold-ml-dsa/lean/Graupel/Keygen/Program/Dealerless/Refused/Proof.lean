import Graupel.Keygen.Program.Dealerless.Refused.Statement
import Graupel.Keygen.Program.Dealerless.Main
import Graupel.Keygen.Whole.Refused.Main
/-! # The engine's claims hold for each later protocol -/
noncomputable section
namespace Graupel.Keygen.Program.Dealerless.Refused.Proof
open Classical Finset Common Whole
attribute [local irreducible] Law.Calls reduce Fixed.reduce
theorem onNetwork : OnNetwork := fun T N C loads E F ε R n A qH M s h0 hB hE h h' =>
  (Program.Main.on_network _ _ T N C R n A s).trans (step ((Program.Main.first_session ..).trans_le
    (Whole.Refused.unforgeable T N C loads E F ε _ qH M s.2.1 s.2.2.1 s.2.2.2 h0 hB hE
      (counted_of (Program.Main.network_counts _ _ T N C R n A _ false _ h) (Program.Main.network_counts _ _ T N C R n A _ true _ h')))))
theorem onWire : OnWire := fun T N C loads E F ε R n Γ Φ L A qH M m q s h0 hB hE a h h' =>
  (Fixed.Main.on_wire _ _ T N C R n Γ Φ L A m q s a).trans (add_le_add_left (step ((Program.Main.first_session ..).trans_le
    (Whole.Refused.unforgeable T N C loads E F ε _ qH M s.2.1 s.2.2.1 s.2.2.2 h0 hB hE
      (counted_of (Fixed.Main.counts _ _ T N C R n Γ Φ L A _ false _ h) (Fixed.Main.counts _ _ T N C R n Γ Φ L A _ true _ h'))))) _)
theorem counts : Counts := fun T N C loads E F R n qH M =>
  ⟨fun A h h' => (Whole.Refused.carries T N C loads E F _).2 qH M
      (counted_of (Program.Main.network_counts _ _ T N C R n A _ false _ h) (Program.Main.network_counts _ _ T N C R n A _ true _ h')),
   fun Γ Φ L A h h' => (Whole.Refused.carries T N C loads E F _).2 qH M
      (counted_of (Fixed.Main.counts _ _ T N C R n Γ Φ L A _ false _ h) (Fixed.Main.counts _ _ T N C R n Γ Φ L A _ true _ h'))⟩
end Graupel.Keygen.Program.Dealerless.Refused.Proof
