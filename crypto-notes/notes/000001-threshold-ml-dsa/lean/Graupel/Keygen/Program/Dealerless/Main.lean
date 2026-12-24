import Graupel.Keygen.Program.Fixed.Main
import Graupel.Keygen.Program.Proof.Dealerless
import Graupel.Keygen.Whole.Main
/-! # Graupel with no dealer, on the lattice engine: top theorems -/
namespace Graupel.Keygen.Program.Dealerless.Main
open Program.Main (network_counts first_session)

theorem on_network : OnNetwork plain := onNetwork Program.Main.on_network @network_counts first_session Whole.Main.unforgeable
theorem on_wire : OnWire plain := onWire Fixed.Main.on_wire @Fixed.Main.counts first_session Whole.Main.unforgeable
theorem from_standard : FromStandard := fun x hx => have h := Whole.Main.from_standard x hx
  have both {b} (h : Holds b) : OnNetwork b ∧ OnWire b := ⟨onNetwork Program.Main.on_network @network_counts first_session h,
    onWire Fixed.Main.on_wire @Fixed.Main.counts first_session h⟩
  ⟨fun y hy => both (h.1 y hy), fun passes pre S a b => both (h.2 passes pre S a b)⟩
theorem counts : Counts := Dealerless.counts @network_counts @Fixed.Main.counts
end Graupel.Keygen.Program.Dealerless.Main
