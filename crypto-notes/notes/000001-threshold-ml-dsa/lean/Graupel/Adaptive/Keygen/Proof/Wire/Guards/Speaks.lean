import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Run
import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Hears
import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Deals
import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Vow
import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Store
/-! # From the game over three parts to the game over the tables: all orders -/
namespace Graupel.Adaptive.Keygen.Wire.Guard
theorem speaks : Speaks fun ι => 23 ≤ ι ∧ ι ≤ 31 := fun Λ T N h loads E F e P a b fit keep point k i r => by
  obtain r | r | r | r | r : (k.seats i).round = 23 ∨ (24 ≤ (k.seats i).round ∧ (k.seats i).round ≤ 28) ∨ (k.seats i).round = 29 ∨
    (k.seats i).round = 30 ∨ (k.seats i).round = 31 := by omega
  exacts [Deal.deals Λ T N h loads E F e P a b fit keep point k i r, padded Λ T N h loads E F e P a b fit keep point k i r,
    vows Λ T N h loads E F e P a b fit keep point k i r, reveals Λ T N h loads E F e P a b fit keep point k i r,
    storing Λ T N h loads E F e P a b fit keep point k i r]
theorem orders : Orders fun _ => True := orders_of hears Deal.gathers speaks
end Graupel.Adaptive.Keygen.Wire.Guard
