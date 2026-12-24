import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Deals
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Hears
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Lays
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Orders
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Others
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Plants
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Run
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Store
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Vow
/-! # Part (b) on real messages: the points and the commitment of h become real -/
namespace Graupel.Adaptive.Keygen.RoundsBack
namespace Guard
theorem speaks : Speaks fun ι => 23 ≤ ι ∧ ι ≤ 31 := fun Λ T N h loads E F U P d b o e y x keep fit zero k i r => by
  obtain r | r | r | r | r : (k.seats i).round = 23 ∨ (24 ≤ (k.seats i).round ∧ (k.seats i).round ≤ 28) ∨ (k.seats i).round = 29 ∨
    (k.seats i).round = 30 ∨ (k.seats i).round = 31 := by omega
  exacts [deals Λ T N h loads E F U P d b o e y x keep fit zero k i r, padded Λ T N h loads E F U P d b o e y x keep fit zero k i r,
    vows Λ T N h loads E F U P d b o e y x keep fit zero k i r, reveals Λ T N h loads E F U P d b o e y x keep fit zero k i r,
    storing Λ T N h loads E F U P d b o e y x keep fit zero k i r]
end Guard
theorem guards : Guards := Guard.guards_of Guard.lays Guard.plants (Guard.couples_of Guard.others (Guard.orders_of Guard.hears Guard.gathering Guard.speaks))
end Graupel.Adaptive.Keygen.RoundsBack
