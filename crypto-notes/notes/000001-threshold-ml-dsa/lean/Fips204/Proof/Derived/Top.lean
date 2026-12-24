import Fips204.Proof.Derived.Lazy
import Fips204.Proof.Derived.Hop
import Fips204.Proof.Derived.Ideal
import Fips204.Proof.Derived.Counts2
/-! # Derived and DerivedBack

Game 0 is the standard's game with H sampled lazily, which equals the mean over tables (Lazy). Game 1 answers the reads of
secrets with fresh draws (Hop). The ideal game is Game 1 with the standard's derived values read as uniform draws (Ideal).
The loss of Derived is the sum of the two steps' losses. -/
noncomputable section
namespace Fips204
open Common Derived

theorem loss_eq (G : Bytes → ℕ → Fin 256) (b : Bound) (qH qS : ℕ) :
    loss G b qH qS b.tries = idealLoss G b qH qS + hideLoss qH qS := by
  simp only [loss, idealLoss, hideLoss]; ring

theorem derived : Derived := by
  intro strong full G b qH qS B hb hs ht hB
  refine ⟨?_, Fips204.toReal_calls B hB⟩
  have hR := Fips204.toReal_calls B hB
  have h1 := ideal_le_game1 (strong := strong) qH qS B hb hs hB
  have h2 := Hops.hop strong full G ht hR
  rw [realChance_eq, loss_eq]
  have := (abs_le.1 h2).1
  linarith

theorem derivedBack : DerivedBack := by
  intro strong full G b qH qS B hb hs ht hB
  refine ⟨?_, Fips204.toIdeal_calls B hB⟩
  have h1 := game1_le_ideal (strong := strong) (full := full) (G := G) qH qS B hb hs hB
  have h2 := Hops.hop strong full G ht hB
  rw [realChance_eq, loss_eq]
  have := (abs_le.1 h2).2
  linarith

end Fips204
