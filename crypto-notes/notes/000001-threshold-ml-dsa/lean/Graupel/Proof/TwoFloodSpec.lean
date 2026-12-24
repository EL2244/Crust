import Graupel.Proof.FloodSpec
noncomputable section
namespace Graupel.Proof.Two.Flood
open Classical Finset Common Real Graupel.Proof.Flood

def added : ℝ := 729 * 2 ^ (-122.55 : ℝ) + (2 ^ (-107 : ℝ) + 2 ^ (-110.09 : ℝ))
structure Small (w : ℝ) (a D : Fin 5 → Lane ℤ) (El Eb : ℝ) (n : Fin 5 → Lane ℝ) : Prop where
  mult : ∀ k c i, |a k c i| ≤ 384
  ternary : ∀ k c i, |D k c i| ≤ 1
  lane : ∀ k, (D k).real.sq ≤ w
  onL : |El| ≤ 2 ^ (-101.49 : ℝ)
  onB : |Eb| ≤ 24 * 2 ^ (-123 : ℝ)
  const : ∀ k, (n k).sq ≤ added ^ 2
def LockShift : Prop := ∀ a D El Eb n, Small 729 a D El Eb n → ∀ i, |2 ^ 11 * noise a D El Eb n i| ≤ 2 ^ (-43.63 : ℝ)
def Noises : Prop := (2 : ℝ) ^ (-120.5 : ℝ) + 7 * 2 ^ (-104.3 : ℝ) + 2 ^ (-142 : ℝ) + 2 / realQ ≤ 2 ^ (-101.49 : ℝ) ∧
  (q : ℝ) * 2 ^ (-121.5 : ℝ) ≤ 2 ^ (-93.3 : ℝ) ∧
  (2 : ℝ) ^ 8 * 769 ^ 4 * (2 ^ (-101.49 : ℝ) + 2 ^ (-122.55 : ℝ)) ≤ 2 ^ (-55.14 : ℝ) ∧
  2 ^ 8 * q * (49 * 42200 + 49 * 15 * √1280 / 2) / realQ ≤ 2 ^ (-114.8 : ℝ) ∧
  128 * √46080 * (√3 * 42200) ≤ 2 ^ (30.91 : ℝ)
end Graupel.Proof.Two.Flood
