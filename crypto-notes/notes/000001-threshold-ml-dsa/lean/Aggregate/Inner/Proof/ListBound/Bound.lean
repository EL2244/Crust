import Mathlib

namespace Aggregate.Circuit.ListBound

def psi (D B : ℕ) : ℕ := 1 + (2 * D - 1) * (2 * B - 1) + 2 * (B - 2 * D - 1)

def mcaBound (n D A l B H : ℕ) : ℚ :=
  (2 * (B : ℚ) - 1) * H + l * ((n : ℚ) - D - 1) * B
    + ((n : ℚ) - D) / ((A : ℚ) - D) * (l * B + H * (psi D B : ℚ))

end Aggregate.Circuit.ListBound
