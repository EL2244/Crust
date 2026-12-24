import Mathlib

namespace Shared.Mldsa

def q : ℤ := 8380417
def γ2 : ℤ := 261888

theorem q_eq : q = 32 * γ2 + 1 := by decide

end Shared.Mldsa
