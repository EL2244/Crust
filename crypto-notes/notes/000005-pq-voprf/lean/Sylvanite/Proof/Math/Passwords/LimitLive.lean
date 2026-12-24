import Sylvanite.Proof.Math.Passwords.LimitKit
import Sylvanite.Spec.Passwords.LimitClaims
/-! The numbers of the library's rate `PER_SERVER`: it gives a window, and the units it allows in a day and in a year. -/
namespace Sylvanite.Pw.Limit

/-- `PER_SERVER` of code/sylvanite, with times in milliseconds: 8 units in a day, 1464 in a year. -/
theorem per_server (t : ℕ) (h : t < 2 ^ 63) : Window (⟨4, 21600000⟩, ⟨4, 21600000⟩) t (t + 365 * 86400000) ∧
    units 1 ⟨4, 21600000⟩ 1 t (t + 86400000) = 8 ∧ units 1 ⟨4, 21600000⟩ 1 t (t + 365 * 86400000) = 1464 :=
  ⟨⟨by omega, by decide, by decide, by simp only; omega, by simp only; omega⟩, by simp [units, allowance],
    by simp [units, allowance]⟩

end Sylvanite.Pw.Limit
