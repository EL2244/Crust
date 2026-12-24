import Aggregate.Inner.Statement.Unpack

open Finset Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Iop.Decode

theorem P_eq : P = 69201603452929 := by decide +kernel

theorem modEq_P {a b : ℤ} (h : ∀ π < 2, a ≡ b [ZMOD qHalf π]) : a ≡ b [ZMOD P] :=
  (Int.modEq_and_modEq_iff_modEq_mul (by decide +kernel)).1 ⟨h 0 (by omega), h 1 (by omega)⟩

end Aggregate.Iop.Decode
