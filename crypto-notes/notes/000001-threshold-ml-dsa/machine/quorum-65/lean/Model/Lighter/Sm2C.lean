import Model.Smooth.Widths2
/-! The check on the widths for any k and l, and its instances. -/
namespace Lighter.Sm2
open Sig Sm.W
def N2G (k σ mB m : Nat) : Nat := if 0 < kS σ m then 2 ^ 14 else num σ mB m ^ k
def D2G (k σ m : Nat) : Nat := if 0 < kS σ m then 2 ^ (27 * kS σ m) else DD ^ k
def chkG (k l σ₁ m₁ σ₂ m₂ X m : Nat) : Bool := okN σ₁ m₁ m && ok2 σ₂ m₂ m &&
  decide (cF 256 m * num σ₁ m₁ m ^ l * N2G k σ₂ m₂ m * (2 ^ X * 8192) ≤ wt m * (𝐪ₙ ^ m * DD) ^ l * D2G k σ₂ m)
theorem chk65 : ∀ i, i < 256 → chkG 6 5 70000 206 7800 171 2100 (i + 1) = true := by decide +kernel
theorem chk87 : ∀ i, i < 256 → chkG 8 7 69000 206 7000 169 2100 (i + 1) = true := by decide +kernel
theorem chk44 : ∀ i, i < 256 → chkG 4 4 14000 180 5000 164 2100 (i + 1) = true := by decide +kernel
end Lighter.Sm2
