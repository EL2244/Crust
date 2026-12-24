import NistP.GoSmall.Asm.Products
import NistP.GoSmall.Asm.Turns.Checked
/-! # products, sum and move of trios_arm64.s, as linked -/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Core Isa.X86 Trace

variable {env : Env}

/-- STATUS: products384 does its task in constant time, on cores without (0) and with SVE2 (1), in the model's reading for any vector length. -/
theorem products384_ok : ∀ sve < 2, Loaded env (armFor sve) → Performs env (armFor sve) "Lgo_products384" (abi sve) trios384 params384.p "products"
  | 0, _, hl => products_ok hl lanes0 rfl (.inl rfl) multiplies0
  | 1, _, hl => products_ok hl lanes1 rfl (.inl rfl) multiplies1
/-- STATUS: products521 does its task in constant time, on cores without (0) and with SVE2 (1), in the model's reading for any vector length. -/
theorem products521_ok : ∀ sve < 2, Loaded env (armFor sve) → Performs env (armFor sve) "Lgo_products521" (abi sve) trios521 params521.p "products"
  | 0, _, hl => products_ok hl lanes2 rfl (.inr rfl) multiplies2
  | 1, _, hl => products_ok hl lanes3 rfl (.inr rfl) multiplies3
/-- STATUS: sum384 does its task, in constant time. -/
theorem sum384_ok (hl : Loaded env armv8) : Performs env armv8 "Lgo_sum384" bare trios384 params384.p "sum" := sum_ok hl lanes0 rfl (by decide) sums0
/-- STATUS: sum521 does its task, in constant time. -/
theorem sum521_ok (hl : Loaded env armv8) : Performs env armv8 "Lgo_sum521" bare trios521 params521.p "sum" := sum_ok hl lanes2 rfl (by decide) sums2
/-- STATUS: move384 does its task, in constant time. -/
theorem move384_ok (hl : Loaded env armv8) : Performs env armv8 "Lgo_move384" bare trios384 params384.p "move" := move_ok hl lanes0 rfl (by decide) moves0
/-- STATUS: move521 does its task, in constant time. -/
theorem move521_ok (hl : Loaded env armv8) : Performs env armv8 "Lgo_move521" bare trios521 params521.p "move" := move_ok hl lanes2 rfl (by decide) moves2

end NistP.GoSmall.Asm.Arm
