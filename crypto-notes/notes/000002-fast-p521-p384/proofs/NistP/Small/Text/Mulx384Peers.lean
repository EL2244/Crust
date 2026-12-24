import NistP.Small.Text.Extends
import NistP.Small.Text.CoreNumbers384
import NistP.Small.Text.Mulx384Laws
import NistP.Small.Text.Stock384
/-! # Peers with other stamps -/
namespace NistP.Small.Text.Mulx384
variable [Routines]
open Isa Seam.Mulx384
set_option maxRecDepth 100000
set_option Elab.async false

/-- STATUS: function 5 answers as the specification says where a peer that is not valid has the stamp with bit 16 flipped. -/
theorem stamp5_16 : AnswersOver P384 (dump 2) (2 ^ (64 * 6) : ℕ) formatMulx384 (written% (text 2 0 5 0 "own" s!"head[{stampAt}] ^ (uint64_t)1 << 16")) 5 0 :=
  answers' ok2 ((units_from C384.units_numbers)) Stock384.stocked Stock384.trees5_0 (by kernel_decide) (by covered (hunt 5 0))
/-- STATUS: function 5 answers as the specification says where a peer that is not valid has the stamp with bit 32 flipped. -/
theorem stamp5_32 : AnswersOver P384 (dump 2) (2 ^ (64 * 6) : ℕ) formatMulx384 (written% (text 2 0 5 0 "own" s!"head[{stampAt}] ^ (uint64_t)1 << 32")) 5 0 :=
  answers' ok2 ((units_from C384.units_numbers)) Stock384.stocked Stock384.trees5_0 (by kernel_decide) (by covered (hunt 5 0))
/-- STATUS: function 5 answers as the specification says where a peer that is not valid has the stamp with bit 63 flipped. -/
theorem stamp5_63 : AnswersOver P384 (dump 2) (2 ^ (64 * 6) : ℕ) formatMulx384 (written% (text 2 0 5 0 "own" s!"head[{stampAt}] ^ (uint64_t)1 << 63")) 5 0 :=
  answers' ok2 ((units_from C384.units_numbers)) Stock384.stocked Stock384.trees5_0 (by kernel_decide) (by covered (hunt 5 0))

end NistP.Small.Text.Mulx384
