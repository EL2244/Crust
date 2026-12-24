import NistP.Small.Text.Extends
import NistP.Small.Text.CoreNumbers384
import NistP.Small.Text.Mulx384Laws
import NistP.Small.Text.Stock384
import NistP.Small.Text.Stock384x48
/-! # Digests whose length does not fit a narrower integer -/
namespace NistP.Small.Text.Mulx384
variable [Routines]
open Isa Seam.Mulx384
set_option maxRecDepth 100000
set_option Elab.async false

/-- STATUS: function 2 of fastp.h over mulx384 answers as the specification says: cpu 2, length 256, work area 0 words before a cache line, output in own. -/
theorem function2_2_256_0_own : AnswersOver P384 (dump 2) (2 ^ (64 * 6) : ℕ) formatMulx384 (written% (text 2 0 2 256 "own")) 2 256 :=
  answers' ok2 ((units_from C384.units_numbers)) Stock384.stocked Stock384.trees2_48 (by kernel_decide) (by covered (hunt 2 48))
/-- STATUS: function 2 of fastp.h over mulx384 answers as the specification says: cpu 2, length 65536, work area 0 words before a cache line, output in own. -/
theorem function2_2_65536_0_own : AnswersOver P384 (dump 2) (2 ^ (64 * 6) : ℕ) formatMulx384 (written% (text 2 0 2 65536 "own")) 2 65536 :=
  answers' ok2 ((units_from C384.units_numbers)) Stock384.stocked Stock384.trees2_48 (by kernel_decide) (by covered (hunt 2 48))
/-- STATUS: function 2 of fastp.h over mulx384 answers as the specification says: cpu 2, length 2147483648, work area 0 words before a cache line, output in own. -/
theorem function2_2_2147483648_0_own : AnswersOver P384 (dump 2) (2 ^ (64 * 6) : ℕ) formatMulx384 (written% (text 2 0 2 2147483648 "own")) 2 2147483648 :=
  answers' ok2 ((units_from C384.units_numbers)) Stock384.stocked Stock384.trees2_48 (by kernel_decide) (by covered (hunt 2 48))
/-- STATUS: function 2 of fastp.h over mulx384 answers as the specification says: cpu 2, length 4294967296, work area 0 words before a cache line, output in own. -/
theorem function2_2_4294967296_0_own : AnswersOver P384 (dump 2) (2 ^ (64 * 6) : ℕ) formatMulx384 (written% (text 2 0 2 4294967296 "own")) 2 4294967296 :=
  answers' ok2 ((units_from C384.units_numbers)) Stock384.stocked Stock384.trees2_48 (by kernel_decide) (by covered (hunt 2 48))
/-- STATUS: function 2 of fastp.h over mulx384 answers as the specification says: cpu 2, length 9223372036854775808, work area 0 words before a cache line, output in own. -/
theorem function2_2_9223372036854775808_0_own : AnswersOver P384 (dump 2) (2 ^ (64 * 6) : ℕ) formatMulx384 (written% (text 2 0 2 9223372036854775808 "own")) 2 9223372036854775808 :=
  answers' ok2 ((units_from C384.units_numbers)) Stock384.stocked Stock384.trees2_48 (by kernel_decide) (by covered (hunt 2 48))
/-- STATUS: function 2 of fastp.h over mulx384 answers as the specification says: cpu 2, length 18446744073709551615, work area 0 words before a cache line, output in own. -/
theorem function2_2_18446744073709551615_0_own : AnswersOver P384 (dump 2) (2 ^ (64 * 6) : ℕ) formatMulx384 (written% (text 2 0 2 18446744073709551615 "own")) 2 18446744073709551615 :=
  answers' ok2 ((units_from C384.units_numbers)) Stock384.stocked Stock384.trees2_48 (by kernel_decide) (by covered (hunt 2 48))
/-- STATUS: function 3 of fastp.h over mulx384 answers as the specification says: cpu 2, length 4294967296, work area 0 words before a cache line, output in own. -/
theorem function3_2_4294967296_0_own : AnswersOver P384 (dump 2) (2 ^ (64 * 6) : ℕ) formatMulx384 (written% (text 2 0 3 4294967296 "own")) 3 4294967296 :=
  answers' ok2 ((units_from C384.units_numbers)) Stock384x48.stocked Stock384x48.trees3_48 (by kernel_decide) (by covered (hunt 3 48))

end NistP.Small.Text.Mulx384
