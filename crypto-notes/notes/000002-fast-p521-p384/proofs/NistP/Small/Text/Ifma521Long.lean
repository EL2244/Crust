import NistP.Small.Text.Extends
import NistP.Small.Text.CoreNumbers521
import NistP.Small.Text.Ifma521Laws
import NistP.Small.Text.Wide521
/-! # Digests whose length does not fit a narrower integer -/
namespace NistP.Small.Text.Ifma521
variable [Routines]
open Isa Seam.Ifma521
set_option maxRecDepth 100000
set_option Elab.async false

/-- STATUS: function 2 of fastp.h over ifma521 answers as the specification says: cpu 3, length 256, work area 0 words before a cache line, output in own. -/
theorem function2_3_256_0_own : AnswersOver P521 (dump 3) (2 ^ (64 * 9) : ℕ) X86.formatIfma521 (written% (text 3 0 2 256 "own")) 2 256 :=
  answers' ok3 ((units_from C521.units_numbers)) Wide521.stocked Wide521.trees2_66 (by kernel_decide) (by covered (hunt 2 66))
/-- STATUS: function 2 of fastp.h over ifma521 answers as the specification says: cpu 3, length 2147483648, work area 0 words before a cache line, output in own. -/
theorem function2_3_2147483648_0_own : AnswersOver P521 (dump 3) (2 ^ (64 * 9) : ℕ) X86.formatIfma521 (written% (text 3 0 2 2147483648 "own")) 2 2147483648 :=
  answers' ok3 ((units_from C521.units_numbers)) Wide521.stocked Wide521.trees2_66 (by kernel_decide) (by covered (hunt 2 66))
/-- STATUS: function 2 of fastp.h over ifma521 answers as the specification says: cpu 3, length 4294967296, work area 0 words before a cache line, output in own. -/
theorem function2_3_4294967296_0_own : AnswersOver P521 (dump 3) (2 ^ (64 * 9) : ℕ) X86.formatIfma521 (written% (text 3 0 2 4294967296 "own")) 2 4294967296 :=
  answers' ok3 ((units_from C521.units_numbers)) Wide521.stocked Wide521.trees2_66 (by kernel_decide) (by covered (hunt 2 66))
/-- STATUS: function 2 of fastp.h over ifma521 answers as the specification says: cpu 3, length 18446744073709551615, work area 0 words before a cache line, output in own. -/
theorem function2_3_18446744073709551615_0_own : AnswersOver P521 (dump 3) (2 ^ (64 * 9) : ℕ) X86.formatIfma521 (written% (text 3 0 2 18446744073709551615 "own")) 2 18446744073709551615 :=
  answers' ok3 ((units_from C521.units_numbers)) Wide521.stocked Wide521.trees2_66 (by kernel_decide) (by covered (hunt 2 66))

end NistP.Small.Text.Ifma521
