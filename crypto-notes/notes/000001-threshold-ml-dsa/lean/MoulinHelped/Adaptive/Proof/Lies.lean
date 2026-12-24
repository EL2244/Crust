import MoulinHelped.Adaptive.Proof.LiesBack
import MoulinHelped.Adaptive.Proof.LiesGuard
import MoulinHelped.Adaptive.Proof.LiesGuardMeets
import MoulinHelped.Adaptive.Proof.LiesLink
import MoulinHelped.Adaptive.Proof.LiesMask
import MoulinHelped.Adaptive.Proof.LiesNice
import MoulinHelped.Adaptive.Proof.LiesNiceMirror
import MoulinHelped.Adaptive.Proof.LiesToll
import MoulinHelped.Adaptive.Proof.LiesTop
import MoulinHelped.Adaptive.Proof.LiesVerdict
import MoulinHelped.Adaptive.Proof.WrapBoth
/-! # A MAC or a verdict seldom misses a false value -/
namespace MoulinHelped.Adaptive
open Liar
theorem Liar.static [Bad] : Static := static_of factors named (couples guards) meets nices (ratio_of masksBoth verdicts)
/-- The bound on misses, given the bound on shares that disagree at some time. -/
theorem lies (ever : SplitsEver) : Lies := lies_of ever wrapsBoth Liar.static mirrors backs tolls
/-- Shares that disagree at the end have disagreed at some time. -/
theorem splits_of (ever : SplitsEver) : Splits := splits_of_ever ever
end MoulinHelped.Adaptive
