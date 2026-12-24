-- Split by tools-kernel/intree.py.
import Isa.Kernel.Eval
import NistP.Kernel.Ours
import NistP.Cores.P384Neon.Digits
import NistP.Cores.P521Neon.Rows
import NistP.Cores.P384Neon.RowsData
/-!
# P-384 in NEON lanes: the choice of the 64 rows of [k]P

A row holds `y - H` and `x`, where `2 H` has all limbs 1, so that the complement of the limbs negates `y`.
-/
set_option exponentiation.threshold 800
set_option maxRecDepth 4000
namespace NistP.Cores.P384Neon
open Isa NistP.Word Isa.Word NistP.Arith NistP.Arith.Lanes NistP.Shell NistP.Cores.P384Adx

end NistP.Cores.P384Neon
