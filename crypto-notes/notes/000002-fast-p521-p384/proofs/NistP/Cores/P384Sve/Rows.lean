-- Split by tools-kernel/intree.py.
import Isa.Kernel.Eval
import NistP.Kernel.Ours
import NistP.Cores.P384Sve.Sides
import NistP.Cores.P384Neon.Rows
import NistP.Models.P384Sve.Progs
import NistP.Cores.P384Sve.RowsData
/-!
# P-384 in SVE lanes: the recoding of the scalar and the choice of the 64 rows of [k]P

A row holds `3 x`, and `9 n` or the complement of its limbs, which the sign makes up to the negative.
-/
set_option exponentiation.threshold 800
set_option maxRecDepth 4000
namespace NistP.Cores.P384Sve
open Isa NistP.Word Isa.Word NistP.Arith NistP.Shell NistP.Cores.P384Adx NistP.Cores.A64P384 NistP.Models.P384Sve
open NistP.Arith.Lanes (noSide)
open NistP.Cores.P384Neon (place digitAt digitAt_val scalar_in)

end NistP.Cores.P384Sve
