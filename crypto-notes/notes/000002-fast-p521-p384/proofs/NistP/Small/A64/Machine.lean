import NistP.Small.Dump.Data
import NistP.Small.Check.A64Whole
import NistP.Kernel.For.WriterA64
import NistP.Small.A64.Only.Before
import NistP.Small.A64.Only.Under
import NistP.Small.A64.Only.Base
import NistP.Small.A64.Only.BaseBefore
import NistP.Small.A64.Only.BaseUnder
import NistP.Small.A64.Only.Machine0
import NistP.Small.A64.Only.Machine8
import NistP.Small.A64.Only.Machine16
import NistP.Small.A64.Only.Base0
import NistP.Small.A64.Only.Base8
import NistP.Small.A64.Only.Base16
/-! # The program, and the programs with only some of its instructions: those that may run before DIT holds, that do not clear it, that need no SVE, that a mode offers -/
namespace NistP.Small.A64
open Isa.Core Isa.X86
set_option maxRecDepth 100000

def modesWith (pairs : Nat) : List Mode := [0, 8, 16, 24].flatMap fun k => [(k + pairs, 0), (k + pairs, 1)]
def modes : List Mode := [modesWith 0, modesWith 256].flatten

end NistP.Small.A64
