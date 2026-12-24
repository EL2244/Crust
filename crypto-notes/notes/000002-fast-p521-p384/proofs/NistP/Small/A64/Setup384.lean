import NistP.Small.A64.CodeL384
import NistP.Small.A64.CodeL384s
import NistP.Small.Check.A64Whole
import NistP.Small.A64.Code384
import NistP.Small.Words.Signed
namespace NistP.Small.A64
open Isa

def field384 : Field := field "384" params384.p params384.n
def field384s : Field := field "384s" params384.p params384.n
def le384 := neon384.le
def le384s := sve384.le
def setup384 : Setup := ⟨field384, field384.table f384 g384 l384, lanes384, signed384.scans, le384⟩
def setup384s : Setup := ⟨field384s, field384s.table f384 g384s l384s, fieldLanes 8, signed384.scans, le384s⟩

end NistP.Small.A64
