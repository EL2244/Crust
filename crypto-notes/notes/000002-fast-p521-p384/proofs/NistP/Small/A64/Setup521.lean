import NistP.Small.A64.CodeL521s
import NistP.Small.Check.A64Whole
import NistP.Small.A64.Code521
import NistP.Small.Words.Signed
namespace NistP.Small.A64
open Isa

def field521 : Field := field "521" params521.p params521.n
def field521s : Field := field "521s" params521.p params521.n
def le521 := neon521.le
def le521s := sve521.le
def setup521 : Setup := ⟨field521, field521.table f521 g521, lanes521, scans521, le521⟩
def setup521s : Setup := ⟨field521s, field521s.table f521 g521s l521s, fieldLanes 9, signed521.scans, le521s⟩

end NistP.Small.A64
