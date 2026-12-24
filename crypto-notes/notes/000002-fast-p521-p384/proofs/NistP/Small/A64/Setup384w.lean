import NistP.Small.A64.CodeL384w
import NistP.Small.A64.Setup384
import NistP.Small.A64.Code384w
namespace NistP.Small.A64

def field384w : Field := field "384w" params384.p params384.n
def scans384w : Scans := ⟨6, fun _ _ _ => 0, 0, 0, []⟩
def le384w := words384.le
def setup384w : Setup := ⟨field384w, field384w.table f384 g384w l384w, lanes384w, scans384w, le384w⟩

end NistP.Small.A64
