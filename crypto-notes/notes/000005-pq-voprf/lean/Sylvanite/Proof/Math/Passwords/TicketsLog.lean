import Sylvanite.Proof.Math.Passwords.Tickets
import Sylvanite.Proof.Math.Passwords.Bridge
/-! The number of purchases in a list of triples under a key and tag. -/
namespace Sylvanite.Pw
open Final hiding SimQ Fn Simulator
open Final.Model Final.Uc

/-- The purchases under a key and tag. -/
def bought (l : List Triple) (i : ℕ) (t : Bytes) : ℕ := l.countP fun p => (p.1, p.2.1) = (i, t)

end Sylvanite.Pw
