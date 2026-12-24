import NistP.Edge.Core
namespace NistP.Small.Reading
open NistP.Edge

/-- A static object of P begins with these words. -/
def starts (P : Program) (l : List Nat) : Bool := P.data.any fun d => (l.map fun x : Nat => Init.val 8 (.int x)).isPrefixOf d.2

end NistP.Small.Reading
