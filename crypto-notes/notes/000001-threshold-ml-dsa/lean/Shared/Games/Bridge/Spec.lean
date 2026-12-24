import Common.Basic
import Common.Prog
open Common
noncomputable section
namespace Shared.Games.Groups
open Classical Finset Function
variable {Q α φ : Type} {R : Q → Type}

def Plain : Prog Q R α → Prop | .ret _ => True | .draw .. => False | .ask _ k => ∀ r, Plain (k r)

def le (n k : ℕ) : Bytes := List.ofFn fun i : Fin n => Fin.ofNat 256 (k / 256 ^ i.val)
def put (x : Bytes) : Bytes := le 8 x.length ++ x

end Shared.Games.Groups
