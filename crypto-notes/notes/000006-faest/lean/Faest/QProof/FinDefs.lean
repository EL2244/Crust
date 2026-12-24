import Faest.QProof.Games
namespace Faest
open Prog Ctx
variable {C : Ctx} {α : Type}
/-- The final test makes no query to `H₃`. -/
def NoH3 (fin : α → C.View → Prog C.O Bool) : Prop := ∀ a v, (fin a v).AtMost (fun x : Query => x.tag = .H3) 0
/-- The final test depends on the view only as a set. -/
def SetFin (fin : α → C.View → Prog C.O Bool) : Prop := ∀ a v v', (∀ x, x ∈ v ↔ x ∈ v') → fin a v = fin a v'
end Faest
