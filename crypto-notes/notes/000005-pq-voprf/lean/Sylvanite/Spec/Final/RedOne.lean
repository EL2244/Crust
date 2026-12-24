import Sylvanite.Spec.Final.Server
/-! The one-key game to which unforgeability reduces. -/
namespace Sylvanite.Final.Scheme
open Model
variable {Q : Type} {R : Q → Type} {Leak : Type}

/-- The calls of the one-key game. -/
inductive One
  | eval (tag req : Bytes)
  | check (tag input out : Bytes)
  | upkeep

def One.srv : One → Srv
  | .eval t r => .eval 0 t r
  | .check t x y => .check 0 t x y
  | .upkeep => .upkeep 0

abbrev OneAdv (M : Model Q R) (Leak : Type) := List Leak × Option (Bytes × Bytes) →
  M.Adv One (fun q => q.srv.Ans Leak) (Bytes × List (Bytes × Bytes))

/-- One key from a fresh seed, made before anything else. `S.omuAdv (one A)` is the core of
unforgeability for adversaries without `value`, `session` and `start`, and in the classical model,
through the forger of RedForger, of all unforgeability and pseudorandomness. -/
def one {M : Model Q R} (A : OneAdv M Leak) : M.Adv Srv (Srv.Ans Leak) Forgery := do
  let k ← call (RG := Srv.Ans Leak) (.key none)
  (fun o => (0, o.1)) <$> wrap (fun q (u : Unit) => (·, u) <$> call (RG := Srv.Ans Leak) q.srv) (A k) ()

end Sylvanite.Final.Scheme
