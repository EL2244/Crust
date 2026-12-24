import Sylvanite.Spec.Cost.Drive
import Sylvanite.Spec.Math.Cost.Law
/-! What the driver does after a step, `Env.next`, and the weight `wU` of table operations. -/
open Aeneas Aeneas.Std sylvanite_reduce
namespace Sylvanite.Cost
open Final Impl _root_.Sylvanite.Comp
variable {Q : Type} {R : Q → Type} (E : Env Q R) (P : Program)
/-- What the driver does after a step. -/
def Env.next (n : ℕ) : P.σ × act.Act → Comp Q R (Option (P.σ × List Bytes))
  | (s, .Draw k b) => do E.go P n s b (0#u8, []) (← E.words k.val)
  | (s, .Ask a) => do
    E.tick (size (ofMsg a))
    Env.andThen (E.ask (ofMsg a)) fun r => E.go P n s false (0#u8, r) []
  | (s, .Echo a) => E.go P n s false (0#u8, ofMsg a) []
  | (s, .Put b v) => Env.andThen (E.put (bytesV b.val) (blockV v)) fun _ => E.go P n s false (0#u8, []) []
  | (s, .Mark) => Env.andThen E.mark fun _ => E.go P n s false (0#u8, []) []
  | (s, .Undo) => Env.andThen E.undo fun _ => E.go P n s false (0#u8, []) []
  | (s, .Return a) => (fun _ => some (s, ofMsg a)) <$> E.tick (size (ofMsg a))

section table
variable {X : Type}
/-- The weight `c` of table operations, one for an oracle call. -/
abbrev wU (c : TOp → ℕ) : TOp ⊕ X → ℕ := Sum.elim c fun _ => 1

end table

end Sylvanite.Cost
