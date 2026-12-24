import Signer.TablesDef
import Signer.LazyDef
/-! Wrappers for the claims on the work of the reductions. -/
namespace MlDsa.Signer
open Skel Problems

/-- Asks at each listed point, and then aborts. -/
def asks {Q A α : Type} : List Q → Prog Q A α
  | [] => .fail
  | p :: l => .ask p fun _ => asks l
/-- Shows nothing at each command. After the forgery it asks the oracle at the points ps x and aborts. -/
def Once.asking {C : Type} (ps : Once.Setting → List XQ) (x : Once.Setting) (_ : List Modular.Fq) : Once.Wrapper C :=
  ⟨Unit, (), fun _ _ => .ret (.seen [], ()), fun _ => [], fun _ => asks (ps x)⟩
/-- The input of H made of the first bytes of the streams at the points l. -/
def firsts (l : List Quant.Cnt.Key) (sb : Sb) : XQ := hpt (l.map fun c => (sb c 0).val)
def Once.peek {C : Type} (l : List Quant.Cnt.Key) : Once.Setting → List Modular.Fq → Once.Wrapper C := asking fun x => [firsts l x.1.sb]
/-- Answers the first command by hash queries at the points ps, and aborts. -/
def Lazy.asking {X : Type} (ps : List XQ) : Lazy.Kind X :=
  ⟨fun _ => ⟨Unit, (), fun _ _ => asks (ps.map .xof)⟩, fun _ _ => .fail, fun _ _ _ => []⟩
end MlDsa.Signer
