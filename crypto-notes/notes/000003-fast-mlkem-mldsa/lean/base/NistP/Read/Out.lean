import NistP.Read.Copy.ReadC
import NistP.Read.Copy.Switches
import NistP.Edge.System
/-! # The copy of the parser, on Lean's strings -/
namespace NistP.Read
namespace NistP.Edge
def Val.out : Val → _root_.NistP.Edge.Val
  | .int n => .int n | .ptr p => .ptr p | .fn f => .fn f.out | .unset => .unset
def Init.out : Init → _root_.NistP.Edge.Init
  | .val n v => .val n v.out | .pad n => .pad n
def Code.out : Code → _root_.NistP.Edge.Code
  | .unset => .unset | .num n => .num n | .fn f => .fn f.out | .glob g => .glob g | .get x => .get x | .set x e => .set x e.out
  | .bin o t a b => .bin o t a.out b.out | .cast s t a => .cast s t a.out | .step n t a b => .step n t a.out b.out
  | .narrow a b => .narrow a.out b.out | .load n a => .load n a.out | .store n a b => .store n a.out b.out
  | .copy o a b c => .copy o a.out b.out c.out | .fill a b c => .fill a.out b.out c.out | .apart a b c d => .apart a.out b.out c.out d.out
  | .alloca a => .alloca a.out | .scope x a n b => .scope x a.out n b.out | .seq a b => .seq a.out b.out | .ite a b c => .ite a.out b.out c.out
  | .loop a b => .loop a.out b.out | .brk => .brk | .cont => .cont | .ret a => .ret a.out | .call a b => .call a.out b.out
  | .nil => .nil | .arg a b => .arg a.out b.out | .stop => .stop
def Program.out (P : Program) : _root_.NistP.Edge.Program :=
  ⟨P.funcs.map fun f => (f.1.out, ⟨f.2.params, f.2.vars, f.2.body.out⟩), P.data.map fun d => (d.1, d.2.map Init.out)⟩
end NistP.Edge

open NistP.Edge.C in
/-- What the parser makes of a text, given in pieces, under the switches and with the headers that `c_program` uses. -/
def program (sw : _root_.String) (text : List _root_.String) : Option _root_.NistP.Edge.Program :=
  (reading (switches (.of sw)) ((.empty, .of text) :: _root_.NistP.Edge.C.system.map fun h => (.of h.1, .of [h.2]))).toOption.map (·.prog.out)

end NistP.Read
