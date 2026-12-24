import TCB.Link
/-! # C in which signed arithmetic wraps around, as under `-fwrapv` -/
namespace PQ.Port
open NistP.Edge

def wrapCode : Code → Code
  | .bin o t a b => .bin o (wrapTy o t) (wrapCode a) (wrapCode b)
  | .set x a => .set x (wrapCode a)
  | .cast s t a => .cast s t (wrapCode a)
  | .load n a => .load n (wrapCode a)
  | .alloca a => .alloca (wrapCode a)
  | .ret a => .ret (wrapCode a)
  | .step n t a b => .step n t (wrapCode a) (wrapCode b)
  | .narrow a b => .narrow (wrapCode a) (wrapCode b)
  | .store n a b => .store n (wrapCode a) (wrapCode b)
  | .scope x a n b => .scope x (wrapCode a) n (wrapCode b)
  | .seq a b => .seq (wrapCode a) (wrapCode b)
  | .loop a b => .loop (wrapCode a) (wrapCode b)
  | .call a b => .call (wrapCode a) (wrapCode b)
  | .arg a b => .arg (wrapCode a) (wrapCode b)
  | .copy o a b c => .copy o (wrapCode a) (wrapCode b) (wrapCode c)
  | .fill a b c => .fill (wrapCode a) (wrapCode b) (wrapCode c)
  | .ite a b c => .ite (wrapCode a) (wrapCode b) (wrapCode c)
  | .apart a b c d => .apart (wrapCode a) (wrapCode b) (wrapCode c) (wrapCode d)
  | c => c

def wrapped (P : Program) : Program := { P with funcs := P.funcs.map fun e => (e.1, { e.2 with body := wrapCode e.2.body }) }

end PQ.Port
