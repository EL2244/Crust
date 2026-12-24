import Lang.CTo
import Lang.CStmt
/-! Statements of the language as statements of C. Lang/CRun proves that they have the same events. -/
namespace Threshold.Lang.C

def usesIo : Stmt → Bool
  | .seq a b | .ite _ a b => usesIo a || usesIo b
  | .for _ _ _ b | .call _ b .. => usesIo b
  | .reveal .. | .reveals .. | .commit .. | .reply .. => true
  | _ => false
def obj (h : Head) (sc : List Nat) (x : Nat) : Obj := ⟨name (h.var x).name, .of (h.var x).w, x, !sc.contains x⟩
def grow (sc : List Nat) (x : Nat) : List Nat := if sc.contains x then sc else x :: sc
def span (h : Head) (shown : Bool) (y : Slice) : Span := ⟨name (h.arr y.a).name, y.a, toC h true y.off, toC h true y.len, shown⟩
def arg (h : Head) (y : Slice) (p : Arr) : Span := match p.size with | some n => { span h false y with len := .lit n } | none => span h true y
def whole (h : Head) (a : Nat) : Span := span h true ⟨a, .lit 0, .len a⟩
/-- The type and the value of the result, if there is one. -/
def result (h : Head) (res : Expr) : Option (Ty × E) := if isLit 0 res then none else some (.of (res.width h), into h (res.width h) res)
def sig (g : Head) (body : Stmt) : Sig :=
  ⟨global g.name, usesIo body, (g.vars.take g.nargs).map (.of ·.w), g.params.map (·.out), g.vars.length, g.locals⟩
def fixed : Expr → Bool | .lit _ | .len _ => true | _ => false

/-- sc: the declared variables, before and after. -/
def toS (h : Head) (sc : List Nat) : Stmt → S × List Nat
  | .skip => (.skip, sc)
  | .stop => (.ret, sc)
  | .seq a b => let (x, sc) := toS h sc a; let (y, sc) := toS h sc b; (.seq x y, sc)
  | .set x e =>
    let u := update h (h.var x).w (fun a => sc.contains x && (Expr.var x).eqv a) e
    (.set (obj h sc x) u.1 u.2, grow sc x)
  | .put a i e =>
    let u := update h (h.arr a).w (Expr.get a i).eqv e
    (.put (name (h.arr a).name) (.of (h.arr a).w) a (toC h true i) u.1 u.2, sc)
  | .ite c a b => (.ite (toC h true c) (toS h sc a).1 (toS h sc b).1, sc)
  | .for i lo hi body => (.for (name (h.var i).name) i (toC h true lo) (toC h true hi)
      (if fixed hi then none else some ((h.var i).name ++ "_end")) (toS h (i :: sc) body).1, sc)
  | .call g body res x args arrs =>
    let c := fun dst => S.call (sig g body) (toS g (List.range g.nargs) body).1 (result g res) dst
      ((args.zip g.vars).map fun (e, v) => into h v.w e) ((arrs.zip g.params).map fun (y, p) => arg h y p)
    match x with
    | none => (c none, sc)
    | some x => (if isLit 0 res then .seq (c none) (.set (obj h sc x) none (.lit 0)) else c (some (obj h sc x)), grow sc x)
  | .xof d y ys => (.xof d (span h true y) (ys.map (span h true)), sc)
  | .reveal x e => (.reveal (obj h sc x) (toC h false e), grow sc x)
  | .reveals y z => (.reveals ((h.arr y.a).w == .u32) (span h true y) (span h true z), sc)
  | .commit y z b => (.seq (if y.a == z.a then .skip else .patch (span h true y) (span h true z)) (.commit (whole h y.a) (whole h b)), sc)
  | .reply y z => (.reply (span h true y) (span h true z), sc)

/-- The events of the printed entry, with and without what its text shows. -/
def timed (O : Oracle) (p : Proc) (ins : List Bytes) : Events := (toS p.head [] p.body).1.timed p.head.vars.length p.head.locals O ins
def events (O : Oracle) (p : Proc) (ins : List Bytes) : Events := noLeak (timed O p ins)

end Threshold.Lang.C
