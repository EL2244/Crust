import Lang.RTo
/-! Statements of the language as statements of Rust. -/
namespace Threshold.Lang.Rust

/-- The statement calls out of the program. -/
def usesIo : Stmt → Bool
  | .seq a b | .ite _ a b => usesIo a || usesIo b
  | .for _ _ _ b | .call _ b .. => usesIo b
  | .xof .. | .reveal .. | .reveals .. | .commit .. | .reply .. => true
  | _ => false

/-- The variables assigned while in scope, and the scope after the statement. -/
def again (sc : List Nat) : Stmt → List Nat × List Nat
  | .seq a b => let (m, sc) := again sc a; let (m', sc) := again sc b; (m ++ m', sc)
  | .set x _ | .reveal x _ | .call _ _ _ (some x) .. => if sc.contains x then ([x], sc) else ([], x :: sc)
  | .ite _ a b => ((again sc a).1 ++ (again sc b).1, sc)
  | .for _ _ _ b => ((again sc b).1, sc)
  | _ => ([], sc)

def grow (sc : List Nat) (x : Nat) : List Nat := if sc.contains x then sc else x :: sc
def obj (h : Head) (muts sc : List Nat) (x : Nat) : Obj := ⟨name (h.var x).name, .of (h.var x).w, x, !sc.contains x, muts.contains x⟩
def isAll (h : Head) (y : Slice) : Bool := y.off == .lit 0 && (y.len == .len y.a || (h.arr y.a).size.any fun n => y.len == .lit n)
/-- The borrow of y for a parameter (out, size). Offsets and lengths that read an array in written are bound first. -/
def span (h : Head) (top : Bool) (written : List Nat) (out : Bool) (size : Option Nat) (y : Slice) : Span :=
  let early (e : Expr) := written.any (reads · e)
  ⟨(if top || y.a < h.params.length then "" else if out then "&mut " else "&") ++ name (h.arr y.a).name, y.a, out,
    if isAll h y && (size.isNone || size == (h.arr y.a).size) then .whole else size.elim .cut .part,
    toR h .u64 (early y.off) y.off, toR h .u64 (early y.len) y.len, early y.off, early y.len⟩
def whole (a : Nat) : Slice := ⟨a, .lit 0, .len a⟩
/-- The type and the value of the result, if there is one. -/
def result (h : Head) (res : Expr) : Option (Ty × E) := if res == .lit 0 then none else some (.of (res.width h), toR h (res.width h) false res)
def sig (g : Head) (body : Stmt) : Sig := ⟨name g.name, usesIo body, (g.vars.take g.nargs).map (.of ·.w), g.vars.length, g.locals⟩

/-- top: in an entry; muts: the variables that are assigned again; sc: the declared variables, before and after. -/
def toS (h : Head) (top : Bool) (muts sc : List Nat) : Stmt → S × List Nat
  | .skip => (.skip, sc)
  | .stop => (.ret, sc)
  | .seq a b => let (x, sc) := toS h top muts sc a; let (y, sc) := toS h top muts sc b; (.seq x y, sc)
  | .set x e =>
    let u := update h (h.var x).w (fun a _ => sc.contains x && a == .var x) e
    (.set (obj h muts sc x) u.1 u.2, grow sc x)
  | .put a i e =>
    let u := update h (h.arr a).w (fun c b => c == .get a i && !reads a b) e
    (.put (name (h.arr a).name) (.of (h.arr a).w) a (index i (toR h (i.width h) false i)) u.1 u.2, sc)
  | .ite c a b => (.ite (cond h c) (toS h top muts sc a).1 (toS h top muts sc b).1, sc)
  | .for i lo hi body => (.for (name (h.var i).name) i (toR h .u64 false lo) (toR h .u64 true hi) (toS h top muts (i :: sc) body).1, sc)
  | .call g body res x args arrs =>
    let written := ((arrs.zip g.params).filter (·.2.out)).map (·.1.a)
    (.call (sig g body) (toS g false (again (List.range g.nargs) body).1 (List.range g.nargs) body).1 (result g res) (x.map (obj h muts sc))
      ((args.zip g.vars).map fun (e, v) => toR h v.w false e) ((arrs.zip g.params).map fun (y, p) => span h top written p.out p.size y),
     x.elim sc (grow sc))
  | .xof d y ys => (.xof d (span h top [y.a] true none y) (ys.map (span h top [y.a] false none)), sc)
  | .reveal x e => (.reveal (obj h muts sc x) (toR h .u64 false e), grow sc x)
  | .reveals y z => (.reveals (if (h.arr y.a).w == .u8 then "reveal" else s!"reveal{(h.arr y.a).w.bits}")
      (span h top [y.a] true none y) (span h top [y.a] false none z), sc)
  | .commit y z b => (.seq (if y.a == z.a then .skip else .patch (span h top [y.a] true none y) (span h top [y.a] false none z))
      (.commit (span h top [y.a] true none (whole y.a)) (span h top [y.a] false none (whole b))), sc)
  | .reply y z => (.reply (span h top [] false none y) (span h top [] false none z), sc)

/-- The body of a procedure or an entry. -/
def bodyOf (p : Proc) (top : Bool) : S := (toS p.head top (again (List.range p.head.nargs) p.body).1 (List.range p.head.nargs) p.body).1
/-- The events of the printed entry, with and without what its text shows. -/
def timed (O : Oracle) (p : Proc) (ins : List Bytes) : Events := (bodyOf p true).timed p.head.vars.length p.head.locals O ins
def events (O : Oracle) (p : Proc) (ins : List Bytes) : Events := noLeak (timed O p ins)

end Threshold.Lang.Rust
