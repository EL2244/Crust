import Lang.Wf
import Lang.Trace
/-! What the printers need of the static check, as statements on the semantics: the definitions. -/
namespace Threshold.Lang

/-- e with a test at each node that the value fits its static width, and that the operands fit the width of the operation.
The length of an array of fixed size is its declared size. -/
def Expr.tight (h : Head) : Expr → Expr
  | .lit n => .fit (.least n) (.lit n)
  | .var x => .fit (h.var x).w (.var x)
  | .len a => .fit .u64 (match (h.arr a).size with | some n => .lit n | none => .len a)
  | .get a i => .fit (h.arr a).w (.get a (i.tight h))
  | .tab T i => .fit T.w (.tab T (i.tight h))
  | .bin op w a b => .fit (if op.isCmp then .u8 else w)
      (.bin op w (.fit w (a.tight h)) (.fit (if op.isShift then .u64 else w) (b.tight h)))
  | .sel c a b => .fit ((a.width h).max (b.width h)) (.sel (c.tight h) (a.tight h) (b.tight h))
  | .low w e => .low w (e.tight h)
  | .fit w e => .fit w (e.tight h)
def Slice.tight (h : Head) (x : Slice) : Slice := ⟨x.a, x.off.tight h, x.len.tight h⟩
/-- The same for statements, with a test that each stored value fits its place. -/
def Stmt.tight (h : Head) : Stmt → Stmt
  | .skip => .skip
  | .stop => .stop
  | .seq a b => .seq (a.tight h) (b.tight h)
  | .set x e => .set x (.fit (h.var x).w (e.tight h))
  | .put a i e => .put a (i.tight h) (.fit (h.arr a).w (e.tight h))
  | .ite c a b => .ite (c.tight h) (a.tight h) (b.tight h)
  | .for i lo hi b => .for i (lo.tight h) (hi.tight h) (b.tight h)
  | .call g b res x args arrs => .call g (b.tight g) (.fit (x.elim .u64 fun x => (h.var x).w) (res.tight g)) x
      ((args.zip g.vars).map fun (e, v) => .fit v.w (e.tight h)) (arrs.map (·.tight h))
  | .xof d y ys => .xof d (y.tight h) (ys.map (·.tight h))
  | .reveal x e => .reveal x (.fit (h.var x).w (e.tight h))
  | .reveals y z => .reveals (y.tight h) (z.tight h)
  | .commit y z b => .commit (y.tight h) (z.tight h) b
  | .reply y z => .reply (y.tight h) (z.tight h)
def Proc.tight (p : Proc) : Proc := { p with body := p.body.tight p.head }

def AllBelow (n : Nat) (l : List Nat) : Prop := ∀ x ∈ l, x < n
/-- Stores and replies are bytes, and revealed values are words. -/
def _root_.Threshold.Ev.Words : Ev Store → Prop
  | .commit s => AllBelow 256 s.1 ∧ AllBelow 256 s.2
  | .reply a b => AllBelow 256 a ∧ AllBelow 256 b
  | .reveal l => AllBelow (2 ^ 64) l
  | _ => True

/-- All values fit their declared widths, and all arrays have their declared sizes. -/
structure Typed (h : Head) (s : St) : Prop where
  var : ∀ x, s.var x < (h.var x).w.lim
  arr : ∀ a i, rd (s.arr a) i < (h.arr a).w.lim
  len : ∀ a, (s.arr a).size < 2 ^ 64
  size : ∀ a n, (h.arr a).size = some n → (s.arr a).size = n
/-- The states differ only in variables outside the scope sc. -/
structure InScope (sc : List Nat) (s t : St) : Prop where
  arrs : s.arrs = t.arrs
  nv : s.vars.size = t.vars.size
  var : ∀ x ∈ sc, s.var x = t.var x

end Threshold.Lang
