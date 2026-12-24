import Lang.Syntax
/-! The static check on which the printers rest: every value fits its static width, variables are assigned before use in the
scopes of C and Rust, written arrays are not aliased, and names are unambiguous. -/
namespace Threshold.Lang

deriving instance BEq for Table, Expr, Slice, Var, Arr, Head, Stmt, Proc

def W.max (a b : W) : W := if a.bits ≤ b.bits then b else a
def W.least (n : Nat) : W := if n < 2 ^ 8 then .u8 else if n < 2 ^ 16 then .u16 else if n < 2 ^ 32 then .u32 else .u64
def Op.isCmp : Op → Bool | .lt | .le | .eq | .ne => true | _ => false
def Op.isShift : Op → Bool | .shl | .wshl | .shr | .rotl => true | _ => false

def Head.var (h : Head) (x : Nat) : Var := h.vars.getD x ⟨"", .u64, .sec⟩
def Head.arr (h : Head) (a : Nat) : Arr := (h.params ++ h.locals).getD a ⟨"", .u8, .sec, none, false⟩
def Head.writable (h : Head) (a : Nat) : Bool := h.params.length ≤ a || (h.arr a).out

/-- A bound on the value: it is below 2^width. -/
def Expr.width (h : Head) : Expr → W
  | .lit n => .least n
  | .var x => (h.var x).w
  | .len _ => .u64
  | .get a _ => (h.arr a).w
  | .tab T _ => T.w
  | .bin op w _ _ => if op.isCmp then .u8 else w
  | .sel _ a b => (a.width h).max (b.width h)
  | .low w _ | .fit w _ => w

abbrev Chk := Except String
def need (b : Bool) (h : Head) (msg : String) : Chk Unit := if b then pure () else throw s!"{h.name}: {msg}"
def isArr (h : Head) (a : Nat) : Chk Unit := need (a < h.params.length + h.locals.length) h s!"no array {a}"
def narrower (h : Head) (e : Expr) (w : W) : Chk Unit := need ((e.width h).bits ≤ w.bits) h "a value is wider than its place"

/-- The printers form other names with these endings. -/
def goodName (n : String) : Bool :=
  n.toList.all (fun c => c.isAlphanum || c == '_') && n.front.isAlpha && !["", "len", "end"].contains n &&
    !["_", "_len", "_end", "_body"].any (n.endsWith ·)

/-- sc: the variables that can be read here. -/
def Expr.wf (h : Head) (sc : List Nat) : Expr → Chk Unit
  | .lit n => need (n < 2 ^ 64) h "literal too large"
  | .var x => need (sc.contains x) h s!"{(h.var x).name} is read outside its scope"
  | .len a => isArr h a
  | .get a i => do isArr h a; i.wf h sc
  | .tab T i => do need (T.data.toList.all (· < T.w.lim) && goodName T.name) h s!"table {T.name}: bad name or width"; i.wf h sc
  | .bin op w a b => do a.wf h sc; b.wf h sc; narrower h a w; narrower h b (if op.isShift then .u64 else w)
  | .sel c a b => do c.wf h sc; a.wf h sc; b.wf h sc
  | .low _ e | .fit _ e => e.wf h sc

def Slice.wf (h : Head) (sc : List Nat) (w : W) (written : Bool) (x : Slice) : Chk Unit := do
  isArr h x.a; x.off.wf h sc; x.len.wf h sc
  need ((h.arr x.a).w == w) h s!"array {(h.arr x.a).name} has another width"
  need (!written || h.writable x.a) h s!"array {(h.arr x.a).name} is read-only"

/-- An assignment; the first one in a block declares the variable to the end of the block. -/
def assign (h : Head) (ix sc : List Nat) (x : Nat) (w : W) : Chk (List Nat) := do
  need (x < h.vars.length && !ix.contains x && w.bits ≤ (h.var x).w.bits) h s!"bad assignment to {(h.var x).name}"
  pure (if sc.contains x then sc else x :: sc)

def Head.wf (h : Head) : Chk Unit := do
  let names := h.vars.map (·.name) ++ (h.params ++ h.locals).map (·.name)
  need (names.eraseDups.length == names.length && h.nargs ≤ h.vars.length) h "names repeat"
  need ((h.name :: names).all goodName) h "bad name"
  need (h.locals.all (·.size.any (· < 2 ^ 32))) h "local array without size, or too long"

/-- top: in the body of an entry; ix: the indices of the loops around. The result is the scope after the statement. -/
def Stmt.wf (h : Head) (top : Bool) (ix sc : List Nat) : Stmt → Chk (List Nat)
  | .skip => pure sc
  | .seq a b => do b.wf h top ix (← a.wf h top ix sc)
  | .set x e => do e.wf h sc; assign h ix sc x (e.width h)
  | .put a i e => do Slice.wf h sc (h.arr a).w true ⟨a, i, e⟩; narrower h e (h.arr a).w; pure sc
  | .ite c a b => do c.wf h sc; let _ ← a.wf h top ix sc; let _ ← b.wf h top ix sc; pure sc
  | .for i lo hi body => do
    lo.wf h sc; hi.wf h sc
    need (i < h.vars.length && !sc.contains i && (h.var i).w == .u64) h s!"bad loop index {(h.var i).name}"
    let _ ← body.wf h top (i :: ix) (i :: sc); pure sc
  | .call g body res x args arrs => do
    g.wf
    res.wf g (← body.wf g false [] (List.range g.nargs))
    need (args.length == g.nargs && arrs.length == g.params.length) h s!"number of arguments of {g.name}"
    for (e, v) in args.zip g.vars do e.wf h sc; narrower h e v.w
    for (y, p) in arrs.zip g.params do
      y.wf h sc p.w p.out
      need (!p.out || (arrs.filter (·.a == y.a)).length == 1) h s!"{g.name} writes {(h.arr y.a).name}, which is passed twice"
    match x with
    | some x => assign h ix sc x (res.width g)
    | none => pure sc
  | .xof _ dst parts => do
    dst.wf h sc .u8 true; parts.forM (·.wf h sc .u8 false)
    need (parts.all (·.a != dst.a)) h "the output of xof shares its array with the input"; pure sc
  | .reveal x e => do e.wf h sc; assign h ix sc x (e.width h)
  | .reveals dst src => do
    let w := if (h.arr dst.a).w == .u32 then W.u32 else .u8
    dst.wf h sc w true; src.wf h sc w false; need (dst.a != src.a) h "reveal in place"; pure sc
  | .commit y z b => do
    y.wf h sc .u8 true; z.wf h sc .u8 false; Slice.wf h sc .u8 false ⟨b, .lit 0, .lit 0⟩
    need (top && y.a == 0 && b == 1 && (y.a != z.a || y == z)) h "commit in a procedure, or not of pub and sec"; pure sc
  | .reply a b => do a.wf h sc .u8 false; b.wf h sc .u8 false; need top h "reply in a procedure"; pure sc
  | .stop => do need top h "stop in a procedure"; pure sc

def Expr.tables : Expr → List Table
  | .lit _ | .var _ | .len _ => []
  | .get _ e | .low _ e | .fit _ e => e.tables
  | .tab T i => T :: i.tables
  | .bin _ _ a b => a.tables ++ b.tables
  | .sel c a b => c.tables ++ a.tables ++ b.tables

/-- The expressions of a statement, without those of called procedures. -/
def Stmt.exprs : Stmt → List Expr
  | .skip | .stop => []
  | .seq a b => a.exprs ++ b.exprs
  | .set _ e | .reveal _ e => [e]
  | .put _ i e => [i, e]
  | .ite c a b => c :: a.exprs ++ b.exprs
  | .for _ lo hi b => lo :: hi :: b.exprs
  | .call _ _ _ _ args arrs => args ++ arrs.flatMap fun y => [y.off, y.len]
  | .xof _ y ys => (y :: ys).flatMap fun y => [y.off, y.len]
  | .reveals y z | .reply y z | .commit y z _ => [y.off, y.len, z.off, z.len]

def add {α : Type} [BEq α] (l : List α) (x : α) : List α := if l.contains x then l else l ++ [x]

/-- The called procedures, each once, callees before callers, added to l. -/
def Stmt.procs (l : List Proc) : Stmt → List Proc
  | .seq a b | .ite _ a b => b.procs (a.procs l)
  | .for _ _ _ b => b.procs l
  | .call g body res .. => add (body.procs l) ⟨g, body, res⟩
  | _ => l

/-- A program that passed the check: tables, procedures (callees first) and entries. -/
structure Program where
  tables : List Table
  procs : List Proc
  entries : List Proc

/-- extra: procedures to print although no entry calls them. -/
def Program.check (entries : List Proc) (extra : List Proc := []) : Chk Program := do
  for p in entries do
    p.head.wf
    need (p.head.nargs == 0 && p.head.params.all (·.w == .u8) && p.head.params.map (·.out) == [true, true, false, false, false, false] &&
      p.res == .lit 0) p.head "an entry takes pub, sec (written), inp, msg, priv, coins, all of bytes, and has no result"
    let _ ← p.body.wf p.head true [] []
  for p in extra do
    p.head.wf
    p.res.wf p.head (← p.body.wf p.head false [] (List.range p.head.nargs))
  let procs := extra.foldl (fun l p => add (p.body.procs l) p) (entries.foldl (fun l p => p.body.procs l) [])
  let tables := ((procs ++ entries).flatMap fun p => (p.res :: p.body.exprs).flatMap (·.tables)).foldl add []
  let names := tables.map (·.name) ++ (procs ++ entries).map (·.head.name)
  if names.eraseDups.length != names.length then throw "two tables or procedures share a name"
  for p in procs ++ entries do
    let used := ((p.res :: p.body.exprs).flatMap (·.tables)).map (·.name) ++ (p.body.procs []).map (·.head.name)
    for n in p.head.vars.map (·.name) ++ (p.head.params ++ p.head.locals).map (·.name) do
      need (!used.contains n) p.head s!"the local name {n} hides a table or procedure"
  pure ⟨tables, procs, entries⟩

end Threshold.Lang
