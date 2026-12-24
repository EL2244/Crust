import Lang.RStmt
import Lang.Wf
/-! The language as trees of Rust. Lang/RSound and Lang/RRun prove that values and events are the same. -/
namespace Threshold.Lang.Rust

def Ty.of : W → Ty | .u8 => .u8 | .u16 => .u16 | .u32 => .u32 | .u64 => .u64
def reserved : List String := ("as break const continue crate else enum extern false fn for if impl in let loop match mod move mut " ++
  "pub ref return self Self static struct super trait true type unsafe use where while async await dyn abstract become box do " ++
  "final macro override priv typeof unsized virtual yield try gen union io part part_mut cut cut_mut reveal reveal32 reveal64 patch take work Work procs wipe burn black_box " ++
  "below differ words core std Io Dom Some None Ok Err u8 u16 u32 u64 u128 usize i8 i16 i32 i64 bool").splitOn " " ++
  ["lt", "le", "eq", "ne", "sel", "mulhi", "fit"].flatMap fun f => [W.u8, .u16, .u32, .u64].map fun w => s!"{f}{w.bits}"
def name (n : String) : String := if reserved.contains n then n ++ "_" else n
def tableName (T : Table) : String := name T.name.toUpper

section
open E
def fn (n : String) (r : Ty) (ps : List (String × Ty × Bool)) (f : (Nat → E) → E) : Fn :=
  ⟨n, r, ps, f fun k => .var (ps.getD k ("", .u8, false)).1 (ps.getD k ("", .u8, false)).2.1 k⟩
def two (n : String) (r t : Ty) (f : E → E → E) : Fn := fn n r [("a", t, false), ("b", t, false)] fun v => f (v 0) (v 1)
def top (e : E) : E := cast .u8 false (bin .shr (hide e) (lit 63 none))
def below := two "below" .u8 .u64 fun a b => top (bin .or (bin .and (not a) b) (bin .and (not (bin .xor a b)) (bin .wsub a b)))
def differ := two "differ" .u8 .u64 fun a b => top (bin .or (bin .xor a b) (neg (bin .xor a b)))
def compare (o : Op) (w : W) : Fn :=
  let f (n : String) := two s!"{n}{w.bits}" .u8 (.of w)
  match o with
  | .lt => f "lt" fun a b => hide (below.app [into a, into b])
  | .le => f "le" fun a b => hide (bin .xor (lit 1 none) (below.app [into b, into a]))
  | .eq => f "eq" fun a b => hide (bin .xor (lit 1 none) (differ.app [into a, into b]))
  | _ => f "ne" fun a b => hide (differ.app [into a, into b])
def select (w : W) := fn s!"sel{w.bits}" (.of w) [("c", .u64, true), ("a", .of w, false), ("b", .of w, false)] fun v =>
  assert (bin .le (v 0) (lit 1 none)) (bin .xor (v 2) (bin .and (hide (neg (cast (.of w) false (v 0)))) (bin .xor (v 1) (v 2))))
def wide : W → Ty | .u8 => .u16 | .u16 => .u32 | .u32 => .u64 | .u64 => .u128
def mulhi (w : W) := two s!"mulhi{w.bits}" (.of w) (.of w) fun a b =>
  cast (.of w) false (bin .shr (bin .mul (cast (wide w) true a) (cast (wide w) true b)) (bits (.of w)))
def fit (w : W) := fn s!"fit{w.bits}" (.of w) [("x", .u64, true)] fun v =>
  assert (bin .le (v 0) (cast .u64 true (max (.of w)))) (cast (.of w) false (v 0))
end

def isLit : Expr → Bool | .lit _ => true | _ => false
def widen (v w : W) (e : E) : E := if v == w then e else .from (.of w) e
def plain : Op → B
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .rem | .shl | .wshl => .shl | .shr => .shr | .and => .and
  | .xor => .xor | .or => .or | .wadd => .wadd | .wsub => .wsub | .wmul => .wmul | .lt => .lt | .le => .le | .eq => .eq | .ne => .ne
  | .rotl | .mulhi => .rotl
def index (i : Expr) (e : E) : E := if isLit i then e else .cast .usize false e

/-- The value of e with type w (at least the width of e); typed: a literal must carry its type. -/
def toR (h : Head) (w : W) (typed : Bool) : Expr → E
  | .lit n => .lit n (if typed then some (.of w) else none)
  | .var x => widen (h.var x).w w (.var (name (h.var x).name) (.of (h.var x).w) x)
  | .len a => match (h.arr a).size with
    | some n => .lit n (some (.of w))
    | none => .cast .u64 false (.len (name (h.arr a).name) a)
  | .get a i => widen (h.arr a).w w (.get (name (h.arr a).name) (.of (h.arr a).w) a (index i (toR h (i.width h) false i)))
  | .tab T i => widen T.w w (.tab (tableName T) (.of T.w) T.data (index i (toR h (i.width h) false i)))
  | .sel c a b => (select w).app [toR h (c.width h) true c, toR h w false a, toR h w false b]
  | .low v e => widen v w (if (e.width h).bits ≤ v.bits then toR h v true e else .cast (.of v) false (toR h (e.width h) true e))
  | .fit v e => widen v w (if (e.width h).bits ≤ v.bits then toR h v true e else (fit v).app [toR h (e.width h) true e])
  | .bin op v a b =>
    let b' := toR h (if op.isShift then b.width h else v) false b
    if op.isCmp then widen .u8 w ((compare op v).app [toR h v false a, b']) else
    widen v w <|
      if op == .mulhi then (mulhi v).app [toR h v false a, b']
      else if op == .xor && b == .lit (v.lim - 1) then .not (toR h v true a)
      else if op == .wsub && a == .lit 0 then .neg (toR h v true b)
      else .bin (plain op) (toR h v (op.isShift || isLit b || (plain op).text.2 == 9) a)
        (if op == .rotl && !(isLit b || b.width h == .u32) then .cast .u32 false b' else b')

/-- e as a bool, if it is built from comparisons. -/
def truth (h : Head) : Expr → Option E
  | .bin op v a b =>
    if op.isCmp then some (.bin (plain op) (toR h v (isLit b) a) (toR h v false b))
    else match truth h a, truth h b with
      | some x, some y => if op == .and || op == .or then some (.bin (plain op) x y) else none
      | some x, none => if op == .xor && b == .lit 1 then some (.not x) else none
      | _, _ => none
  | _ => none
def cond (h : Head) (e : Expr) : E := (truth h e).getD (.bin .ne (toR h (e.width h) true e) (.lit 0 none))

def reads (a : Nat) : Expr → Bool
  | .lit _ | .var _ => false
  | .len b => a == b
  | .get b i => a == b || reads a i
  | .tab _ e | .low _ e | .fit _ e => reads a e
  | .bin _ _ x y => reads a x || reads a y
  | .sel c x y => reads a c || reads a x || reads a y

/-- place = e as operator and right side, in the short form if e works on place -/
def update (h : Head) (w : W) (same : Expr → Expr → Bool) (e : Expr) : Option B × E :=
  match e with
  | .bin op v a b =>
    if !op.isCmp && (plain op).text.2 != 9 && !op.isShift && v == w && same a b then (some (plain op), toR h w false b) else (none, toR h w false e)
  | _ => (none, toR h w false e)

end Threshold.Lang.Rust
