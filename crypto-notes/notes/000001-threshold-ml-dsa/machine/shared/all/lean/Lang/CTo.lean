import Lang.CDef
import Lang.Wf
/-! Expressions of the language as expressions of C. Lang/CSound proves that they have the same values. -/
namespace Threshold.Lang.C

def Ty.of : W → Ty | .u8 => .u8 | .u16 => .u16 | .u32 => .u32 | .u64 => .u64

def reserved : List String := ["auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else", "enum", "extern",
  "float", "for", "goto", "if", "inline", "int", "long", "register", "restrict", "return", "short", "signed", "sizeof", "static",
  "struct", "switch", "typedef", "union", "unsigned", "void", "volatile", "while", "asm", "io", "done", "main", "exp", "log", "round",
  "abs", "index", "select", "pow", "sqrt", "floor", "ceil", "cos", "sin", "div", "remainder", "memcpy", "memset", "y0", "y1", "j0", "j1",
  "gamma", "signal", "time", "rand", "free", "exit", "read", "write", "hide32", "hide64", "wipe", "reveal", "reveal32", "reveal64", "patch", "commit", "settle", "work", "burn", "bool", "true", "false", "typeof", "unix", "linux", "i386", "alignas", "alignof",
  "constexpr", "nullptr", "static_assert", "thread_local", "typeof_unqual"]
def name (n : String) : String :=
  if reserved.contains n || (n.contains '_' && !n.any Char.isLower) || ["p_", "ct_", "prog", "mulhi", "rotl", "uint", "UINT", "INT", "PAIR", "mem", "str", "bzero", "bcmp"].any (n.startsWith ·) then n ++ "_" else n

/-- Tables and procedures. -/
def global (n : String) : String := "p_" ++ n

section
open E
def fn (n : String) (r : Ty) (ps : List (String × Ty)) (f : (Nat → E) → E) : Fn :=
  ⟨n, r, ps, f fun k => .var (ps.getD k ("", .u8)).1 (ps.getD k ("", .u8)).2 k⟩
def two (n : String) (r t : Ty) (f : E → E → E) : Fn := fn n r [("a", t), ("b", t)] fun v => f (v 0) (v 1)
/-- The barriers return their argument; their text stands in the prelude. -/
def hide32 (e : E) : E := (fn "hide32" .u32 [("x", .u32)] (· 0)).app [e]
def hide64 (e : E) : E := (fn "hide64" .u64 [("x", .u64)] (· 0)).app [e]
def top (e : E) : E := hide32 (cast .u32 (bin .shr (hide64 e) (lit 63)))
def ctLt32 := two "ct_lt32" .u32 .u32 fun a b => top (bin .sub (cast .u64 a) b)
def ctEq32 := two "ct_eq32" .u32 .u32 fun a b => top (bin .sub (cast .u64 (bin .xor a b)) (lit 1))
def ctLt64 := two "ct_lt64" .u32 .u64 fun a b => top (bin .xor a (bin .or (bin .xor a b) (bin .xor (bin .sub a b) a)))
def ctEq64 := two "ct_eq64" .u32 .u64 fun a b => top (bin .and (not (bin .xor a b)) (bin .sub (bin .xor a b) (lit 1)))
def ctLe32 := two "ct_le32" .u32 .u32 fun a b => hide32 (bin .xor (ctLt32.app [b, a]) (lit 1))
def ctNe32 := two "ct_ne32" .u32 .u32 fun a b => hide32 (bin .xor (ctEq32.app [a, b]) (lit 1))
def ctLe64 := two "ct_le64" .u32 .u64 fun a b => hide32 (bin .xor (ctLt64.app [b, a]) (lit 1))
def ctNe64 := two "ct_ne64" .u32 .u64 fun a b => hide32 (bin .xor (ctEq64.app [a, b]) (lit 1))
def ctSel32 := fn "ct_sel32" .u32 [("c", .u64), ("a", .u32), ("b", .u32)] fun v =>
  bin .xor (v 2) (bin .and (hide32 (bin .sub (lit 0) (cast .u32 (v 0)))) (bin .xor (v 1) (v 2)))
def ctSel64 := fn "ct_sel64" .u64 [("c", .u64), ("a", .u64), ("b", .u64)] fun v =>
  bin .xor (v 2) (bin .and (hide64 (bin .sub (lit 0) (v 0))) (bin .xor (v 1) (v 2)))
def mulhi (w : W) := two s!"mulhi{w.bits}" (.of w) (.of w) fun a b =>
  cast (.of w) (bin .shr (bin .mul (cast (match w with | .u64 => .u128 | .u32 => .u64 | _ => .u32) a) b) (lit w.bits))
/-- mulhi64 without a type of 128 bits. -/
def mulhiMid := two "mulhi64_mid" .u64 .u64 fun a b =>
  bin .add (bin .mul (bin .shr a (lit 32)) (cast .u32 b)) (bin .shr (bin .mul (cast .u64 (cast .u32 a)) (cast .u32 b)) (lit 32))
def mulhiLong := two "mulhi64" .u64 .u64 fun a b =>
  bin .add (bin .add (bin .mul (bin .shr a (lit 32)) (bin .shr b (lit 32))) (bin .shr (mulhiMid.app [a, b]) (lit 32)))
    (bin .shr (bin .add (bin .mul (cast .u32 a) (bin .shr b (lit 32))) (cast .u32 (mulhiMid.app [a, b]))) (lit 32))
def rotl (w : W) := fn s!"rotl{w.bits}" (.of w) [("x", .of w), ("n", .u64)] fun v =>
  if w.bits ≤ 16 then cast (.of w) (bin .or (bin .shl (cast .u32 (v 0)) (v 1)) (bin .shr (cast .u32 (v 0)) (bin .sub (lit w.bits) (v 1))))
  else bin .or (bin .shl (v 0) (v 1)) (bin .shr (v 0) (bin .and (bin .sub (lit w.bits) (v 1)) (lit (w.bits - 1))))
end

def Expr.isPub (h : Head) : Expr → Bool
  | .lit _ | .len _ => true
  | .var x => (h.var x).lab == .pub
  | .get a i => (h.arr a).lab == .pub && Expr.isPub h i
  | .tab _ e | .low _ e | .fit _ e => Expr.isPub h e
  | .bin _ _ a b => Expr.isPub h a && Expr.isPub h b
  | .sel c a b => Expr.isPub h c && Expr.isPub h a && Expr.isPub h b
def isBool : Expr → Bool
  | .bin op _ a b => op.isCmp || ((op == .and || op == .or) && isBool a && isBool b)
  | _ => false
def isLit (n : Nat) : Expr → Bool | .lit m => m == n | _ => false
/-- Equal expressions. -/
def _root_.Threshold.Lang.Expr.eqv : Expr → Expr → Bool
  | .lit n, .lit m | .var n, .var m | .len n, .len m => n == m
  | .get a i, .get b j => a == b && i.eqv j
  | .tab T i, .tab U j => T.data == U.data && i.eqv j
  | .bin o w a b, .bin o' w' a' b' => o == o' && w == w' && a.eqv a' && b.eqv b'
  | .sel c a b, .sel c' a' b' => c.eqv c' && a.eqv a' && b.eqv b'
  | .low w e, .low w' e' | .fit w e, .fit w' e' => w == w' && e.eqv e'
  | _, _ => false
def lenOf (h : Head) (a : Nat) : E := match (h.arr a).size with | some n => .lit n | none => .len ((h.arr a).name ++ "_len") a
/-- x at a type that holds all values of width w -/
def E.upTo (x : E) (w : W) : E := if (Ty.of w).up.join x.ty.up = x.ty.up then x else .cast (.of w) x
def cut (w : W) (x : E) : E := if w.bits ≤ 16 then .cast (.of w) x else x
def ring (o : B) (w : W) (a b : E) : E :=
  .bin o (if (a.ty.up.join b.ty.up).join (Ty.of w).up = a.ty.up.join b.ty.up then a else .cast (.of w) a) b

/-- An operator on printed operands. plain: the operands are public, so a comparison may become a branch. -/
def op (plain : Bool) (o : Op) (w : W) (a b : E) : E :=
  let cmp (c : B) (f g : Fn) : E := if plain then .bin c a b else (if w == .u64 then g else f).app [a, b]
  match o with
  | .add | .wadd => cut w (ring .add w a b) | .sub | .wsub => cut w (ring .sub w a b)
  | .mul | .wmul => if w.bits ≤ 16 then .cast (.of w) (.bin .mul (a.upTo .u32) b) else ring .mul w a b
  | .shl | .wshl => cut w (.bin .shl (a.upTo w) b)
  | .shr => .bin .shr (if w == .u64 then a.upTo w else a) b
  | .mulhi => (mulhi w).app [a, b]
  | .rotl => (rotl w).app [a, b]
  | .and => .bin .and a b | .xor => .bin .xor a b | .or => .bin .or a b | .div => .bin .div a b | .mod => .bin .mod a b
  | .lt => cmp .lt ctLt32 ctLt64 | .le => cmp .le ctLe32 ctLe64 | .eq => cmp .eq ctEq32 ctEq64 | .ne => cmp .ne ctNe32 ctNe64

/-- pub: the value shows in the timing anyway. -/
def toC (h : Head) (pub : Bool) : Expr → E
  | .lit n => .lit n
  | .var x => .var (name (h.var x).name) (.of (h.var x).w) x
  | .len a => lenOf h a
  | .get a i => .get (name (h.arr a).name) (.of (h.arr a).w) a (toC h true i)
  | .tab T i => .tab (global T.name) (.of T.w) T.data (toC h true i)
  | e@(.bin o w a b) =>
    let plain := pub || Expr.isPub h e
    let x := toC h pub a
    let y := toC h (pub || o.isShift) b
    if o == .xor && isLit (w.lim - 1) b then cut w (.not (x.upTo w))
    else if plain && isBool e && o == .and then .bin .land x y
    else if plain && isBool e && o == .or then .bin .lor x y
    else op plain o w x y
  | e@(.sel c a b) =>
    let (c, x, y) := (toC h pub c, toC h pub a, toC h pub b)
    if pub || Expr.isPub h e then .cond c x y else (if e.width h == .u64 then ctSel64 else ctSel32).app [c, x, y]
  | .low w e | .fit w e => if (e.width h).bits ≤ w.bits then toC h pub e else .cast (.of w) (toC h pub e)

/-- e as a value for a place of width w; the cast changes no value -/
def into (h : Head) (w : W) (e : Expr) : E :=
  let x := toC h false e
  if w.bits ≤ 16 && !(x.level ≥ 14 && x.ty.up == .int) then .cast (.of w) x else x

def short : Op → Option B
  | .add | .wadd => some .add | .sub | .wsub => some .sub | .and => some .and | .or => some .or | .xor => some .xor | _ => none
/-- place = e as operator and right side, in the short form place o= b where C gives it the same meaning; same: e starts with place -/
def update (h : Head) (w : W) (same : Expr → Bool) (e : Expr) : Option B × E :=
  match e with
  | .bin o w' a b =>
    if (short o).isSome && same a && w == w' && !(o == .xor && isLit (w.lim - 1) b) then (short o, into h w b) else (none, into h w e)
  | _ => (none, into h w e)

end Threshold.Lang.C
