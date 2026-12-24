import Lang.Sem
/-! Expressions of Rust on unsigned words and bool: trees, their values after the Rust Reference for a build with overflow checks
and a usize of 64 bits, and their text. none stands for a panic or a type error. -/
namespace Threshold.Lang.Rust

inductive Ty | bool | u8 | u16 | u32 | u64 | u128 | usize
  deriving DecidableEq
def Ty.bits : Ty → Nat | .bool => 1 | .u8 => 8 | .u16 => 16 | .u32 => 32 | .u64 | .usize => 64 | .u128 => 128
def Ty.lim (t : Ty) : Nat := 2 ^ t.bits

inductive B | mul | div | rem | add | sub | shl | shr | and | xor | or | lt | le | eq | ne | wadd | wsub | wmul | rotl
  deriving DecidableEq
inductive E
  /-- a literal, with or without suffix; the constants MAX and BITS of a type -/
  | lit (n : Nat) (t : Option Ty)
  | max (t : Ty)
  | bits (t : Ty)
  /-- variable x; a.len(); an entry of array a; an entry of a static array -/
  | var (name : String) (t : Ty) (x : Nat)
  | len (name : String) (a : Nat)
  | get (name : String) (t : Ty) (a : Nat) (i : E)
  | tab (name : String) (t : Ty) (data : Array Nat) (i : E)
  /-- e as t (bare: without spare brackets); t::from(e); e.into(); !e; e.wrapping_neg(); black_box(e) -/
  | cast (t : Ty) (bare : Bool) (e : E)
  | from (t : Ty) (e : E)
  | into (e : E)
  | not (e : E)
  | neg (e : E)
  | hide (e : E)
  | bin (o : B) (a b : E)
  | assert (c e : E)
  /-- a function with this body; its parameters are the variables 0, 1, ...; a mark: impl Into of the type, converted on entry -/
  | call (name : String) (ret : Ty) (ps : List (Ty × Bool)) (body : E) (args : List E)

def B.cmp : B → Bool | .lt | .le | .eq | .ne => true | _ => false
def B.shift : B → Bool | .shl | .shr => true | _ => false
/-- The type, where the expression fixes it. A literal without suffix and into take the type that the place asks for. -/
def E.ty : E → Option Ty
  | .lit _ t => t
  | .into _ => none
  | .max t | .var _ t _ | .get _ t .. | .tab _ t .. | .cast t .. | .from t _ | .call _ t .. => some t
  | .bits _ => some .u32
  | .len .. => some .usize
  | .not e | .neg e | .hide e | .assert _ e => e.ty
  | .bin o a b => if o.cmp then some .bool else if o.shift ∨ o = .rotl then a.ty else a.ty <|> b.ty

/-- An operator on values x, y; t is the type of x. -/
def B.eval (t : Ty) (x y : Nat) : B → Option Nat
  | .and => some (x &&& y) | .xor => some (x ^^^ y) | .or => some (x ||| y)
  | .lt => some (bit (x < y)) | .le => some (bit (x ≤ y)) | .eq => some (bit (x = y)) | .ne => some (bit (x ≠ y))
  | o => if t = .bool then none else match o with
    | .mul => given (x * y < t.lim) (x * y) | .add => given (x + y < t.lim) (x + y) | .sub => given (y ≤ x) (x - y)
    | .div => given (y ≠ 0) (x / y) | .rem => given (y ≠ 0) (x % y)
    | .shl => given (y < t.bits) (x <<< y % t.lim) | .shr => given (y < t.bits) (x >>> y)
    | .wadd => some ((x + y) % t.lim) | .wsub => some ((x + t.lim - y) % t.lim) | .wmul => some (x * y % t.lim)
    | _ => some (x <<< (y % t.bits) % t.lim ||| x >>> (t.bits - y % t.bits))
/-- From and Into among the words of fixed size. -/
abbrev widens (u t : Ty) : Prop := u.bits ≤ t.bits ∧ t ≠ .usize ∧ u ≠ .usize

mutual
/-- The value of e in a place of type t. -/
def E.eval (s : St) (t : Ty) : E → Option Nat
  | .lit n u => given (u.all (· = t) ∧ t ≠ .bool ∧ n < t.lim) n
  | .max u => given (u = t) (t.lim - 1)
  | .bits u => given (t = .u32) u.bits
  | .var _ u x => given (u = t ∧ s.var x < t.lim) (s.var x)
  | .len _ a => given (t = .usize ∧ (s.arr a).size < t.lim) (s.arr a).size
  | .get _ u a i => do let j ← i.eval s .usize; given (u = t ∧ j < (s.arr a).size ∧ rd (s.arr a) j < t.lim) (rd (s.arr a) j)
  | .tab _ u d i => do let j ← i.eval s .usize; given (u = t ∧ j < d.size ∧ rd d j < t.lim) (rd d j)
  | .cast u _ e => do let x ← e.eval s (← e.ty); given (u = t ∧ t ≠ .bool) (x % t.lim)
  | .from u e => do let v ← e.ty; let x ← e.eval s v; given (u = t ∧ widens v t) x
  | .into e => do let v ← e.ty; let x ← e.eval s v; given (widens v t) x
  | .not e => do let x ← e.eval s t; given (e.ty = some t) (t.lim - 1 - x)
  | .neg e => do let x ← e.eval s t; given (e.ty = some t ∧ t ≠ .bool) ((t.lim - x) % t.lim)
  | .hide e => e.eval s t
  | .bin o a b => do
    let u ← if o.cmp then a.ty <|> b.ty else some t
    let x ← a.eval s u
    let y ← b.eval s (if o.shift then b.ty.getD .u32 else if o = .rotl then .u32 else u)
    if (E.bin o a b).ty = some t then o.eval u x y else none
  | .assert c e => do if (← c.eval s .bool) = 1 then e.eval s t else none
  | .call _ ret ps body args => do
    let vs ← E.pass s ps args
    if ret = t then body.eval ⟨vs.toArray, #[]⟩ t else none
def E.pass (s : St) : List (Ty × Bool) → List E → Option (List Nat)
  | (t, any) :: ps, e :: es => do
    let u ← if any then e.ty else some t
    let x ← e.eval s u
    if any → widens u t then (x :: ·) <$> E.pass s ps es else none
  | [], [] => some []
  | _, _ => none
end
/-- The value that place o= e stores in a place of type t that holds x; without o, that of place = e. -/
def stored (s : St) (t : Ty) (x : Nat) (o : Option B) (e : E) : Option Nat := do
  let y ← e.eval s t
  match o with | some o => if x < t.lim ∧ !o.cmp ∧ !o.shift then o.eval t x y else none | none => some y

/-- What an operator at type t lays open to branches and timing. -/
def B.shows (t : Ty) (x y : Option Nat) : B → List (Option Nat)
  | .shl | .shr | .rotl => [y]
  | .div | .rem | .lt | .le | .eq | .ne => [x, y]
  | .mul | .wmul => if 32 < t.bits then [x.map (· / 2 ^ 32), y.map (· / 2 ^ 32)] else []
  | _ => []
/-- The value at the own type; none for a literal without suffix. -/
def E.val (s : St) (e : E) : Option Nat := e.ty >>= (e.eval s ·)
mutual
/-- The same for an expression, with indices and the bodies of the helpers, in a release build (no debug_assert). -/
def E.shows (s : St) : E → List (Option Nat)
  | .lit .. | .max _ | .bits _ | .var .. | .len .. => []
  | .get _ _ _ i | .tab _ _ _ i => i.val s :: i.shows s
  | .cast _ _ e | .from _ e | .into e | .not e | .neg e | .hide e | .assert _ e => e.shows s
  | .bin o a b => a.shows s ++ b.shows s ++ o.shows ((a.ty <|> b.ty).getD .u128) (a.val s) (b.val s)
  | .call _ _ ps body args => E.showsAll s args ++ body.shows ⟨((E.pass s ps args).getD []).toArray, #[]⟩
def E.showsAll (s : St) : List E → List (Option Nat)
  | [] => []
  | e :: es => e.shows s ++ E.showsAll s es
end

def Ty.text : Ty → String | .bool => "bool" | .usize => "usize" | t => s!"u{t.bits}"
/-- The sign or the method, and the binding strength: 9 atoms and calls, 8 unary, 7 casts, then as in the Reference. -/
def B.text : B → String × Nat
  | .mul => ("*", 6) | .div => ("/", 6) | .rem => ("%", 6) | .add => ("+", 5) | .sub => ("-", 5) | .shl => ("<<", 4) | .shr => (">>", 4)
  | .and => ("&", 3) | .xor => ("^", 2) | .or => ("|", 1) | .lt => ("<", 0) | .le => ("<=", 0) | .eq => ("==", 0) | .ne => ("!=", 0)
  | .wadd => ("wrapping_add", 9) | .wsub => ("wrapping_sub", 9) | .wmul => ("wrapping_mul", 9) | .rotl => ("rotate_left", 9)
def E.level : E → Nat | .cast .. => 7 | .not _ => 8 | .bin o .. => o.text.2 | _ => 9
def wrap (b : Bool) (s : String) : String := if b then s!"({s})" else s
/-- Brackets around an operand x of an operator of strength p: those of the grammar, and some more. -/
def brackets (p : Nat) (left : Bool) (x : E) : Bool :=
  x matches .cast _ false _ || x.level < (if p ≥ 5 then (if left then p else p + 1) else if p = 0 then 5 else if left && x.level == p && p != 4 then p else 7)
def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)
def num (n : Nat) : String := if n ≥ 2 ^ 32 || (n ≥ 255 && (n + 1) &&& n == 0) then hex n else toString n
def commas (l : List String) : String := ", ".intercalate l

mutual
def E.text : E → String
  | .lit n t => num n ++ (t.map (·.text)).getD ""
  | .max t => s!"<{t.text}>::MAX"
  | .bits t => s!"<{t.text}>::BITS"
  | .var n .. => n
  | .len n _ => s!"{n}.len()"
  | .get n _ _ i | .tab n _ _ i => s!"{n}[{i.text}]"
  | .cast t _ e => s!"{wrap (e.level < 7) e.text} as {t.text}"
  | .from t e => s!"{t.text}::from({e.text})"
  | .into e => s!"{wrap (e.level < 9) e.text}.into()"
  | .not e => "!" ++ wrap (e.level < 8) e.text
  | .neg e => s!"{wrap (e.level < 9) e.text}.wrapping_neg()"
  | .hide e => s!"black_box({e.text})"
  | .bin o a b =>
    if o.text.2 = 9 then s!"{wrap (a.level < 9) a.text}.{o.text.1}({b.text})"
    else s!"{wrap (brackets o.text.2 true a) a.text} {o.text.1} {wrap (brackets o.text.2 false b) b.text}"
  | .assert c e => s!"\{ debug_assert!({c.text}); {e.text} }"
  | .call n _ _ _ args => s!"{n}({commas (E.texts args)})"
def E.texts : List E → List String
  | [] => []
  | e :: es => e.text :: E.texts es
end

/-- A helper function of the prelude. -/
structure Fn where
  name : String
  ret : Ty
  ps : List (String × Ty × Bool)
  body : E
def Fn.app (f : Fn) (args : List E) : E := .call f.name f.ret (f.ps.map (·.2)) f.body args
/-- Its text under the name n; gap stands between the statements, last before the closing brace. -/
def Fn.text (f : Fn) (n : String := f.name) (gap last : String := " ") : String :=
  let lines := (f.ps.filter (·.2.2)).map (fun p => s!"let {p.1}: {p.2.1.text} = {p.1}.into();") ++
    match f.body with | .assert c e => [s!"debug_assert!({c.text});", e.text] | e => [e.text]
  let ps := f.ps.map fun p => if p.2.2 then s!"{p.1}: impl Into<{p.2.1.text}>" else s!"{p.1}: {p.2.1.text}"
  s!"#[inline] fn {n}({commas ps}) -> {f.ret.text} \{{gap}{gap.intercalate lines}{last}}"

end Threshold.Lang.Rust
