import Lang.Sem
/-! Integer expressions of C99: trees, their values after ISO/IEC 9899:1999, 6.3.1 and 6.5, for an int of 32 bits in two's
complement, and their text. none stands for undefined or implementation-defined behaviour. -/
namespace Threshold.Lang.C

inductive Ty | u8 | u16 | int | u32 | u64 | u128
  deriving DecidableEq
def Ty.bits : Ty → Nat | .u8 => 8 | .u16 => 16 | .int | .u32 => 32 | .u64 => 64 | .u128 => 128
/-- The integer promotions (6.3.1.1) and, on promoted types, the usual arithmetic conversions (6.3.1.8). -/
def Ty.up : Ty → Ty | .u8 | .u16 => .int | t => t
def Ty.join : Ty → Ty → Ty
  | .u128, _ | _, .u128 => .u128 | .u64, _ | _, .u64 => .u64 | .u32, _ | _, .u32 => .u32 | _, _ => .int
/-- Conversion (6.3.1.3), and the result of an operation at type t (6.2.5/9, 6.5/5). -/
def Ty.conv (t : Ty) (v : Int) : Option Int :=
  if t = .int then (if -2 ^ 31 ≤ v ∧ v < 2 ^ 31 then some v else none) else some (v % 2 ^ t.bits)

inductive B | mul | div | mod | add | sub | shl | shr | lt | le | eq | ne | and | xor | or | land | lor
  deriving DecidableEq
inductive E
  | lit (n : Nat)
  /-- variable x; the parameter that holds the length of array a; an entry of array a; an entry of a constant array -/
  | var (name : String) (t : Ty) (x : Nat)
  | len (name : String) (a : Nat)
  | get (name : String) (t : Ty) (a : Nat) (i : E)
  | tab (name : String) (t : Ty) (data : Array Nat) (i : E)
  | cast (t : Ty) (e : E)
  | not (e : E)
  | bin (o : B) (a b : E)
  | cond (c a b : E)
  /-- a function whose body is return body; its parameters are the variables 0, 1, ... -/
  | call (name : String) (ret : Ty) (ps : List Ty) (body : E) (args : List E)

def E.ty : E → Ty
  | .lit n => if n < 2 ^ 31 then .int else if n < 2 ^ 32 then .u32 else .u64
  | .var _ t _ | .get _ t .. | .tab _ t .. | .cast t _ | .call _ t .. => t
  | .len .. => .u64
  | .not e | .bin .shl e _ | .bin .shr e _ => e.ty.up
  | .bin .lt .. | .bin .le .. | .bin .eq .. | .bin .ne .. | .bin .land .. | .bin .lor .. => .int
  | .bin _ a b | .cond _ a b => a.ty.up.join b.ty.up

def test (p : Prop) [Decidable p] (v : Int) : Option Int := if p then some v else none
def truth (p : Prop) [Decidable p] : Option Int := some (if p then 1 else 0)
/-- An operator on values x, y of the promoted types s, t. -/
def B.eval (s t : Ty) (x y : Int) (o : B) : Option Int := do
  let u := s.join t
  let a ← u.conv x
  let b ← u.conv y
  let bits (f : Nat → Nat → Nat) := test (0 ≤ a ∧ 0 ≤ b) (f a.toNat b.toNat)
  match o with
  | .mul => u.conv (a * b) | .add => u.conv (a + b) | .sub => u.conv (a - b)
  | .div => if b = 0 then none else u.conv (a.tdiv b)
  | .mod => if b = 0 then none else u.conv (a.tdiv b) *> some (a.tmod b)
  | .shl => if 0 ≤ x ∧ 0 ≤ y ∧ y < s.bits then s.conv (x * 2 ^ y.toNat) else none
  | .shr => test (0 ≤ x ∧ 0 ≤ y ∧ y < s.bits) (x / 2 ^ y.toNat)
  | .lt => truth (a < b) | .le => truth (a ≤ b) | .eq => truth (a = b) | .ne => truth (a ≠ b)
  | .and => bits (· &&& ·) | .xor => bits (· ^^^ ·) | .or => bits (· ||| ·)
  | .land | .lor => truth (y ≠ 0)
/-- An object of type t that holds v. -/
def load (t : Ty) (v : Nat) : Option Int := test (t ≠ .int ∧ v < 2 ^ t.bits) v

mutual
def E.eval (s : St) : E → Option Int
  | .lit n => test (n < 2 ^ 64) n
  | .var _ t x => load t (s.var x)
  | .len _ a => load .u64 (s.arr a).size
  | .get _ t a i => do let j ← i.eval s; if 0 ≤ j ∧ j < (s.arr a).size then load t (rd (s.arr a) j.toNat) else none
  | .tab _ t d i => do let j ← i.eval s; if 0 ≤ j ∧ j < d.size then load t (rd d j.toNat) else none
  | .cast t e => do t.conv (← e.eval s)
  | .not e => do e.ty.up.conv (-(← e.eval s) - 1)
  | .bin o a b => do
    let x ← a.eval s
    if o = .land ∧ x = 0 then some 0 else if o = .lor ∧ x ≠ 0 then some 1 else o.eval a.ty.up b.ty.up x (← b.eval s)
  | .cond c a b => do (a.ty.up.join b.ty.up).conv (← if (← c.eval s) = 0 then b.eval s else a.eval s)
  | .call _ ret ps body args => do ret.conv (← body.eval ⟨(← E.pass s ps args).toArray, #[]⟩)
/-- The arguments, converted to the types of the parameters. -/
def E.pass (s : St) : List Ty → List E → Option (List Nat)
  | t :: ts, e :: es => do let v ← t.conv (← e.eval s); pure (v.toNat :: (← E.pass s ts es))
  | [], [] => some []
  | _, _ => none
end
/-- The value that place o= e stores in an object of type t that holds x (6.5.16.2); without o, that of place = e. -/
def stored (s : St) (t : Ty) (x : Nat) (o : Option B) (e : E) : Option Int := do
  let y ← e.eval s
  t.conv (← match o with | some o => do o.eval t.up e.ty.up (← load t x) y | none => some y)

/-- What an operator on promoted types s, t lays open to branches and timing. -/
def B.shows (s t : Ty) (x y : Option Int) : B → List (Option Int)
  | .shl | .shr => [y]
  | .div | .mod | .lt | .le | .eq | .ne | .land | .lor => [x, y]
  | .mul => if 32 < (s.join t).bits then [x.map (· / 2 ^ 32), y.map (· / 2 ^ 32)] else []
  | _ => []
mutual
/-- The same for an expression, with indices, conditions and the bodies of the helpers. -/
def E.shows (s : St) : E → List (Option Int)
  | .lit _ | .var .. | .len .. => []
  | .get _ _ _ i | .tab _ _ _ i => i.eval s :: i.shows s
  | .cast _ e | .not e => e.shows s
  | .bin o a b => a.shows s ++ b.shows s ++ o.shows a.ty.up b.ty.up (a.eval s) (b.eval s)
  | .cond c a b => c.eval s :: c.shows s ++ a.shows s ++ b.shows s
  | .call _ _ ps body args => E.showsAll s args ++ body.shows ⟨((E.pass s ps args).getD []).toArray, #[]⟩
def E.showsAll (s : St) : List E → List (Option Int)
  | [] => []
  | e :: es => e.shows s ++ E.showsAll s es
end

def Ty.text : Ty → String | .int => "int" | .u128 => "prog_u128" | t => s!"uint{t.bits}_t"
def B.text : B → String × Nat
  | .mul => ("*", 13) | .div => ("/", 13) | .mod => ("%", 13) | .add => ("+", 12) | .sub => ("-", 12) | .shl => ("<<", 11) | .shr => (">>", 11)
  | .lt => ("<", 10) | .le => ("<=", 10) | .eq => ("==", 9) | .ne => ("!=", 9) | .and => ("&", 8) | .xor => ("^", 7) | .or => ("|", 6)
  | .land => ("&&", 5) | .lor => ("||", 4)
/-- The level of the outermost operator in the grammar of 6.5. -/
def E.level : E → Nat | .cast .. | .not _ => 14 | .bin o .. => o.text.2 | .cond .. => 3 | _ => 15
/-- Brackets that the grammar does not ask for, around an operand of level c under an operator of level p. -/
def extra (p c : Nat) : Bool := if p ≥ 12 || p == 9 || p == 10 then c == 11 else c < (if p ≤ 5 then 9 else 14) && (p < c || p == 11)
def wrap (b : Bool) (s : String) : String := if b then s!"({s})" else s
def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

mutual
def E.text : E → String
  | .lit n =>
    let d := if n ≥ 2 ^ 24 || (n ≥ 255 && (n + 1) &&& n == 0) then hex n else toString n
    if n < 2 ^ 31 then d else if n < 2 ^ 32 then d ++ "u" else s!"UINT64_C({d})"
  | .var n .. | .len n _ => n
  | .get n _ _ i | .tab n _ _ i => s!"{n}[{i.text}]"
  | .cast t e => s!"({t.text}){wrap (e.level < 14) e.text}"
  | .not e => s!"~{wrap (e.level < 14) e.text}"
  | .bin o a b =>
    let p := o.text.2
    s!"{wrap (a.level < p || extra p a.level) a.text} {o.text.1} {wrap (b.level ≤ p || extra p b.level) b.text}"
  | .cond c a b => s!"{wrap (c.level < 4) c.text} ? {wrap (a.level < 4) a.text} : {wrap (b.level < 4) b.text}"
  | .call n _ _ _ args => s!"{n}({", ".intercalate (E.texts args)})"
def E.texts : List E → List String
  | [] => []
  | e :: es => e.text :: E.texts es
end

/-- A helper function of the prelude. -/
structure Fn where
  name : String
  ret : Ty
  ps : List (String × Ty)
  body : E
def Fn.app (f : Fn) (args : List E) : E := .call f.name f.ret (f.ps.map (·.2)) f.body args
def Fn.text (f : Fn) : String :=
  s!"static inline {f.ret.text} {f.name}({", ".intercalate (f.ps.map fun p => s!"{p.2.text} {p.1}")}) \{ return {f.body.text}; }"

end Threshold.Lang.C
