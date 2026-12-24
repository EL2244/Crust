import Isa.Reach
/-!
# Abstract values for proofs of safety and termination

A word is a constant or has a name; of a named word an interval, a residue and two relations may be known.
-/
namespace Isa.Safe
open Isa.Core X86 Sym

inductive Off where
  | k (c : W)
  | g (i : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive Cond where
  | z (a : Off) | nz (a : Off) | lt (a b : Off) | ge (a b : Off)
  deriving DecidableEq, Repr, Inhabited

inductive AV where
  | top
  | w (o : Off)
  | p (b : Nat) (o : Off)      -- the address of base b plus a word
  | code (i : Nat)
  | cond (c : Cond)            -- 1 if the condition holds, else 0
  | q (n : Off) (e b : Nat) (o : Off)   -- an entry of a list that ends at n: 0 if n = e, an address other than 0 if n > e
  | pair (lo hi : Off)         -- the low halves of two words
  deriving DecidableEq, Repr, Inhabited

/-- `lo ≤ x ≤ hi`, `x ≡ r (mod m)`; `rel` 1: at most the measure, 2: below it; `zeq`: zero exactly if the two are equal;
`plus`: the named word is this one plus a constant. -/
structure Fact where
  lo : Nat := 0
  hi : Nat := 2 ^ 64 - 1
  m : Nat := 1
  r : Nat := 0
  rel : Nat := 0
  zeq : Option (Off × Off) := none
  full : Bool := false      -- the word is the difference of the two
  plus : Option (Off × W) := none
  bits : Nat := 2 ^ 64 - 1  -- the bits that can be set
  deriving DecidableEq, Repr, Inhabited

/-- The named words: what is known of them, the next free name, operations already evaluated. -/
structure Names where
  facts : Trie Fact
  next : Nat
  memo : List (Op × AV × AV × AV × AV) := []
  deriving Inhabited

def Names.fact (N : Names) : Off → Fact
  | .k c => { lo := c.toNat, hi := c.toNat, m := 2 ^ 64, r := c.toNat, bits := c.toNat }
  | .g i => (N.facts.get i).getD {}

/-- The value, if it is known. -/
def Names.exact (N : Names) (o : Off) : Option Nat :=
  let f := N.fact o
  if f.lo = f.hi then some f.lo else none

def Names.fresh (N : Names) (f : Fact) : Off × Names :=
  (.g N.next, { N with facts := N.facts.set N.next f, next := N.next + 1 })

/-- A word in an interval. -/
def Names.range (N : Names) (f : Fact) : AV × Names :=
  if f.lo = f.hi ∧ f.rel = 0 then (.w (.k (BitVec.ofNat 64 f.lo)), N) else ((.w (N.fresh f).1), (N.fresh f).2)

def Names.any (N : Names) : AV × Names := (.w (.g N.next), { N with next := N.next + 1 })

/-- The least number from `v` on with the right residue. -/
def Fact.up (f : Fact) (v : Nat) : Nat := if 1 < f.m then v + (f.r % f.m + f.m - v % f.m) % f.m else v

/-- Narrow the interval; `none` if nothing is left. -/
def Names.narrow (N : Names) (o : Off) (lo hi : Nat) : Option Names :=
  let f := N.fact o
  if max f.lo lo ≤ min f.hi hi then
    match o with
    | .k _ => some N
    | .g i => some { N with facts := N.facts.set i { f with lo := f.up (max f.lo lo), hi := min f.hi hi } }
  else none

/-- The word is not `v`. -/
def Names.avoid (N : Names) (o : Off) (v : Nat) : Option Names :=
  let f := N.fact o
  if f.lo = v then N.narrow o (if v % f.m = f.r % f.m then v + max f.m 1 else v + 1) f.hi else if f.hi = v then N.narrow o f.lo (v - 1) else some N

def Names.differ (N : Names) (a b : Off) : Option Names :=
  match N.exact b, N.exact a with
  | some v, _ => N.avoid a v
  | none, some v => N.avoid b v
  | none, none => some N

/-- Carry the interval over to the word from which this one was got by subtracting a constant. -/
def Names.back (N : Names) (o : Off) : Option Names :=
  let f := N.fact o
  match f.plus with
  | some (x, c) => if f.hi + c.toNat < 2 ^ 64 then N.narrow x (f.lo + c.toNat) (f.hi + c.toNat) else some N
  | none => some N

/-- Assume a condition; `none` if it can't hold. -/
def Names.assume (N : Names) : Cond → Option Names
  | .z a => (N.narrow a 0 0).bind fun N =>
    match (N.fact a).zeq with
    | some (x, y) => (N.narrow x (N.fact y).lo (N.fact y).hi).bind fun N => N.narrow y (N.fact x).lo (N.fact x).hi
    | none => some N
  | .nz a => (N.avoid a 0).bind fun N =>
    match (N.fact a).zeq with
    | some (x, y) => N.differ x y
    | none => some N
  | .lt a b =>
    if (N.fact b).hi = 0 then none else
    ((N.narrow a 0 ((N.fact b).hi - 1)).bind fun N => N.narrow b ((N.fact a).lo + 1) (2 ^ 64)).bind (·.back a)
  | .ge a b => ((N.narrow a (N.fact b).lo (2 ^ 64)).bind fun N => N.narrow b 0 (N.fact a).hi).bind (·.back b)

def Cond.not : Cond → Cond
  | .z a => .nz a | .nz a => .z a | .lt a b => .ge a b | .ge a b => .lt a b

/-- The condition that a value is not zero. -/
def AV.test : AV → Option Cond
  | .cond c => some c
  | .w o => some (.nz o)
  | _ => none

def factAdd (f h : Fact) : Option Fact :=
  if f.hi + h.hi < 2 ^ 64 then
    some { lo := f.lo + h.lo, hi := f.hi + h.hi, m := Nat.gcd f.m h.m, r := (f.r + h.r) % Nat.gcd f.m h.m }
  else none

def factSub (f h : Fact) : Option Fact :=
  if h.hi ≤ f.lo ∧ 0 < Nat.gcd f.m h.m then
    some { lo := f.lo - h.hi, hi := f.hi - h.lo, m := Nat.gcd f.m h.m,
           r := (f.r % Nat.gcd f.m h.m + (Nat.gcd f.m h.m - h.r % Nat.gcd f.m h.m)) % Nat.gcd f.m h.m,
           rel := if f.rel = 0 then 0 else if 0 < h.lo then 2 else f.rel }
  else none

def factScale (f : Fact) (c : Nat) : Option Fact :=
  if f.hi * c < 2 ^ 64 ∧ 0 < c then some { lo := f.lo * c, hi := f.hi * c, m := f.m * c, r := f.r * c } else none

def factJoin (f h : Fact) : Fact :=
  let m := Nat.gcd (Nat.gcd f.m h.m) (max f.r h.r - min f.r h.r)
  { lo := min f.lo h.lo, hi := max f.hi h.hi, m := m, r := f.r % m, rel := min f.rel h.rel, bits := f.bits ||| h.bits }

def orAny (N : Names) : Option Fact → AV × Names
  | some f => N.range f
  | none => N.any

def subOff (N : Names) (a b : Off) : AV × Names :=
  match a, b with
  | .k x, .k y => (.w (.k (x - y)), N)
  | a, b =>
    if a = b then (.w (.k 0), N) else
    let f := { (factSub (N.fact a) (N.fact b)).getD {} with
      zeq := some (a, b), full := true, plus := match b with | .k c => some (a, c) | _ => none }
    (.w (N.fresh f).1, (N.fresh f).2)

/-- The sum of two words; a large constant counts as a subtraction. -/
def addOff (N : Names) (a b : Off) : AV × Names :=
  match a, b with
  | .k x, .k y => (.w (.k (x + y)), N)
  | a, .k y =>
    if y = 0 then (.w a, N)
    else if 2 ^ 63 ≤ y.toNat then subOff N a (.k (-y)) else orAny N (factAdd (N.fact a) (N.fact (.k y)))
  | .k x, b => if 2 ^ 63 ≤ x.toNat then subOff N b (.k (-x)) else orAny N (factAdd (N.fact (.k x)) (N.fact b))
  | a, b => orAny N (factAdd (N.fact a) (N.fact b))

def toPtr (b : Nat) : AV × Names → AV × Names
  | (.w o, N) => (.p b o, N)
  | (_, N) => (.top, N)

def ones (n : Nat) : Nat := 2 ^ (n.log2 + 1) - 1

def extOff (N : Names) (a : Off) (lo len : Nat) : AV × Names :=
  let f := N.fact a
  if lo = 0 ∧ f.hi < 2 ^ len then (.w a, N)
  else
    let z : Option (Off × Off) := match f.zeq with
      | some (x, y) => if lo = 0 ∧ f.full ∧ (N.fact x).hi < 2 ^ len ∧ (N.fact y).hi < 2 ^ len ∧ len ≤ 64 then some (x, y) else none
      | none => none
    let h : Fact := { hi := min (f.hi >>> lo) ((f.bits >>> lo) % 2 ^ len), zeq := z, bits := (f.bits >>> lo) % 2 ^ len }
    (.w (N.fresh h).1, (N.fresh h).2)

/-- The value under an assumption, as a base (or none) and a fact. -/
def under (N : Names) (c : Cond) (v : AV) : Option (Option (Option Nat × Fact)) :=
  (N.assume c).map fun N' => match v with
    | .w o => some (none, N'.fact o)
    | .p b o => some (some b, N'.fact o)
    | _ => none

def muxA (N : Names) (c : Cond) (x y : AV) : AV × Names :=
  match under N c x, under N c.not y with
  | none, _ => (y, N)
  | _, none => (x, N)
  | some (some (b, f)), some (some (b', h)) =>
    if b = b' then
      match b with
      | none => N.range (factJoin f h)
      | some b => toPtr b (N.range (factJoin f h))
    else (.top, N)
  | _, _ => (.top, N)

/-- Offsets up to `hi` don't wrap around. -/
def below (rs : List Region) (b hi : Nat) : Bool := rs.any fun r => Nat.beq r.base b && Nat.blt hi r.hi

def bit (N : Names) : AV × Names := N.range { hi := 1 }

def opA (rs : List Region) (al : Aligns) (N : Names) : Op → AV → AV → AV → AV × Names
  | .add, .w a, .w b, _ => addOff N a b
  | .add, .p b a, .w d, _ => toPtr b (addOff N a d)
  | .add, .w d, .p b a, _ => toPtr b (addOff N a d)
  | .sub, .w a, .w b, _ => subOff N a b
  | .sub, .p b a, .w (.k c), _ => toPtr b (addOff N a (.k (-c)))
  | .sub, .p b a, .w d, _ => toPtr b (subOff N a d)
  | .sub, .p b a, .p b' d, _ => if b = b' then subOff N a d else N.any
  | .mul, .w a, .w (.k c), _ => orAny N (factScale (N.fact a) c.toNat)
  | .shl, .w a, .w (.k c), _ => 
    if c.toNat < 64 then
      N.range { (factScale (N.fact a) (2 ^ c.toNat)).getD {} with bits := ((N.fact a).bits <<< c.toNat) % 2 ^ 64 }
    else N.any
  | .shr, .w a, .w (.k c), _ =>
    if c.toNat < 64 then N.range { lo := (N.fact a).lo >>> c.toNat, hi := (N.fact a).hi >>> c.toNat, bits := (N.fact a).bits >>> c.toNat } else N.any
  | .and, .w a, .w b, _ => 
    if a = b then (.w a, N) else
      let m := (N.fact a).bits &&& (N.fact b).bits
      N.range { hi := min (min (N.fact a).hi (N.fact b).hi) m, bits := m }
  | .and, .top, .w b, _ => N.range { hi := (N.fact b).hi, bits := (N.fact b).bits }
  | .and, .w a, .top, _ => N.range { hi := (N.fact a).hi, bits := (N.fact a).bits }
  | .mul52lo, .w a, .w (.k c), _ =>
    if (N.fact a).hi * c.toNat < 2 ^ 52 ∧ c.toNat < 2 ^ 52 then orAny N (factScale (N.fact a) c.toNat) else N.any
  | .and, .p b a, .w (.k c), _ =>
    match N.exact a, mask? c with
    | some x, some (lo, len) =>
      match residue al b (BitVec.ofNat 64 x) (2 ^ lo) with
      | some r => if lo + len = 64 then (.p b (.k (BitVec.ofNat 64 x - BitVec.ofNat 64 r)), N) else N.any
      | none => N.any
    | _, _ => N.any
  | .or, .w a, .w b, _ =>
    N.range { hi := min (ones (max (N.fact a).hi (N.fact b).hi)) (2 ^ 64 - 1), bits := (N.fact a).bits ||| (N.fact b).bits }
  | .xor, .w a, .w b, _ =>
    N.range { hi := min (ones (max (N.fact a).hi (N.fact b).hi)) (2 ^ 64 - 1), bits := (N.fact a).bits ||| (N.fact b).bits }
  | .or, .w (.k c), .cond k, _ => if c = 0 then (.cond k, N) else N.any
  | .or, .cond (.lt a b), .cond (.z j), _ => if (N.fact j).zeq = some (a, b) then (.cond (.ge b a), N) else bit N
  | .ext lo len, .w a, _, _ => if len = 1 ∧ 7 ≤ lo ∧ 2 ^ lo ≤ (N.fact a).hi then (.top, N) else extOff N a lo len
  | .ext lo len, .pair a b, _, _ =>
    if lo = 0 ∧ len = 32 then extOff N a 0 32 else if lo = 32 ∧ len = 32 then extOff N b 0 32 else N.any
  | .and, .q n e b o, v, _ => if v = .q n e b o then (v, N) else N.any
  | .eqz, .q n e _ _, _, _ => if e ≤ (N.fact n).lo ∧ e < 2 ^ 64 then (.cond (.ge (.k (BitVec.ofNat 64 e)) n), N) else N.any
  | .ext lo len, .cond c, _, _ => if lo = 0 ∧ 0 < len then (.cond c, N) else N.any
  | .ext _ len, _, _, _ => N.range { hi := min (2 ^ len - 1) (2 ^ 64 - 1), bits := 2 ^ len - 1 }
  | .sext n, .w a, _, _ => if 2 * (N.fact a).hi < 2 ^ n ∧ n ≤ 64 then (.w a, N) else N.any
  | .eqz, .w a, _, _ => (.cond (.z a), N)
  | .eqz, .cond c, _, _ => (.cond c.not, N)
  | .ltu, .w a, .w b, _ => (.cond (.lt a b), N)
  | .borrow n, .w a, .w b, .w (.k c) =>
    if c = 0 ∧ (N.fact a).hi < 2 ^ n ∧ (N.fact b).hi < 2 ^ n then (.cond (.lt a b), N) else (.top, N)
  | .borrow n, .p b a, .p b' d, .w (.k c) =>
    if c = 0 ∧ n = 64 ∧ b = b' ∧ below rs b (N.fact a).hi ∧ below rs b (N.fact d).hi then (.cond (.lt a d), N) else (.top, N)
  | .carry _, _, _, _ | .borrow _, _, _, _ | .ovfAdd _, _, _, _ | .ovfSub _, _, _, _ => (.top, N)
  | .mux, t, x, y =>
    match t.test with
    | some c => muxA N c x y
    | none => N.any
  | .tern imm, _, _, .w c => if imm &&& 0x55 = 0 then N.range { hi := (N.fact c).hi, bits := (N.fact c).bits } else N.any
  | .tzcnt, _, _, _ | .lzcnt, _, _, _ | .popcnt, _, _, _ => N.range { hi := 64 }
  | _, _, _, _ => N.any

/-- A decided condition and a known word are constants. -/
def norm (N : Names) : AV → AV
  | .w (.g i) => match N.exact (.g i) with
    | some v => if (N.fact (.g i)).rel = 0 then .w (.k (BitVec.ofNat 64 v)) else .w (.g i)
    | none => .w (.g i)
  | .q n e b o => if e < (N.fact n).lo then .p b o else if N.exact n = some e then .w (.k 0) else .q n e b o
  | .cond c => if (N.assume c).isNone then .w (.k 0) else if (N.assume c.not).isNone then .w (.k 1) else .cond c
  | v => v

/-- Operations that are not worth remembering. -/
def dull : Op → Bool
  | .add | .sub | .and | .ext .. | .shr => false
  | _ => true

def AV.loose : AV → Bool
  | .top | .q .. => true
  | _ => false

def mkA (rs : List Region) (al : Aligns) (N : Names) (o : Op) (a b c : AV) : AV × Names :=
  match norm N a, norm N b, norm N c with
  | .w (.k x), .w (.k y), .w (.k z) => (.w (.k (o.eval x y z)), N)
  | a, b, c =>
    if dull o ∨ a.loose ∨ b.loose ∨ c.loose then opA rs al N o a b c else
    match N.memo.find? fun e => e.1 = o ∧ e.2.1 = a ∧ e.2.2.1 = b ∧ e.2.2.2.1 = c with
    | some e => (e.2.2.2.2, N)
    | none =>
      let r := opA rs al N o a b c
      (r.1, { r.2 with memo := (o, a, b, c, r.1) :: r.2.memo })

end Isa.Safe
