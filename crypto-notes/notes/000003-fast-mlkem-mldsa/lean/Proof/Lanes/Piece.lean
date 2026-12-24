import Proof.Lanes.Form
/-!
# Piecewise comparison of small programs

A lemma says that a small program, taken from the code, computes a small function of the claim, or a linear form, on a box of
arguments. The box is partitioned into pieces on which both are affine.
-/
namespace PQ.Lanes
open Isa

/-- A form divided by a power of two, rounded down. -/
structure Opd where
  a : Lin
  s : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable

def Opd.eval (o : Opd) (ν : Nat → Int) : Int := bif Nat.beq o.s 0 then o.a.eval ν else o.a.eval ν / p2 o.s

inductive ROp where
  | lin (a : Opd)
  | div (a : Opd) (d : Nat)
  | mod (a : Opd) (d : Nat)
  | lt (a b : Opd)
  | eqz (a : Opd)
  | ite (c a b : Opd)
  | mul (a b : Opd)
  | bit (imm len : Nat) (a b c : Opd)
  | pick (a : Opd) (table : List Nat)
  | shr (a b : Opd)
  deriving DecidableEq, Repr, Inhabited, Hashable

def ternI (imm len : Nat) (a b c : Int) : Int :=
  (((Op.tern imm).eval (.ofInt 64 a) (.ofInt 64 b) (.ofInt 64 c)).toNat % 2 ^ len : Nat)

def pickI (t : List Nat) (a : Int) : Int := bif ineg a then 0 else (t.getD a.toNat 0 : Nat)

def ROp.eval (ν : Nat → Int) : ROp → Int
  | .lin a => a.eval ν
  | .div a d => a.eval ν / d
  | .mod a d => a.eval ν % d
  | .lt a b => bif ile (b.eval ν) (a.eval ν) then 0 else 1
  | .eqz a => bif izero (a.eval ν) then 1 else 0
  | .ite c a b => bif izero (c.eval ν) then b.eval ν else a.eval ν
  | .mul a b => a.eval ν * b.eval ν
  | .bit imm len a b c => ternI imm len (a.eval ν) (b.eval ν) (c.eval ν)
  | .pick a t => pickI t (a.eval ν)
  | .shr a b => a.eval ν / p2 (b.eval ν).toNat

/-- The low bits, signed or unsigned. -/
def wrap (w : Int) (len : Nat) (sg : Bool) : Int :=
  bif sg then (w + p2 (len - 1)) % p2 len - p2 (len - 1) else w % p2 len

/-- An operation of which the low `len` bits are kept (0: all). -/
structure RStep where
  op : ROp
  len : Nat
  sg : Bool
  deriving DecidableEq, Repr, Inhabited, Hashable

def RStep.eval (ν : Nat → Int) (s : RStep) : Int := bif Nat.beq s.len 0 then s.op.eval ν else wrap (s.op.eval ν) s.len s.sg

def push {α : Type} (n : Nat) (v : α) (env : Nat → α) : Nat → α := fun i => bif Nat.beq i n then v else env i

/-- Evaluates a number before it is passed on, which keeps the kernel's terms small. -/
def force {α : Type} (a : Int) (k : Int → α) : α :=
  match a with
  | .ofNat 0 => k (.ofNat 0)
  | .ofNat (n + 1) => k (.ofNat (Nat.succ n))
  | .negSucc 0 => k (.negSucc 0)
  | .negSucc (n + 1) => k (.negSucc (Nat.succ n))

/-- The value of the last step; step number `j` defines variable `n + j`. -/
def rrun : List RStep → Nat → (Nat → Int) → Int → Int
  | [], _, _, last => last
  | s :: r, n, ν, _ => force (s.eval ν) fun v => rrun r (Nat.succ n) (push n v ν) v

def RStep.of : Step → RStep
  | .lin a => ⟨.lin ⟨a, 0⟩, 0, false⟩
  | .div a d => ⟨.div ⟨a, 0⟩ d, 0, false⟩
  | .mod a d => ⟨.mod ⟨a, 0⟩ d, 0, false⟩
  | .lt a b => ⟨.lt ⟨a, 0⟩ ⟨b, 0⟩, 0, false⟩
  | .ite c a b => ⟨.ite ⟨c, 0⟩ ⟨a, 0⟩ ⟨b, 0⟩, 0, false⟩
  | .mul a b => ⟨.mul ⟨a, 0⟩ ⟨b, 0⟩, 0, false⟩
  | .bit imm len a b c => ⟨.bit imm len ⟨a, 0⟩ ⟨b, 0⟩ ⟨c, 0⟩, 0, false⟩
  | .pick a t => ⟨.pick ⟨a, 0⟩ t, 0, false⟩
  | .shr a b => ⟨.shr ⟨a, 0⟩ ⟨b, 0⟩, 0, false⟩

inductive Target where
  | fn (c d : Int) (g : List Step) (args : List (Lin × Nat))   -- c + d · g of these forms, each modulo its number
  | lin (a : Lin)
  deriving DecidableEq, Repr, Inhabited

def argVal (ν : Nat → Int) (a : Lin × Nat) : Int := bif Nat.beq a.2 0 then a.1.eval ν else a.1.eval ν % a.2

def Target.eval (ν : Nat → Int) : Target → Int
  | .fn c d g args => c + d * Small.eval g (args.map (argVal ν))
  | .lin a => a.eval ν

abbrev Box := List (Int × Int)

def InBox (ν : Nat → Int) : Nat → Box → Prop
  | _, [] => True
  | i, b :: r => (b.1 ≤ ν i ∧ ν i ≤ b.2) ∧ InBox ν (i + 1) r

structure Lemma where
  box : Box
  steps : List RStep
  target : Target
  m : Nat
  lo : Int
  hi : Int
  deriving DecidableEq, Repr, Inhabited

def Lemma.result (L : Lemma) (ν : Nat → Int) : Int := rrun L.steps L.box.length ν 0

def Lemma.On (L : Lemma) (b : Box) : Prop :=
  ∀ ν, (∀ i, L.box.length ≤ i → ν i = 0) → InBox ν 0 b →
    (L.lo ≤ L.result ν ∧ L.result ν ≤ L.hi) ∧ (L.m : Int) ∣ L.result ν - L.target.eval ν

def Lemma.Holds (L : Lemma) : Prop := L.On L.box

/-! ## Values on a piece -/

/-- A range and, if `ex`, an affine form in the leaves. -/
structure AV where
  ex : Bool
  c : Int
  ts : Ts
  lo : Int
  hi : Int
  deriving Repr, Inhabited

namespace AV
def const (c : Int) : AV := ⟨true, c, .nil, c, c⟩
def aff (c : Int) (ts : Ts) : AV := ⟨true, c, ts, c + ts.least, c + ts.most⟩
def box (lo hi : Int) : AV := bif ieq lo hi then const lo else ⟨false, 0, .nil, lo, hi⟩
def isConst (a : AV) : Bool := ieq a.lo a.hi
def add (a b : AV) : AV := ⟨a.ex && b.ex, a.c + b.c, a.ts.add b.ts, a.lo + b.lo, a.hi + b.hi⟩
def scale (m : Int) (a : AV) : AV :=
  bif ineg m then ⟨a.ex, m * a.c, a.ts.scale m, m * a.hi, m * a.lo⟩ else ⟨a.ex, m * a.c, a.ts.scale m, m * a.lo, m * a.hi⟩
def plus (a : AV) (c : Int) : AV := ⟨a.ex, a.c + c, a.ts, a.lo + c, a.hi + c⟩
def tight (a : AV) : AV := bif a.ex then ⟨true, a.c, a.ts, imax a.lo (a.c + a.ts.least), imin a.hi (a.c + a.ts.most)⟩ else a
/-- A value without an affine form becomes a new variable. -/
def named (a : AV) (k : Nat) : AV := bif a.ex then a else ⟨true, 0, .cons 1 k a.lo a.hi .nil, a.lo, a.hi⟩
end AV

def Ts.allDvd (d : Int) : Ts → Bool
  | .nil => true
  | .cons c _ _ _ r => izero (c % d) && r.allDvd d

def Ts.divAll (d : Int) : Ts → Ts
  | .nil => .nil
  | .cons c k lo hi r => .cons (c / d) k lo hi (r.divAll d)

namespace AV
def div (a : AV) (d : Int) : AV :=
  bif ieq (a.lo / d) (a.hi / d) then const (a.lo / d) else
  bif a.ex && izero (a.c % d) && a.ts.allDvd d then aff (a.c / d) (a.ts.divAll d) else box (a.lo / d) (a.hi / d)

def mod (a : AV) (d : Int) : AV :=
  bif ieq (a.lo / d) (a.hi / d) then a.plus (-(a.lo / d * d)) else box 0 (d - 1)

def wrapU (a : AV) (len : Nat) : AV :=
  bif ieq (a.lo / p2 len) (a.hi / p2 len) then a.plus (-(a.lo / p2 len * p2 len)) else
  bif a.ex then (aff a.c (a.ts.low len)).mod (p2 len) else box 0 (p2 len - 1)

/-- The remainder `r` of `a` by `d`; if it has no form, it is expressed by the quotient, which is named `k`. -/
def rest (a r : AV) (d : Int) (k : Nat) : AV :=
  bif r.ex || !a.ex then r else ⟨true, a.c, a.ts.add (.cons (-d) k (a.lo / d) (a.hi / d) .nil), r.lo, r.hi⟩

def wrap (a : AV) (len : Nat) (sg : Bool) (k : Nat) : AV :=
  bif sg then
    let b := a.plus (p2 (len - 1))
    (b.rest (b.wrapU len) (p2 len) k).plus (-p2 (len - 1))
  else a.rest (a.wrapU len) (p2 len) k

def lt (a b : AV) : AV :=
  let d := (a.add (b.scale (-1))).tight
  bif ineg d.hi then const 1 else bif ineg d.lo then box 0 1 else const 0

def eqz (a : AV) : AV := bif ile 1 a.lo || ineg a.hi then const 0 else bif a.isConst then const 1 else box 0 1

def ite (c a b : AV) : AV :=
  bif ile 1 c.lo || ineg c.hi then a else bif c.isConst then b else box (imin a.lo b.lo) (imax a.hi b.hi)

def mul (a b : AV) : AV :=
  bif a.isConst then b.scale a.lo else bif b.isConst then a.scale b.lo else
  box (imin (imin (a.lo * b.lo) (a.lo * b.hi)) (imin (a.hi * b.lo) (a.hi * b.hi)))
    (imax (imax (a.lo * b.lo) (a.lo * b.hi)) (imax (a.hi * b.lo) (a.hi * b.hi)))

/-- The values that the low `len` bits can take. -/
def kinds (a : AV) (len : Nat) : List Bool :=
  bif a.isConst then bif izero (a.lo % p2 len) then [false] else bif izero ((a.lo + 1) % p2 len) then [true] else [false, true]
  else [false, true]

def passes (imm : Nat) (ka kb kc : List Bool) (f : Bool → Bool → Bool → Bool) : Bool :=
  ka.all fun x => kb.all fun y => kc.all fun z => imm.testBit (4 * x.toNat + 2 * y.toNat + z.toNat) == f x y z

def bit (imm len : Nat) (a b c : AV) : AV :=
  bif a.isConst && b.isConst && c.isConst then const (ternI imm len a.lo b.lo c.lo) else
  let (ka, kb, kc) := (a.kinds len, b.kinds len, c.kinds len)
  bif Nat.ble len 64 then
    bif passes imm ka kb kc (fun x _ _ => x) then a.wrapU len else
    bif passes imm ka kb kc (fun _ y _ => y) then b.wrapU len else
    bif passes imm ka kb kc (fun _ _ z => z) then c.wrapU len else
    bif passes imm ka kb kc (fun _ _ _ => false) then const 0 else box 0 (p2 len - 1)
  else box 0 (p2 len - 1)

def pick (a : AV) (t : List Nat) : AV := bif a.isConst then const (pickI t a.lo) else box 0 (t.foldr Nat.max 0 : Nat)

def shr (a b : AV) : AV := bif b.isConst then a.div (p2 b.lo.toNat) else box (imin a.lo 0) (imax a.hi 0)
end AV

def termsA (env : Nat → AV) (c : Int) : List (Int × Nat) → AV
  | [] => .const c
  | t :: r => ((env t.2).scale t.1).add (termsA env c r)

def Opd.abs (o : Opd) (env : Nat → AV) : AV :=
  let a := (termsA env o.a.c o.a.terms).tight
  bif Nat.beq o.s 0 then a else a.div (p2 o.s)

def ROp.abs (env : Nat → AV) : ROp → Option AV
  | .lin a => some (a.abs env)
  | .div a d => bif Nat.beq d 0 then none else some ((a.abs env).div d)
  | .mod a d => bif Nat.beq d 0 then none else some ((a.abs env).mod d)
  | .lt a b => some ((a.abs env).lt (b.abs env))
  | .eqz a => some (a.abs env).eqz
  | .ite c a b => some ((c.abs env).ite (a.abs env) (b.abs env))
  | .mul a b => some ((a.abs env).mul (b.abs env))
  | .bit imm len a b c => some (.bit imm len (a.abs env) (b.abs env) (c.abs env))
  | .pick a t => some ((a.abs env).pick t)
  | .shr a b => some ((a.abs env).shr (b.abs env))

/-- A step names its value `k` and the quotient of its reduction `k + 1`. -/
def RStep.abs (s : RStep) (env : Nat → AV) (k : Nat) : Option AV :=
  match s.op.abs env with
  | none => none
  | some a =>
    bif Nat.beq s.len 0 then
      match s.op with
      | .mod x d => some (((x.abs env).rest a d (Nat.succ k)).named k)
      | _ => some (a.named k)
    else some ((a.wrap s.len s.sg (Nat.succ k)).named k)

def arun : List RStep → Nat → Nat → (Nat → AV) → AV → Option AV
  | [], _, _, _, last => some last
  | s :: r, n, k, env, _ =>
    match s.abs env k with
    | some v => arun r (Nat.succ n) (Nat.add k 2) (push n v env) v
    | none => none

def leaves : Box → Nat → Nat → AV
  | [], _ => fun _ => .const 0
  | b :: r, i => push i (bif ieq b.1 b.2 then .const b.1 else ⟨true, 0, .cons 1 i b.1 b.2 .nil, b.1, b.2⟩) (leaves r (Nat.succ i))

def argAbs (env : Nat → AV) (a : Lin × Nat) : AV :=
  bif Nat.beq a.2 0 then termsA env a.1.c a.1.terms else (termsA env a.1.c a.1.terms).tight.mod a.2

def argsOf {α : Type} (zero : α) (env : Lin × Nat → α) : List (Lin × Nat) → Nat → Nat → α
  | [], _ => fun _ => zero
  | a :: r, i => push i (env a) (argsOf zero env r (Nat.succ i))

def Target.abs (env : Nat → AV) (k : Nat) : Target → Option AV
  | .fn c d g args =>
    bif g.isEmpty then none else
    match arun (g.map RStep.of) args.length k (argsOf (.const 0) (argAbs env) args 0) (.const 0) with
    | some a => some ((a.scale d).plus c)
    | none => none
  | .lin a => some (termsA env a.c a.terms)

def divides (m : Nat) (a : Int) : Bool := izero (a % m)

def Lemma.piece (L : Lemma) (b : Box) : Bool :=
  match arun L.steps L.box.length L.box.length (leaves b 0) (.const 0),
    L.target.abs (leaves b 0) (Nat.add L.box.length (Nat.mul 2 L.steps.length)) with
  | some r, some t =>
    let d := (r.add (t.scale (-1))).tight
    ile L.lo r.lo && ile r.hi L.hi &&
      (bif d.isConst then divides L.m d.lo else d.ex && divides L.m d.c && d.ts.allDvd L.m)
  | _, _ => false

def corner : Box → Nat → Nat → Int
  | [], _ => fun _ => 0
  | b :: r, i => push i b.1 (corner r (Nat.succ i))

def Target.run (ν : Nat → Int) : Target → Option Int
  | .fn c d g args => bif g.isEmpty then none else some (c + d * rrun (g.map RStep.of) args.length (argsOf 0 (argVal ν) args 0) 0)
  | .lin a => some (a.eval ν)

def Lemma.point (L : Lemma) (b : Box) : Bool :=
  b.all (fun x => ieq x.1 x.2) &&
  match L.target.run (corner b 0) with
  | some t => force (L.result (corner b 0)) fun r => ile L.lo r && ile r L.hi && divides L.m (r - t)
  | none => false

inductive Cut where
  | piece
  | point
  | split (i : Nat) (last : Int) (l r : Cut)   -- up to last, and above
  | each (i : Nat) (r : Cut)
  deriving Repr, Inhabited

def Box.lo (b : Box) (i : Nat) : Int := (b.getD i (0, 0)).1
def Box.hi (b : Box) (i : Nat) : Int := (b.getD i (0, 0)).2

def eachFrom (f : Int → Bool) : Nat → Int → Bool
  | 0, _ => true
  | n + 1, v => force v fun v => f v && eachFrom f n (v + 1)

def Cut.check (L : Lemma) : Cut → Box → Bool
  | .piece, b => L.piece b
  | .point, b => L.point b
  | .split i x l r, b => l.check L (b.set i (b.lo i, x)) && r.check L (b.set i (x + 1, b.hi i))
  | .each i r, b => eachFrom (fun v => r.check L (b.set i (v, v))) (b.hi i + 1 - b.lo i).toNat (b.lo i)

def Lemma.check (L : Lemma) (c : Cut) (b : Box) : Bool := Nat.beq b.length L.box.length && c.check L b

end PQ.Lanes
