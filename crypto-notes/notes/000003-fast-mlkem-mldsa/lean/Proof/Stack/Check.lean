import Isa.Sym.Trie
import Isa.A64.Abi
/-!
# A check of the use of the stack

The check follows the control flow from a label. At each instruction it knows the stack pointer, the bytes of the stack that were written
and have not been below the red zone since, and the places of return addresses. Positions count from 1024 bytes below the stack pointer at the call.
-/
namespace PQ.Stack
open Isa Isa.Core Isa.X86 Isa.Sym

def srcFree (l : Loc) : Src → Bool
  | .loc k => !Nat.beq k l
  | _ => true

/-- The expression does not read `l`. -/
def free (l : Loc) : E → Bool
  | .src s => srcFree l s
  | .sym _ | .next => true
  | .op _ a b c => free l a && free l b && free l c
  | .sel x alts => free l x && alts.all (srcFree l)

/-- The expression is `l` plus a constant. -/
def offset (l : Loc) : E → Option W
  | .src (.loc k) => if k = l then some 0 else none
  | .op .add (.src (.loc k)) (.src (.c v)) _ => if k = l then some v else none
  | .op .sub (.src (.loc k)) (.src (.c v)) _ => if k = l then some (-v) else none
  | _ => none

inductive Tag where
  | next | code (j : Nat) | link | word (t : Nat) | other
  deriving DecidableEq, Repr

def tag (lr : Loc) : E → Tag
  | .next => .next
  | .sym (.code j) => .code j
  | .src (.loc k) => if k = lr then .link else .other
  | .src (.m t) => .word t
  | _ => .other

/-- An access at the stack pointer plus `off`. -/
structure Use where
  off : W
  size : Nat
  load : Bool
  store : List Tag
  deriving DecidableEq, Repr

inductive Kind where
  | plain
  | full (use : Option Use) (move : W) (link : Option Tag) (falls : Bool) (target : Option Tag)
  deriving DecidableEq, Repr

/-- The stack pointer, the link register (on x86-64 a location that nothing writes), the red zone, and the end of what may be read. -/
structure Arch where
  sp : Loc
  lr : Loc
  red : Nat
  stop : Nat
  fixed : List Loc

variable (G : Arch)

def useOf : Option Access → Option (Option Use)
  | none => some none
  | some x =>
    if x.store.all (free G.sp) then
      if free G.sp x.addr then some none else (offset G.sp x.addr).map fun o => some ⟨o, x.size, x.load, x.store.map (tag G.lr)⟩
    else none

def moveOf (μ : Micro) : Option W :=
  match μ.sets.filter (·.1 == G.sp) with
  | [] => some 0
  | [p] => offset G.sp p.2
  | _ => none

def linkOf (μ : Micro) : Option Tag :=
  if μ.undef.contains G.lr then some .other else
  match μ.sets.filter (·.1 == G.lr) with
  | [] => none
  | [p] => some (tag G.lr p.2)
  | _ => some .other

def nextOf : Next → Option (Bool × Option Tag)
  | .fall => some (true, none)
  | .jump t => if free G.sp t then some (false, some (tag G.lr t)) else none
  | .branch c t => if free G.sp c && free G.sp t then some (true, some (tag G.lr t)) else none

def tidy (μ : Micro) : Bool :=
  μ.sets.all (fun p => !G.fixed.contains p.1 && (p.1 == G.sp || free G.sp p.2)) && μ.undef.all fun l => !G.fixed.contains l && l != G.sp

def full (μ : Micro) : Option Kind :=
  if tidy G μ then
    (useOf G μ.acc).bind fun u => (moveOf G μ).bind fun m => (nextOf G μ.next).map fun n => .full u m (linkOf G μ) n.1 n.2
  else none

def kind (μ : Micro) : Option Kind := (full G μ).map fun k => if k = .full none 0 none true none then .plain else k

def kinds : Trie (Mn × Micro) → Trie Kind
  | .nil => .nil
  | .node v l r => .node (v.bind (kind G ·.2)) (kinds l) (kinds r)

/-- A return address: that of the call (`none`), or an instruction. -/
abbrev Ret := Option Nat

structure St where
  sp : Nat
  live : Nat
  link : Option Ret
  rets : List (Nat × Ret)
  deriving DecidableEq, Repr

def bits (o n : Nat) : Nat := (2 ^ n - 1) <<< o

/-- The value of an expression; `ld` is the position and the size of the load. -/
def Tag.val (pc : Nat) (A : St) (ld : Option (Nat × Nat)) : Tag → Option Ret
  | .next => some (some (pc + 1))
  | .code j => some (some j)
  | .link => A.link
  | .word t => ld.bind fun x => if 8 * t + 8 ≤ x.2 then A.rets.lookup (x.1 + 8 * t) else none
  | .other => none

def moved (h : Nat) (k : W) : Nat := (BitVec.ofNat 64 h + k).toNat

/-- The load, the live bytes and the return addresses after the access. -/
def access (pc : Nat) (A : St) : Option Use → Option (Option (Nat × Nat) × Nat × List (Nat × Ret))
  | none => some (none, A.live, A.rets)
  | some u =>
    let o := moved A.sp u.off
    let ld := if u.load then some (o, u.size) else none
    if A.sp ≤ o + G.red ∧ o + u.size ≤ G.stop ∧ (u.load = true → A.live &&& bits o u.size = bits o u.size) then
      if u.store.isEmpty then some (ld, A.live, A.rets)
      else if o + u.size ≤ 1024 then
        some (ld, A.live ||| bits o u.size, (u.store.zipIdx.filterMap fun x =>
          if 8 * x.2 + 8 ≤ u.size then (x.1.val pc A ld).map (o + 8 * x.2, ·) else none) ++
          A.rets.filter fun r => r.1 + 8 ≤ o || o + u.size ≤ r.1)
      else none
    else none

def lift (A : St) (move : W) : St :=
  if move = 0 then A else
    let h := moved A.sp move
    ⟨h, A.live >>> (h - G.red) <<< (h - G.red), A.link, A.rets.filter (h - G.red ≤ ·.1)⟩

def Kind.step (pc : Nat) (A : St) : Kind → Option (St × List Ret)
  | .plain => some (A, [some (pc + 1)])
  | .full use move link falls target =>
    (access G pc A use).bind fun a =>
      let fall := if falls then [some (pc + 1)] else []
      let A' := lift G ⟨A.sp, a.2.1, link.elim A.link (·.val pc A a.1), a.2.2⟩ move
      match target with
      | none => some (A', fall)
      | some t => (t.val pc A a.1).map fun r => (A', r :: fall)

def St.inside (A : St) : Bool := Nat.ble 512 A.sp && Nat.ble A.sp 1024

abbrev Cuts := List (Nat × St)

def known (cuts : Cuts) (pc : Nat) (A : St) : Bool := cuts.any fun c => Nat.beq c.1 pc && decide (c.2 = A)

/-- Straight-line code from `pc` on leads to the return or to states of `cuts`. -/
def walk (K : Trie Kind) (cuts : Cuts) : Nat → Nat → St → Bool
  | 0, _, _ => false
  | n + 1, pc, A =>
    match K.get pc with
    | none => false
    | some .plain => walk K cuts n (pc + 1) A
    | some k =>
      match k.step G pc A with
      | none => false
      | some (A', [some j]) => A'.inside && if j = pc + 1 then walk K cuts n j A' else known cuts j A'
      | some (A', l) => l.all fun r => r.elim true fun j => A'.inside && known cuts j A'

def closed (K : Trie Kind) (cuts : Cuts) (n : Nat) : Bool := cuts.all fun c => c.2.inside && walk G K cuts n c.1 c.2

def arch (a64 : Bool) (fixed : List Loc) : Arch :=
  if a64 then ⟨A64.spLoc, A64.link, 0, 1024, fixed⟩ else ⟨X86.rsp, Loc.count, 128, 1032, fixed⟩

def start (a64 : Bool) : St := if a64 then ⟨1024, 0, some none, []⟩ else ⟨1024, bits 1024 8, none, [(1024, none)]⟩

/-- The states at jumps, found by a search that the check does not trust; the second list holds the instructions that are refused. -/
partial def search (K : Trie Kind) (todo seen : Cuts) (bad : List Nat := []) : Cuts × List Nat :=
  match todo with
  | [] => (seen, bad)
  | c :: r => if known seen c.1 c.2 then search K r seen bad else go c.1 c.2 r (c :: seen)
where go (pc : Nat) (A : St) (r seen : Cuts) : Cuts × List Nat :=
  match (K.get pc).bind (·.step G pc A) with
  | none => search K r seen (pc :: bad)
  | some (A', l) =>
    if l.any (·.isSome) && !A'.inside then search K r seen (pc :: bad)
    else if l = [some (pc + 1)] then go (pc + 1) A' r seen else search K (l.filterMap (·.map (·, A')) ++ r) seen bad

end PQ.Stack
