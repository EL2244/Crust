import NistP.Machine.Strict.Rules
import Isa.Sym.Exec
/-!
# A checker for the rules of `Strict`

The function is run once, flat, on abstract values, for one residue of the stack pointer.  A value is a constant, an address
relative to a base, a word that is the same in the plain and in the watched run (`same`), or one that may differ (`junk`).
The proofs are in `Sound.lean`.  Nothing here is trusted.
-/
namespace Isa.Strict
open Isa.Core X86

inductive Base where
  | stk               -- the lowest byte of the function's stack
  | arg (i : Nat)     -- argument i
  | dat (j : Nat)     -- data block j
  | code (i : Nat)    -- instruction i
  | ret               -- the return address
  deriving DecidableEq, Repr, Inhabited

inductive V where
  | c (w : W)
  | p (b : Base) (o : W)
  | same
  | junk
  deriving DecidableEq, Repr, Inhabited

/-- A byte of the stack: `stale` if others may have written it since the function did. -/
inductive Cell where
  | same
  | stale
  | junk
  | byte (b : Byte)
  | part (b : Base) (o : W) (k : Nat)    -- byte k of the address
  deriving DecidableEq, Repr, Inhabited

def V.isJunk : V → Bool
  | .junk => true
  | _ => false

structure Cfg where
  p : Program
  g : Sig
  code : Array Instr
  sems : Array (Option Micro)
  data : Array Data
  m : Nat          -- the floor of the stack is r modulo m
  r : Nat
  once : Bool      -- buffers are volatile and touched once
  deriving Inhabited

structure St where
  regs : Array V
  stk : Array Cell
  pc : Nat
  t : Nat
  marks : Array (Array Nat)   -- for each argument and byte: 0, or 1 + the step that touched it
  wrote : Bool
  calls : List Nat
  low : Nat
  wide : Bool
  flags : Bool
  done : Bool
  deriving Inhabited

def getReg (regs : Array V) (l : Loc) : V := regs.getD l .same

def srcV (regs : Array V) (ld : Array V) : Src → V
  | .loc l => getReg regs l
  | .m i => ld.getD i (.c 0)
  | .c v => .c v

def symV : Sym → V
  | .code j => .p (.code j) 0
  | .data j => .p (.dat j) 0

/-- The residue of the floor of the stack modulo 2^k, if known. -/
def Cfg.res (C : Cfg) (k : Nat) : Option Nat :=
  if k ≤ 64 ∧ C.m % 2 ^ k = 0 then some (C.r % 2 ^ k) else none

/-- Offsets below the end of a region of the base. -/
def Cfg.within (C : Cfg) : Base → W → Bool
  | .stk, o => o.toNat < C.g.stack + 8
  | .arg i, o => match C.g.args[i]? with | some a => o.toNat < a.size | none => false
  | .dat j, o => match C.data[j]? with | some d => o.toNat < d.size | none => false
  | _, _ => false

def ptrOp (C : Cfg) (o : Op) (a b c : V) : Option V :=
  match o, a, b with
  | .add, .p x u, .c v => some (.p x (u + v))
  | .add, .c v, .p x u => some (.p x (v + u))
  | .adc, .p x u, .c v => match c with | .c w => some (.p x (u + v + (w &&& 1))) | _ => none
  | .sub, .p x u, .c v => some (.p x (u - v))
  | .sub, .p x u, .p y v => if x = y then some (.c (u - v)) else none
  | .xor, .p x u, .p y v => if x = y ∧ u = v then some (.c 0) else none
  | .and, .p x u, .p y v => if x = y ∧ u = v then some (.p x u) else none
  | .or, .p x u, .p y v => if x = y ∧ u = v then some (.p x u) else none
  | .eqz, .p x u, _ => if 0 < u.toNat ∧ C.within x u = true then some (.c 0) else none
  | .ext lo n, .p x u, _ => if lo = 0 ∧ 64 ≤ n then some (.p x u) else none
  | .and, .p .stk u, .c v =>
    match Sym.mask? v with
    | some (lo, len) =>
      if lo + len = 64 then (C.res lo).map fun r => .p .stk (u - BitVec.ofNat 64 ((r + u.toNat) % 2 ^ lo))
      else (C.res (lo + len)).map fun r => .c (BitVec.ofNat 64 ((r + u.toNat) % 2 ^ (lo + len)) &&& v)
    | none => none
  | .borrow w, .p x u, .p y v =>
    if w = 64 ∧ x = y ∧ c = .c 0 ∧ C.within x u = true ∧ C.within x v = true then some (.c (W.ofBool (u.toNat < v.toNat))) else none
  | _, _, _ => none

def V.const? : V → Option W
  | .c w => some w
  | _ => none

/-- The condition of a selection, if it is known. -/
def muxConst (o : Op) (v : V) : Option W := if o = .mux then v.const? else none

/-- An operation on abstract values. -/
def opV (C : Cfg) (o : Op) (a b c : V) : V :=
  match a, b, c with
  | .c x, .c y, .c z => .c (o.eval x y z)
  | _, _, _ =>
    match ptrOp C o a b c with
    | some v => v
    | none =>
      if (o = .and ∨ o = .mul) ∧ (a = .c 0 ∨ b = .c 0) then .c 0
      else if a.isJunk || b.isJunk || c.isJunk then .junk else .same

def evalV (C : Cfg) (i : Nat) (regs ld : Array V) : E → V
  | .src s => srcV regs ld s
  | .sym s => symV s
  | .next => .p (.code (i + 1)) 0
  | .op o a b c =>
    match Sym.andExt o a b with
    | some (s, v) => opV C .and (srcV regs ld s) (.c v) (.c 0)
    | none =>
      if Sym.cancels o && Sym.sameE a b then opV C o (.c 0) (.c 0) (evalV C i regs ld c)
      else
        match muxConst o (evalV C i regs ld a) with
        | some v => if v = 0 then evalV C i regs ld c else evalV C i regs ld b
        | none => opV C o (evalV C i regs ld a) (evalV C i regs ld b) (evalV C i regs ld c)
  | .sel x alts =>
    match (evalV C i regs ld x).const? with
    | some v => srcV regs ld (alts.getD v.toNat (.c 0))
    | none => if (evalV C i regs ld x).isJunk || alts.any (fun s => (srcV regs ld s).isJunk) then .junk else .same

/-! ## Memory -/

def cellOf (v : V) (k : Nat) : Cell :=
  match v with
  | .c w => .byte (byteOf [w] k)
  | .p b o => .part b o k
  | .same => .same
  | .junk => .junk

def Cell.firm : Cell → Bool
  | .stale | .junk => false
  | _ => true

/-- The little-endian number of cells that are all known bytes. -/
def bytesNat : List Cell → Option Nat
  | [] => some 0
  | .byte b :: r => (bytesNat r).map fun n => b.toNat + 256 * n
  | _ => none

/-- The eight cells of an address. -/
def isWord (b : Base) (o : W) (cs : List Cell) : Bool := cs == (List.range 8).map (Cell.part b o)

/-- The word made of the cells `cs` (at most eight). -/
def wordBytes (cs : List Cell) : V :=
  match bytesNat cs with
  | some n => .c (BitVec.ofNat 64 n)
  | none => if cs.all Cell.firm then .same else .junk

def wordOf (cs : List Cell) : V :=
  match cs with
  | .part b o 0 :: _ => if isWord b o cs then .p b o else if cs.all Cell.firm then .same else .junk
  | _ => wordBytes cs

def cellsAt (stk : Array Cell) : Nat → Nat → List Cell
  | _, 0 => []
  | o, n + 1 => stk.getD o .junk :: cellsAt stk (o + 1) n

def loadStk (stk : Array Cell) (o size : Nat) : Array V :=
  ((List.range ((size + 7) / 8)).map fun k => wordOf (cellsAt stk (o + 8 * k) (min 8 (size - 8 * k)))).toArray

def storeStk (stk : Array Cell) (o size : Nat) (ws : List V) : Array Cell :=
  (List.range size).foldl (fun a j => a.set! (o + j) (cellOf (ws.getD (j / 8) (.c 0)) (j % 8))) stk

def dataBytes (d : Data) : Nat → Nat → List Cell
  | _, 0 => []
  | o, n + 1 => .byte (byteOf d.words o) :: dataBytes d (o + 1) n

def loadData (d : Data) (o size : Nat) : Array V :=
  ((List.range ((size + 7) / 8)).map fun k =>
    if (o + 8 * k) % 8 = 0 ∧ 8 ≤ size - 8 * k then V.c (d.words.getD ((o + 8 * k) / 8) 0)
    else wordOf (dataBytes d (o + 8 * k) (min 8 (size - 8 * k)))).toArray

/-- The bytes `lo .. hi-1` of the stack become stale, unless they are junk. -/
def staleFrom (stk : Array Cell) (lo hi : Nat) : Array Cell :=
  (List.range (hi - lo)).foldl (fun a j => a.modify (lo + j) fun c => if c = .junk then .junk else .stale) stk

@[irreducible] def redLine (sp : Nat) : Nat := sp - redZone

/-! ## A step -/

def St.sp (S : St) : Option Nat :=
  match getReg S.regs rsp with
  | .p .stk o => some o.toNat
  | _ => none

def markAll (ms : Array (Array Nat)) (i o size v : Nat) : Array (Array Nat) :=
  ms.modify i fun a => (List.range size).foldl (fun a j => a.set! (o + j) v) a

def allZero (ms : Array (Array Nat)) (i o size : Nat) : Bool :=
  (List.range size).all fun j => (ms.getD i #[]).getD (o + j) 1 == 0

/-- What an access gives: loaded words, stack and marks after it, whether an output has been written, the lowest stack byte touched. -/
abbrev AccRes := Array V × Array Cell × Array (Array Nat) × Bool × Nat

def storesV (C : Cfg) (S : St) (x : Access) (ld : Array V) : List V := x.store.map (evalV C S.pc S.regs ld)

def accStk (C : Cfg) (S : St) (sp : Nat) (i : Instr) (x : Access) (o : W) : Option AccRes :=
  if o.toNat + x.size ≤ (if x.store.isEmpty then C.g.stack + 8 else C.g.stack) ∧ o.toNat < C.g.stack + 8 ∧
      redLine sp ≤ o.toNat ∧ (0 < x.size → o.toNat < C.g.stack → S.low ≤ o.toNat + pageSize) then
    some (if x.load then loadStk S.stk o.toNat x.size else #[],
      if x.store.isEmpty then S.stk
      else storeStk S.stk o.toNat x.size (storesV C S x (if x.load then loadStk S.stk o.toNat x.size else #[])),
      S.marks, S.wrote, if 0 < x.size ∧ i.mask = 0 ∧ o.toNat < C.g.stack then min S.low o.toNat else S.low)
  else none

def accDat (C : Cfg) (S : St) (x : Access) (j : Nat) (o : W) : Option AccRes :=
  match C.data[j]? with
  | some d => if x.store = [] ∧ x.load = true ∧ o.toNat + x.size ≤ d.size then
      some (loadData d o.toNat x.size, S.stk, S.marks, S.wrote, S.low) else none
  | none => none

def sames (size : Nat) : Array V := Array.replicate ((size + 7) / 8) V.same

def accArg (C : Cfg) (S : St) (x : Access) (i : Nat) (o : W) : Option AccRes :=
  match C.g.args[i]? with
  | some a =>
    if o.toNat + x.size ≤ a.size ∧ 0 < x.size then
      if C.once = false then
        if (storesV C S x (if x.load then sames x.size else #[])).all (!·.isJunk) ∧ (x.store ≠ [] → a.out = true) then
          some (if x.load then sames x.size else #[], S.stk, S.marks, S.wrote, S.low)
        else none
      else if a.out then
        if x.store ≠ [] ∧ x.load = false ∧ (storesV C S x #[]).all (!·.isJunk) ∧ allZero S.marks i o.toNat x.size then
          some (#[], S.stk, markAll S.marks i o.toNat x.size 1, true, S.low)
        else none
      else if x.store = [] ∧ x.load = true ∧ S.wrote = false ∧ allZero S.marks i o.toNat x.size then
        some (sames x.size, S.stk, markAll S.marks i o.toNat x.size (S.t + 1), S.wrote, S.low)
      else none
    else none
  | none => none

/-- The memory access. -/
def access (C : Cfg) (S : St) (sp : Nat) (i : Instr) : Option Access → Option AccRes
  | none => some (#[], S.stk, S.marks, S.wrote, S.low)
  | some x =>
    match evalV C S.pc S.regs #[] x.addr with
    | .p .stk o => accStk C S sp i x o
    | .p (.dat j) o => accDat C S x j o
    | .p (.arg i) o => accArg C S x i o
    | _ => none

def setsV (C : Cfg) (i : Nat) (regs ld : Array V) : List (Loc × E) → Array V → Option (Array V)
  | [], out => some out
  | (l, e) :: r, out => if l < out.size then setsV C i regs ld r (out.set! l (evalV C i regs ld e)) else none

def undefV : List Loc → Array V → Option (Array V)
  | [], out => some out
  | l :: r, out => if l < out.size then undefV r (out.set! l .same) else none

/-- The next instruction and the open calls; `none` for the return from the function. -/
def nextV (C : Cfg) (S : St) (ld : Array V) (i : Instr) : Next → Option (Option Nat × List Nat)
  | .fall => if i.mn = .s .call ∨ i.mn = .s .ret then none else some (some (S.pc + 1), S.calls)
  | .jump t =>
    match evalV C S.pc S.regs ld t with
    | .p (.code j) 0 =>
      if i.mn = .s .call then some (some j, (S.pc + 1) :: S.calls)
      else if i.mn = .s .ret then (if S.calls.head? = some j then some (some j, S.calls.tail) else none)
      else some (some j, S.calls)
    | .p .ret 0 => if i.mn = .s .ret ∧ S.calls = [] then some (none, []) else none
    | _ => none
  | .branch c t =>
    if i.mn = .s .call ∨ i.mn = .s .ret then none else
    match evalV C S.pc S.regs ld c with
    | .c v =>
      if v = 0 then some (some (S.pc + 1), S.calls) else
      match evalV C S.pc S.regs ld t with
      | .p (.code j) 0 => some (some j, S.calls)
      | _ => none
    | _ => none

/-- The registers, stack, marks, whether an output was written, the lowest byte, the next instruction and the open calls after a step. -/
abbrev Out := Array V × Array Cell × Array (Array Nat) × Bool × Nat × Option Nat × List Nat

def stepCore (C : Cfg) (S : St) (i : Instr) (μ : Micro) (sp : Nat) : Option Out :=
  match access C S sp i μ.acc with
  | none => none
  | some (ld, stk, marks, wrote, low) =>
    if (μ.leaks ++ μ.require).any (fun e => (evalV C S.pc S.regs ld e).isJunk) then none else
    match setsV C S.pc S.regs ld μ.sets S.regs, nextV C S ld i μ.next with
    | some regs1, some (pc, calls) => (undefV μ.undef regs1).map fun regs => (regs, stk, marks, wrote, low, pc, calls)
    | _, _ => none

def stOf (S : St) (i : Instr) (μ : Micro) (r : Out) : St :=
  { regs := r.1, stk := r.2.1, pc := r.2.2.2.2.2.1.getD 0, t := S.t + 1, marks := r.2.2.1, wrote := r.2.2.2.1
    calls := r.2.2.2.2.2.2, low := r.2.2.2.2.1
    wide := i.mn ≠ .v .vzeroupper ∧ i.mn ≠ .v .vzeroall ∧ (S.wide ∨ i.wide)
    flags := !i.zeroes ∧ (S.flags ∨ μ.flags), done := r.2.2.2.2.2.1.isNone }

def St.withStk (S : St) (x : Array Cell) : St := { S with stk := x }

/-- The state after a step, with the checks on the stack pointer. -/
def after (C : Cfg) (S : St) (i : Instr) (μ : Micro) (sp : Nat) (r : Out) : Option St :=
  match (stOf S i μ r).sp with
  | some sp' =>
    if r.2.2.2.2.2.1.isNone then (if sp' = C.g.stack + 8 then some (stOf S i μ r) else none)
    else if sp' ≤ C.g.stack then some ((stOf S i μ r).withStk (staleFrom r.2.1 (redLine sp) (max (redLine sp) (redLine sp'))))
    else none
  | none => none

def step (C : Cfg) (S : St) : Option St :=
  match C.code[S.pc]?, C.sems[S.pc]?, S.sp with
  | some i, some (some μ), some sp =>
    if S.done ∨ C.g.stack < sp ∨ S.low > sp + pageSize then none else (stepCore C S i μ sp).bind (after C S i μ sp)
  | _, _, _ => none

def run (C : Cfg) : Nat → St → Option St
  | 0, S => some S
  | n + 1, S => if S.done then some S else (step C S).bind (run C n)

/-! ## Start and end -/

def Cfg.start (C : Cfg) (entry : Nat) : St :=
  let g := C.g
  let regs := (Array.replicate Loc.count V.same).set! rsp (.p .stk (BitVec.ofNat 64 g.stack))
  let regs := (List.range g.args.length).foldl (fun a i => a.set! (argReg i) (.p (.arg i) 0)) regs
  let regs := match g.mx with | some v => regs.set! Loc.mxcsr (.c v) | none => regs
  let stk := ((List.range g.stack).map (fun o => if o + redZone < g.stack then Cell.stale else Cell.same)).toArray ++
    ((List.range 8).map (Cell.part .ret 0)).toArray
  { regs := regs, stk := stk, pc := entry, t := 0
    marks := g.args.toArray.map fun a => Array.replicate a.size 0
    wrote := !C.once, calls := [], low := g.stack, wide := false, flags := false, done := false }

def St.final (C : Cfg) (S : St) : Bool :=
  S.done && S.calls.isEmpty && (!C.g.clears || (!S.wide && !S.flags)) &&
    S.regs.all (!·.isJunk) && S.stk.all (· != .junk)

def Cfg.of (p : Program) (g : Sig) (m r : Nat) : Cfg :=
  { p, g, code := p.code.toArray, sems := p.code.toArray.map sem, data := p.data.toArray, m, r, once := g.alias }

/-- The check for calls whose stack has its floor at r modulo m, in at most `fuel` steps. -/
def checkAt (p : Program) (g : Sig) (m r fuel : Nat) : Bool :=
  let C := Cfg.of p g m r
  match run C fuel (C.start g.entry) with
  | some S => S.final C
  | none => false

/-- The check for all calls: for each floor of the stack modulo `m` (a multiple of 16) that the convention allows. -/
def check (p : Program) (g : Sig) (m fuel : Nat) : Bool :=
  m % 16 == 0 && 0 < m && g.args.length ≤ 6 && g.stack < 2 ^ 32 &&
    (List.range m).all fun r => (r + g.stack) % 16 != 8 || checkAt p g m r fuel

end Isa.Strict
