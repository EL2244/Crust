import NistP.Machine.Strict.OrderCheck
/-! # The checker of `Strict` with tables in place of arrays, for the kernel (proofs in `FlatSound`)

Most registers and most bytes of the stack are `same`.  The bits of a number say which are not; only these are in a table. -/
namespace NistP.Kernel.Flat
open Isa Isa.Core Isa.X86 Isa.Sym Isa.Strict

/-- `k a`; the kernel evaluates `a` first. -/
@[inline] def force {α : Type} (a : Nat) (k : Nat → α) : α :=
  Nat.casesOn (motive := fun _ => (Nat → α) → α) (Nat.add 1 a) (fun k => k 0) (fun m k => k m) k

def bit (m l : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight m l) 1) 1

def one (l : Nat) : Nat := Nat.shiftLeft 1 l

/-- The bits `o .. o + n - 1`. -/
def span (o n : Nat) : Nat := Nat.shiftLeft (Nat.pred (Nat.shiftLeft 1 n)) o

def clear (m k : Nat) : Nat := Nat.xor m (Nat.land m k)

/-- The same without long numbers where the bits lie above those of m. -/
def free (m o n : Nat) : Bool := bif Nat.beq (Nat.shiftRight m o) 0 then true else Nat.beq (Nat.land m (span o n)) 0
def wipe (m o n : Nat) : Nat := bif Nat.beq (Nat.shiftRight m o) 0 then m else clear m (span o n)

structure Regs where
  busy : Nat
  zero : Nat
  t : Trie V

def Regs.get (R : Regs) (l : Nat) : V := bif bit R.busy l then (bif bit R.zero l then .c 0 else (R.t.get l).getD .same) else .same

def isZero : V → Bool
  | .c w => Nat.beq w.toNat 0
  | _ => false

def Regs.set (R : Regs) (l : Nat) : V → Regs
  | .same => force (clear R.busy (one l)) fun b => ⟨b, R.zero, R.t⟩
  | v => force (Nat.lor R.busy (one l)) fun b =>
    bif isZero v then force (Nat.lor R.zero (one l)) fun z => ⟨b, z, R.t⟩ else force (clear R.zero (one l)) fun z => ⟨b, z, R.t.set l v⟩

structure Stack where
  busy : Nat
  junk : Nat
  stale : Nat
  t : Trie Strict.Cell
  whole : Nat          -- the bytes of words that were stored whole
  w : Trie V

def stored : Option Strict.Cell → Strict.Cell
  | none | some .junk | some .stale => .same
  | some c => c

def Stack.get (K : Stack) (o : Nat) : Strict.Cell :=
  bif bit K.busy o then (bif bit K.junk o then .junk else bif bit K.stale o then .stale else
    stored (bif bit K.whole o then some (cellOf ((K.w.get (o / 8)).getD .same) (o % 8)) else K.t.get o)) else .same

def Stack.set (K : Stack) (o : Nat) : Strict.Cell → Stack
  | .same => force (clear K.busy (one o)) fun b => { K with busy := b }
  | .junk => force (Nat.lor K.busy (one o)) fun b => force (Nat.lor K.junk (one o)) fun j => { K with busy := b, junk := j }
  | .stale => force (Nat.lor K.busy (one o)) fun b => force (clear K.junk (one o)) fun j => force (Nat.lor K.stale (one o)) fun s => { K with busy := b, junk := j, stale := s }
  | c => force (Nat.lor K.busy (one o)) fun b => force (clear K.junk (one o)) fun j =>
      force (clear K.stale (one o)) fun s => force (clear K.whole (one o)) fun h => ⟨b, j, s, K.t.set o c, h, K.w⟩

/-- The marks of an argument: which bytes have one, and the ranges with their marks less one, the last first. -/
structure Mark where
  size : Nat
  set : Nat
  log : List (Nat × Nat × Nat)

def Mark.get (k : Mark) (j : Nat) : Nat := bif bit k.set j then ((k.log.find? fun e => e.1 ≤ j ∧ j < e.1 + e.2.1).map (·.2.2)).getD 0 + 1 else 0

def zeroT (l : List Mark) (i o size : Nat) : Bool :=
  Nat.beq size 0 || match l[i]? with | some k => Nat.ble (o + size) k.size && Nat.beq (Nat.land k.set (span o size)) 0 | none => false

def markT (l : List Mark) (i o size w : Nat) : List Mark := l.modify i fun k => force (Nat.lor k.set (span o size)) fun s => ⟨k.size, s, (o, size, w) :: k.log⟩

structure T where
  regs : Regs
  stk : Stack
  pc : Nat
  t : Nat
  marks : List Mark
  wrote : Bool
  calls : List Nat
  low : Nat
  wide : Bool
  flags : Bool
  done : Bool

def reg (regs : Regs) (l : Loc) : V := bif Nat.blt l Loc.count then regs.get l else .same

def srcT (regs : Regs) (ld : Array V) : Src → V
  | .loc l => reg regs l
  | .m i => ld.getD i (.c 0)
  | .c v => .c v

/-! The tests of `evalV` with the operation looked at last. -/
def andExtF (o : Op) (a b : E) : Option (Src × W) :=
  match b with
  | .src (.c _) => (match a with | .op _ (.src _) _ _ => Sym.andExt o a b | _ => none)
  | _ => none

def muxF (o : Op) : V → Option W
  | .c w => if o = .mux then some w else none
  | _ => none

def killed (o : Op) (w : W) (c : V) : V :=
  bif Nat.beq w.toNat 0 && decide (o = .and ∨ o = .mul) then .c 0 else bif c.isJunk then .junk else .same

def opF (C : Strict.Cfg) (o : Op) (a b c : V) : V :=
  match a with
  | .same =>
    match b with
    | .c w => killed o w c
    | .junk => .junk
    | _ => bif c.isJunk then .junk else .same
  | .c w => (match b with | .same => killed o w c | _ => opV C o a b c)
  | _ => opV C o a b c

def evalT (C : Strict.Cfg) (i : Nat) (regs : Regs) (ld : Array V) : E → V
  | .src s => srcT regs ld s
  | .sym s => symV s
  | .next => .p (.code (i + 1)) 0
  | .op o a b c =>
    match andExtF o a b with
    | some (s, v) => opF C .and (srcT regs ld s) (.c v) (.c 0)
    | none =>
      if Sym.sameE a b && Sym.cancels o then opV C o (.c 0) (.c 0) (evalT C i regs ld c)
      else
        match muxF o (evalT C i regs ld a) with
        | some v => if v = 0 then evalT C i regs ld c else evalT C i regs ld b
        | none => opF C o (evalT C i regs ld a) (evalT C i regs ld b) (evalT C i regs ld c)
  | .sel x alts =>
    match (evalT C i regs ld x).const? with
    | some v => srcT regs ld (alts.getD v.toNat (.c 0))
    | none => if (evalT C i regs ld x).isJunk || alts.any (fun s => (srcT regs ld s).isJunk) then .junk else .same

def cellsT (stk : Stack) (n : Nat) : Nat → Nat → List Strict.Cell
  | _, 0 => []
  | o, k + 1 => (bif Nat.blt o n then stk.get o else .junk) :: cellsT stk n (o + 1) k

def solid : V → V
  | .junk => .same
  | v => v

def loadT (stk : Stack) (n o size : Nat) : Array V :=
  bif free stk.busy o size && Nat.ble (o + size) n then sames size else
  bif Nat.beq size 8 && Nat.beq (o % 8) 0 && Nat.ble (o + 8) n &&
      Nat.beq ((Nat.shiftRight (clear (Nat.land stk.busy stk.whole) (Nat.lor stk.junk stk.stale)) o) % 256) 255 then
    #[solid ((stk.w.get (o / 8)).getD .same)] else
  ((List.range ((size + 7) / 8)).map fun k => wordOf (cellsT stk n (o + 8 * k) (min 8 (size - 8 * k)))).toArray

def isSame : V → Bool
  | .same => true
  | _ => false

def storeT (stk : Stack) (o size : Nat) (ws : List V) : Stack :=
  bif ws.all isSame && Nat.ble size (8 * ws.length) then force (wipe stk.busy o size) fun b => { stk with busy := b } else
  bif Nat.beq size (8 * ws.length) && Nat.beq (o % 8) 0 && ws.all (!·.isJunk) then force (span o size) fun k =>
    force (Nat.lor stk.busy k) fun b => force (clear stk.junk k) fun j => force (clear stk.stale k) fun s => force (Nat.lor stk.whole k) fun h =>
      ⟨b, j, s, stk.t, h, stk.w.setList (o / 8) ws⟩ else
  (List.range size).foldl (fun a j => a.set (o + j) (cellOf (ws.getD (j / 8) (.c 0)) (j % 8))) stk

def staleT (stk : Stack) (lo hi : Nat) : Stack :=
  bif Nat.ble hi lo then stk else force (span lo (hi - lo)) fun k =>
    force (Nat.lor stk.busy k) fun b => force (clear stk.junk (clear k stk.busy)) fun j => force (Nat.lor stk.stale k) fun s => { stk with busy := b, junk := j, stale := s }

def bytesT (w : Trie W) : Nat → Nat → List Strict.Cell
  | _, 0 => []
  | o, n + 1 => .byte (BitVec.ofNat 8 (((w.get (o / 8)).getD 0).toNat >>> (8 * (o % 8)))) :: bytesT w (o + 1) n

def dataT (w : Trie W) (o size : Nat) : Array V :=
  ((List.range ((size + 7) / 8)).map fun k =>
    if (o + 8 * k) % 8 = 0 ∧ 8 ≤ size - 8 * k then V.c ((w.get ((o + 8 * k) / 8)).getD 0)
    else wordOf (bytesT w (o + 8 * k) (min 8 (size - 8 * k)))).toArray

def wordsOf (l : List Data) : Trie (Trie W) := Trie.ofList (l.map fun d => Trie.ofList d.words)

def T.sp (S : T) : Option Nat :=
  match reg S.regs Isa.rsp with
  | .p .stk o => some o.toNat
  | _ => none

abbrev Acc := Array V × Stack × List Mark × Bool × Nat

def storesT (C : Strict.Cfg) (S : T) (x : Access) (ld : Array V) : List V := x.store.map (evalT C S.pc S.regs ld)

def stkT (C : Strict.Cfg) (S : T) (sp : Nat) (i : Instr) (x : Access) (o : W) : Option Acc :=
  if o.toNat + x.size ≤ (if x.store.isEmpty then C.g.stack + 8 else C.g.stack) ∧ o.toNat < C.g.stack + 8 ∧
      redLine sp ≤ o.toNat ∧ (0 < x.size → o.toNat < C.g.stack → S.low ≤ o.toNat + pageSize) then
    some (if x.load then loadT S.stk (C.g.stack + 8) o.toNat x.size else #[],
      if x.store.isEmpty then S.stk
      else storeT S.stk o.toNat x.size (storesT C S x (if x.load then loadT S.stk (C.g.stack + 8) o.toNat x.size else #[])),
      S.marks, S.wrote, if 0 < x.size ∧ i.mask = 0 ∧ o.toNat < C.g.stack then min S.low o.toNat else S.low)
  else none

def datT (C : Strict.Cfg) (D : Trie (Trie W)) (S : T) (x : Access) (j : Nat) (o : W) : Option Acc :=
  match C.data[j]? with
  | some d => if x.store = [] ∧ x.load = true ∧ o.toNat + x.size ≤ d.size then
      some (dataT ((D.get j).getD .nil) o.toNat x.size, S.stk, S.marks, S.wrote, S.low) else none
  | none => none

def argT (C : Strict.Cfg) (S : T) (x : Access) (i : Nat) (o : W) : Option Acc :=
  match C.g.args[i]? with
  | some a =>
    if o.toNat + x.size ≤ a.size ∧ 0 < x.size then
      if C.once = false then
        if (storesT C S x (if x.load then sames x.size else #[])).all (!·.isJunk) ∧ (x.store ≠ [] → a.out = true) then
          some (if x.load then sames x.size else #[], S.stk, S.marks, S.wrote, S.low)
        else none
      else if a.out then
        if x.store ≠ [] ∧ x.load = false ∧ (storesT C S x #[]).all (!·.isJunk) ∧ zeroT S.marks i o.toNat x.size then
          some (#[], S.stk, markT S.marks i o.toNat x.size 0, true, S.low)
        else none
      else if x.store = [] ∧ x.load = true ∧ S.wrote = false ∧ zeroT S.marks i o.toNat x.size then
        some (sames x.size, S.stk, markT S.marks i o.toNat x.size S.t, S.wrote, S.low)
      else none
    else none
  | none => none

def accessT (C : Strict.Cfg) (D : Trie (Trie W)) (S : T) (sp : Nat) (i : Instr) : Option Access → Option Acc
  | none => some (#[], S.stk, S.marks, S.wrote, S.low)
  | some x =>
    match evalT C S.pc S.regs #[] x.addr with
    | .p .stk o => stkT C S sp i x o
    | .p (.dat j) o => datT C D S x j o
    | .p (.arg i) o => argT C S x i o
    | _ => none

def setsT (C : Strict.Cfg) (i : Nat) (regs : Regs) (ld : Array V) : List (Loc × E) → Regs → Option Regs
  | [], out => some out
  | (l, e) :: r, out => if l < Loc.count then setsT C i regs ld r (out.set l (evalT C i regs ld e)) else none

def undefT : List Loc → Regs → Option Regs
  | [], out => some out
  | l :: r, out => if l < Loc.count then undefT r (out.set l .same) else none

def nextT (C : Strict.Cfg) (S : T) (ld : Array V) (i : Instr) : Next → Option (Option Nat × List Nat)
  | .fall => if i.mn = .s .call ∨ i.mn = .s .ret then none else some (some (S.pc + 1), S.calls)
  | .jump t =>
    match evalT C S.pc S.regs ld t with
    | .p (.code j) 0 =>
      if i.mn = .s .call then some (some j, (S.pc + 1) :: S.calls)
      else if i.mn = .s .ret then (if S.calls.head? = some j then some (some j, S.calls.tail) else none)
      else some (some j, S.calls)
    | .p .ret 0 => if i.mn = .s .ret ∧ S.calls = [] then some (none, []) else none
    | _ => none
  | .branch c t =>
    if i.mn = .s .call ∨ i.mn = .s .ret then none else
    match evalT C S.pc S.regs ld c with
    | .c v =>
      if v = 0 then some (some (S.pc + 1), S.calls) else
      match evalT C S.pc S.regs ld t with
      | .p (.code j) 0 => some (some j, S.calls)
      | _ => none
    | _ => none

abbrev OutT := Regs × Stack × List Mark × Bool × Nat × Option Nat × List Nat

def coreT (C : Strict.Cfg) (D : Trie (Trie W)) (S : T) (i : Instr) (μ : Micro) (sp : Nat) : Option OutT :=
  match accessT C D S sp i μ.acc with
  | none => none
  | some (ld, stk, marks, wrote, low) =>
    if (μ.leaks ++ μ.require).any (fun e => (evalT C S.pc S.regs ld e).isJunk) then none else
    match setsT C S.pc S.regs ld μ.sets S.regs, nextT C S ld i μ.next with
    | some regs1, some (pc, calls) => (undefT μ.undef regs1).map fun regs => (regs, stk, marks, wrote, low, pc, calls)
    | _, _ => none

def ofOut (S : T) (i : Instr) (μ : Micro) (r : OutT) : T :=
  { regs := r.1, stk := r.2.1, pc := r.2.2.2.2.2.1.getD 0, t := S.t + 1, marks := r.2.2.1, wrote := r.2.2.2.1
    calls := r.2.2.2.2.2.2, low := r.2.2.2.2.1
    wide := i.mn ≠ .v .vzeroupper ∧ i.mn ≠ .v .vzeroall ∧ (S.wide ∨ i.wide)
    flags := !i.zeroes ∧ (S.flags ∨ μ.flags), done := r.2.2.2.2.2.1.isNone }

def afterT (C : Strict.Cfg) (S : T) (i : Instr) (μ : Micro) (sp : Nat) (r : OutT) : Option T :=
  match (ofOut S i μ r).sp with
  | some sp' =>
    if r.2.2.2.2.2.1.isNone then (if sp' = C.g.stack + 8 then some (ofOut S i μ r) else none)
    else if sp' ≤ C.g.stack then some { ofOut S i μ r with stk := staleT r.2.1 (redLine sp) (max (redLine sp) (redLine sp')) }
    else none
  | none => none

def fenceT (isF : Bool) (μ : Micro) (st : Bool × Bool) : Option (Bool × Bool) :=
  let writes := μ.sets.any (·.1 == Loc.mxcsr) || μ.undef.contains Loc.mxcsr
  let depends := (μ.leaks ++ μ.require).any (E.mentions Loc.mxcsr)
  if isF then some (true, false)
  else if writes then (if st.2 || (depends && !st.1) then none else some (false, depends))
  else if depends then (if st.1 then some (true, true) else none)
  else some st

def rowT (isF : Bool) (i : Instr) (μ : Micro) : LoadRow :=
  ⟨isF, match μ.acc with | some x => if 0 < x.size then x.addr.gprs ++ (if i.mask != 0 then [24 + i.mask] else []) else [] | none => [],
    μ.sets.map fun e => if i.zeroIdiom then (e.1, false, []) else
      (e.1, μ.acc.any (·.load) && e.2.readsLoaded && (e.1 < 20 || (24 ≤ e.1 && e.1 < 32)), e.2.gprs), μ.undef⟩

def putAll (m : Nat) : List (Loc × Bool × List Loc) → Nat → Nat
  | [], a => a
  | e :: r, a => force (putBit a e.1 (e.2.1 || e.2.2.any m.testBit)) (putAll m r)

def dropAll : List Loc → Nat → Nat
  | [], a => a
  | l :: r, a => force (putBit a l false) (dropAll r)

def byRowT (m : Nat) (r : LoadRow) : Option Nat :=
  if r.fence then some 0 else if r.addr.any m.testBit then none else some (force (putAll m r.sets m) (dropAll r.undef))

/-- The state of the run, of the rule on MXCSR and of the rule on loaded words. -/
abbrev X := T × (Bool × Bool) × Nat

def stepX (code : Trie Instr) (ms : Trie (Mn × Micro)) (D : Trie (Trie W)) (C : Strict.Cfg) (isF : Instr → Bool) (loads : Bool) (x : X) : Option X :=
  match code.get x.1.pc, ms.get x.1.pc, x.1.sp with
  | some i, some (_, μ), some sp =>
    if x.1.done ∨ C.g.stack < sp ∨ x.1.low > sp + pageSize then none else
    match (coreT C D x.1 i μ sp).bind (afterT C x.1 i μ sp), fenceT (isF i) μ x.2.1,
        bif loads then byRowT x.2.2 (rowT (isF i) i μ) else some 0 with
    | some S, some f, some m => force S.pc fun pc => force S.t fun t => force S.low fun low => force m fun m => some ({ S with pc, t, low }, f, m)
    | _, _, _ => none
  | _, _, _ => none

/-! ## Steps from a table

An instruction that finds `same` or zero in the registers that it reads, and `same` on the stack, does what it did when it was evaluated once
on such values.  A row of the table holds what it did. -/

def srcMask : Src → Nat
  | .loc l => one l
  | _ => 0

def srcMasks : List Src → Nat
  | [] => 0
  | s :: r => Nat.lor (srcMask s) (srcMasks r)

/-- The registers that an expression reads. -/
def maskE : E → Nat
  | .src s => srcMask s
  | .op o a b c => if (andExtF o a b).isNone && (Sym.sameE a b && Sym.cancels o) then maskE c else Nat.lor (maskE a) (Nat.lor (maskE b) (maskE c))
  | .sel x alts => Nat.lor (maskE x) (srcMasks alts)
  | _ => 0

def masks : List E → Nat
  | [] => 0
  | e :: r => Nat.lor (maskE e) (masks r)

def maskOf : List Loc → Nat → Nat
  | [], k => k
  | l :: r, k => maskOf r (Nat.lor k (one l))

/-- An address: base, displacement, and an index with its scale. -/
abbrev Addr := Loc × W × Option (Loc × W)

def simple : E → Option Addr
  | .src (.loc b) => some (b, 0, none)
  | .op .add (.src (.loc b)) (.src (.c v)) _ => some (b, v, none)
  | .op .add (.src (.loc x)) (.op .add (.src (.loc b)) (.src (.c v)) _) _ => some (b, v, some (x, 1))
  | .op .add (.op .mul (.src (.loc x)) (.src (.c k)) (.src (.c _))) (.op .add (.src (.loc b)) (.src (.c v)) _) _ => some (b, v, some (x, k))
  | _ => none

structure Mem where
  addr : Addr
  size : Nat
  load : Bool
  store : Bool
  lowers : Bool

structure Line where
  reads : Nat
  zeros : Nat          -- those of them that hold zero
  writes : Nat
  zeroed : Nat         -- those of them that get zero
  others : List (Loc × V)      -- and those that get another constant or an address
  mem : Option Mem
  isF : Bool
  setsMx : Bool
  readsMx : Bool
  addr : Nat
  marks : List (Nat × Bool × Nat)
  undef : Nat
  keepsWide : Bool
  wide : Bool
  zeroes : Bool
  flags : Bool

def groups : List (Loc × Bool × List Loc) → List (Nat × Bool × Nat)
  | [] => []
  | e :: r =>
    match groups r with
    | (w, b, k) :: t => if b = e.2.1 ∧ k = maskOf e.2.2 0 then (Nat.lor (one e.1) w, b, k) :: t else (one e.1, e.2.1, maskOf e.2.2 0) :: (w, b, k) :: t
    | [] => [(one e.1, e.2.1, maskOf e.2.2 0)]

def loadedOf : Option Access → Array V
  | some x => if x.load then sames x.size else #[]
  | none => #[]

def readsOf (μ : Micro) : Nat := masks (μ.sets.map (·.2) ++ ((μ.leaks ++ μ.require) ++ (μ.acc.map (·.store)).getD []))

def memOf (C : Strict.Cfg) (D : Trie (Trie W)) (pc : Nat) (R : Regs) (i : Instr) : Option Access → Option (Option Mem × Array V)
  | none => some (none, #[])
  | some x =>
    match simple x.addr with
    | some a =>
      bif x.store.isEmpty || ((x.store.map (evalT C pc R (loadedOf (some x)))).all isSame && Nat.ble x.size (8 * x.store.length)) then
        some (some ⟨a, x.size, x.load, !x.store.isEmpty, decide (0 < x.size ∧ i.mask = 0)⟩, loadedOf (some x)) else none
    | none =>
      match Nat.beq (maskE x.addr) 0, evalT C pc R #[] x.addr with      -- data at a fixed place
      | true, .p (.dat j) o =>
        match C.data[j]? with
        | some d => if x.store = [] ∧ x.load = true ∧ o.toNat + x.size ≤ d.size then some (none, dataT ((D.get j).getD .nil) o.toNat x.size) else none
        | none => none
      | _, _ => none

def falls : Next → Bool
  | .fall => true
  | _ => false

def lineOf (C : Strict.Cfg) (D : Trie (Trie W)) (isF : Bool) (pc zeros : Nat) (i : Instr) (μ : Micro) : Option Line :=
  let R : Regs := ⟨zeros, zeros, .nil⟩
  let w := maskOf μ.undef (maskOf (μ.sets.map (·.1)) 0)
  match memOf C D pc R i μ.acc with
  | none => none
  | some (mem, ld) =>
  match (setsT C pc R ld μ.sets R).bind (undefT μ.undef) with
  | none => none
  | some R' =>
    bif falls μ.next && !decide (i.mn = .s .call ∨ i.mn = .s .ret) && !bit w Isa.rsp &&
        !(μ.leaks ++ μ.require).any (fun e => (evalT C pc R ld e).isJunk) then
      some ⟨readsOf μ, zeros, w, Nat.land (Nat.land R'.busy R'.zero) w,
        ((μ.sets.map (·.1)).filter fun l => bit w l && (bit R'.busy l && !bit R'.zero l)).map fun l => (l, R'.get l), mem, isF, μ.sets.any (·.1 == Loc.mxcsr) || μ.undef.contains Loc.mxcsr,
        (μ.leaks ++ μ.require).any (E.mentions Loc.mxcsr), maskOf (rowT isF i μ).addr 0, groups (rowT isF i μ).sets, maskOf μ.undef 0,
        decide (i.mn ≠ .v .vzeroupper ∧ i.mn ≠ .v .vzeroall), i.wide, i.zeroes, μ.flags⟩
    else none

def addLine (code : Trie Instr) (ms : Trie (Mn × Micro)) (D : Trie (Trie W)) (C : Strict.Cfg) (isF : Instr → Bool) (t : Trie (List Line)) (e : Nat × Nat) : Trie (List Line) :=
  match code.get e.1, ms.get e.1 with
  | some i, some (_, μ) =>
    match lineOf C D (isF i) e.1 e.2 i μ with
    | some r => t.set e.1 (r :: (t.get (e.1 + 1)).getD [])
    | none => t
  | _, _ => t

@[inline] def forceB {α : Type} (b : Bool) (k : Bool → α) : α :=
  Bool.casesOn (motive := fun _ => (Bool → α) → α) b (fun k => k false) (fun k => k true) k

def place (R : Regs) (a : Addr) : Option W :=
  match reg R a.1 with
  | .p .stk u => (match a.2.2 with
    | none => some (u + a.2.1)
    | some x => match reg R x.1 with | .c v => some (v * x.2 + (u + a.2.1)) | _ => none)
  | _ => none

def memL (stack : Nat) (S : T) (sp : Nat) : Option Mem → Option (Stack × Nat)
  | none => some (S.stk, S.low)
  | some a =>
    match place S.regs a.addr with
    | some w => force w.toNat fun o =>
      bif Nat.ble (o + a.size) (bif a.store then stack else stack + 8) && Nat.blt o (stack + 8) && Nat.ble (sp - 128) o &&
          Nat.ble S.low (4096 + o) && (!a.load || free S.stk.busy o a.size) then
        some (bif a.store then force (wipe S.stk.busy o a.size) fun b => { S.stk with busy := b } else S.stk,
          bif a.lowers && Nat.blt o stack then min S.low o else S.low)
      else none
    | none => none

def fenceL (r : Line) (st : Bool × Bool) : Option (Bool × Bool) :=
  if r.isF then some (true, false)
  else if r.setsMx then (if st.2 || (r.readsMx && !st.1) then none else some (false, r.readsMx))
  else if r.readsMx then (if st.1 then some (true, true) else none)
  else some st

def putGroups (m : Nat) : List (Nat × Bool × Nat) → Nat → Nat
  | [], a => a
  | (w, b, k) :: r, a => force (bif b || !Nat.beq (Nat.land m k) 0 then Nat.lor a w else clear a w) (putGroups m r)

def marksL (r : Line) (m : Nat) : Option Nat :=
  bif r.isF then some 0 else bif Nat.beq (Nat.land m r.addr) 0 then force (putGroups m r.marks m) fun a => some (clear a r.undef) else none

def setAll : List (Loc × V) → Regs → Regs
  | [], R => R
  | e :: r, R => setAll r (R.set e.1 e.2)

def stepL (stack : Nat) (loads : Bool) (sp : Nat) (r : Line) (x : X) : Option X :=
  bif Nat.beq (Nat.land x.1.regs.busy r.reads) r.zeros && Nat.beq (Nat.land x.1.regs.zero r.zeros) r.zeros then
    match memL stack x.1 sp r.mem, fenceL r x.2.1, bif loads then marksL r x.2.2 else some 0 with
    | some (stk, low), some f, some m =>
      force (Nat.lor (clear x.1.regs.busy r.writes) r.zeroed) fun busy => force (Nat.lor x.1.regs.zero r.zeroed) fun zero =>
      force (x.1.pc + 1) fun pc => force (x.1.t + 1) fun t => force low fun low => force m fun m =>
      forceB (r.keepsWide && (x.1.wide || r.wide)) fun wide => forceB (!r.zeroes && (x.1.flags || r.flags)) fun flags =>
      some (⟨setAll r.others ⟨busy, zero, x.1.regs.t⟩, stk, pc, t, x.1.marks, x.1.wrote, x.1.calls, low, wide, flags, false⟩, f, m)
    | _, _, _ => none
  else none

/-- With the stack pointer and the rows of the instructions that follow. -/
abbrev Y := X × Nat × List Line

def enter (lines : Trie (List Line)) (stack : Nat) (x : X) : Y :=
  match x.1.sp with
  | some sp => bif !x.1.done && Nat.ble sp stack && Nat.ble x.1.low (sp + 4096) then force sp fun sp => (x, sp, (lines.get x.1.pc).getD []) else (x, 0, [])
  | none => (x, 0, [])

def stepF (lines : Trie (List Line)) (code : Trie Instr) (ms : Trie (Mn × Micro)) (D : Trie (Trie W)) (C : Strict.Cfg) (isF : Instr → Bool) (loads : Bool)
    (z : Y) : Option Y :=
  match z.2.2 with
  | r :: rest =>
    match stepL C.g.stack loads z.2.1 r z.1 with
    | some y => some (y, z.2.1, rest)
    | none => (stepX code ms D C isF loads z.1).map (enter lines C.g.stack)
  | [] => (stepX code ms D C isF loads z.1).map (enter lines C.g.stack)

/-- Not trusted: the instructions of a run, that come more than once, each with the registers that hold zero where it reads nothing but these and `same`. -/
def visits (code : Trie Instr) (ms : Trie (Mn × Micro)) (D : Trie (Trie W)) (C : Strict.Cfg) (isF : Instr → Bool) (loads : Bool) :
    Nat → X → Trie Bool → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, _, l => l.mergeSort (·.1 ≥ ·.1)
  | n + 1, x, seen, l =>
    match stepX code ms D C isF loads x, ms.get x.1.pc with
    | some y, some (_, μ) =>
      if seen.get x.1.pc == some true then visits code ms D C isF loads n y seen l else
      if seen.get x.1.pc == none then visits code ms D C isF loads n y (seen.set x.1.pc false) l else
      let k := Nat.land x.1.regs.busy (readsOf μ)
      if clear k x.1.regs.zero = 0 then visits code ms D C isF loads n y (seen.set x.1.pc true) ((x.1.pc, k) :: l)
      else visits code ms D C isF loads n y seen l
    | _, _ => l

/-- `Cfg.of` without the arrays of instructions. -/
def light (data : List Data) (g : Sig) (m r : Nat) : Strict.Cfg :=
  { p := ⟨[], [], []⟩, g, code := #[], sems := #[], data := data.toArray, m, r, once := g.alias }

def startT (g : Sig) : T :=
  let regs := (⟨0, 0, .nil⟩ : Regs).set Isa.rsp (.p .stk (BitVec.ofNat 64 g.stack))
  let regs := (List.range g.args.length).foldl (fun a i => a.set (argReg i) (.p (.arg i) 0)) regs
  let regs := match g.mx with | some v => regs.set Loc.mxcsr (.c v) | none => regs
  { regs, pc := g.entry, t := 0, marks := g.args.map fun a => ⟨a.size, 0, []⟩
    stk := storeT (staleT ⟨0, 0, 0, .nil, 0, .nil⟩ 0 (g.stack - redZone)) g.stack 8 [.p .ret 0]
    wrote := !g.alias, calls := [], low := g.stack, wide := false, flags := false, done := false }

def finalT (g : Sig) (S : T) : Bool :=
  S.done && S.calls.isEmpty && (!g.clears || (!S.wide && !S.flags)) && (List.range Loc.count).all (fun l => !(S.regs.get l).isJunk) &&
    Nat.beq (Nat.land S.stk.busy S.stk.junk) 0

def stepsOf (p : Program) (g : Sig) (m r fuel : Nat) : Nat :=
  let C := Cfg.of p g m r
  ((run C fuel (C.start g.entry)).map (·.t)).getD 0

end NistP.Kernel.Flat
