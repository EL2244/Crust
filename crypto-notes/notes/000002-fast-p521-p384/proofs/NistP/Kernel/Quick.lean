import NistP.Kernel.Flat
import Std.Data.HashMap
/-! # The steps of the checker of `Strict` that forgets constants (proofs in `Blind`), and whole blocks of them (proofs in `Blocks`) -/
namespace NistP.Kernel.Flat
open Isa Isa.Core Isa.X86 Isa.Sym Isa.Strict

/-- Forgets what the row reads in registers and on the stack. -/
def forget (r : Line) (S : T) : T :=
  force (clear S.regs.busy r.reads) fun b =>
  let S := { S with regs := { S.regs with busy := b } }
  match r.mem with
  | none => S
  | some a => match place S.regs a.addr with
    | none => S
    | some w => force w.toNat fun o => bif !a.load || free S.stk.busy o a.size then S else force (Nat.land S.stk.busy (span o a.size)) fun k =>
      bif Nat.beq (Nat.land k (Nat.lor S.stk.junk S.stk.stale)) 0 then force (Nat.xor S.stk.busy k) fun c => { S with stk := { S.stk with busy := c } } else S

/-- `memL` after `forget`: the bytes that are not `same`, and the lowest byte. -/
def memQ (stack sp : Nat) (R : Regs) (busy bad low : Nat) : Option Mem → Option (Nat × Nat)
  | none => some (busy, low)
  | some ⟨addr, size, load, store, lowers⟩ =>
    match place R addr with
    | some w => force w.toNat fun o =>
      bif Nat.ble (o + size) (bif store then stack else stack + 8) && Nat.blt o (stack + 8) && Nat.ble (sp - 128) o && Nat.ble low (4096 + o) then
        force (bif lowers && Nat.blt o stack then min low o else low) fun low =>
        bif !load || free busy o size then force (bif store then wipe busy o size else busy) fun b => some (b, low) else
        force (Nat.land busy (span o size)) fun k => bif Nat.beq (Nat.land k bad) 0 then force (Nat.xor busy k) fun b => some (b, low) else none
      else none
    | none => none

/-- `stepL` after `forget`; the results are forgotten too. -/
def stepQ (stack sp : Nat) (r : Line) : X → Option X
  | (⟨⟨b, z, t⟩, ⟨busy, junk, stale, u, whole, v⟩, pc, n, marks, wrote, calls, low, wide, flags, _⟩, f, m) =>
    force (clear b r.reads) fun b =>
    match memQ stack sp ⟨b, z, t⟩ busy (Nat.lor junk stale) low r.mem, fenceL r f, marksL r m with
    | some (busy, low), some (f1, f2), some m =>
      force (clear b r.writes) fun b => force (pc + 1) fun pc => force (n + 1) fun n => force m fun m =>
      forceB (r.keepsWide && (wide || r.wide)) fun wide => forceB (!r.zeroes && (flags || r.flags)) fun flags =>
      some (⟨⟨b, z, t⟩, ⟨busy, junk, stale, u, whole, v⟩, pc, n, marks, wrote, calls, low, wide, flags, false⟩, (f1, f2), m)
    | _, _, _ => none

abbrev Z := X × Nat × List (Bool × Line)

def enterB (lines : Trie (List (Bool × Line))) (stack : Nat) (x : X) : Z :=
  match x.1.sp with
  | some sp => bif !x.1.done && Nat.ble sp stack && Nat.ble x.1.low (sp + 4096) then force sp fun sp => (x, sp, (lines.get x.1.pc).getD []) else (x, 0, [])
  | none => (x, 0, [])

/-- The return address is forgotten at the start.  Before a step it is called to mind (0), or registers are forgotten. -/
def startB (g : Sig) : T := { startT g with stk := { (startT g).stk with busy := clear (startT g).stk.busy (span g.stack 8) } }
def before (stack : Nat) (S : T) : Option Nat → T
  | none => S
  | some 0 => { S with stk := storeT S.stk stack 8 [.p .ret 0] }
  | some k => force (clear S.regs.busy k) fun b => force (Nat.land S.stk.stale S.stk.busy) fun s => force (Nat.land S.stk.whole S.stk.busy) fun h =>
    { S with regs := { S.regs with busy := b }, stk := { S.stk with stale := s, whole := h } }

/-- No register gets junk. -/
def slowB (H : Trie Nat) (lines : Trie (List (Bool × Line))) (code : Trie Instr) (ms : Trie (Mn × Micro)) (D : Trie (Trie W)) (C : Strict.Cfg) (isF : Instr → Bool) (x : X) : Option Z :=
  match stepX code ms D C isF true (before C.g.stack x.1 (H.get x.1.pc), x.2), ms.get x.1.pc with
  | some y, some (_, μ) => bif μ.sets.all (fun e => !(y.1.regs.get e.1).isJunk) then some (enterB lines C.g.stack y) else none
  | _, _ => none

def stepB (H : Trie Nat) (lines : Trie (List (Bool × Line))) (code : Trie Instr) (ms : Trie (Mn × Micro)) (D : Trie (Trie W)) (C : Strict.Cfg) (isF : Instr → Bool) (z : Z) : Option Z :=
  match z.2.2 with
  | r :: rest =>
    match bif r.1 then stepQ C.g.stack z.2.1 r.2 z.1 else stepL C.g.stack true z.2.1 r.2 z.1 with
    | some y => some (y, z.2.1, rest)
    | none => slowB H lines code ms D C isF z.1
  | [] => slowB H lines code ms D C isF z.1

def addB (code : Trie Instr) (ms : Trie (Mn × Micro)) (D : Trie (Trie W)) (C : Strict.Cfg) (isF : Instr → Bool) (t : Trie (List (Bool × Line))) (e : Nat × Nat × Bool) :
    Trie (List (Bool × Line)) :=
  match code.get e.1, ms.get e.1 with
  | some i, some (_, μ) =>
    match lineOf C D (isF i) e.1 e.2.1 i μ with
    | some r => bif r.others.all (!·.2.isJunk) && !bit r.reads Isa.rsp && (!e.2.2 || Nat.beq r.zeros 0 && !bit r.writes Isa.rsp && Nat.beq (clear r.zeroed r.writes) 0 && r.others.all (bit r.writes ·.1)) then t.set e.1 ((e.2.2, r) :: (t.get (e.1 + 1)).getD []) else t
    | none => t
  | _, _ => t

/-- Not trusted: arithmetic, whose results lead to no address and no branch. -/
def blind (i : Instr) : Bool :=
  match i.mn with
  | .s m => [.mulx, .adcx, .adox, .adc, .sbb].contains m
  | .v m => ![.vmovq, .vmovd, .vpinsrq, .vpextrq, .kmovw, .kmovq, .kshiftlw, .kshiftrw, .kortestw].contains m
  | _ => false

/-- Not trusted: the instructions that come more than once in the run that forgets, each with the registers that hold zero where it reads nothing but these and `same`. -/
def visitsB (H : Trie Nat) (code : Trie Instr) (ms : Trie (Mn × Micro)) (D : Trie (Trie W)) (C : Strict.Cfg) (isF : Instr → Bool) (n : Nat) (x : X) : List (Nat × Nat × Bool) := Id.run do
  let mut (y, count) : X × Std.HashMap Nat Nat := (x, {})
  for _ in [0:n] do
    count := count.insert y.1.pc (count.getD y.1.pc 0 + 1)
    let some z := slowB H .nil code ms D C isF y | break
    y := z.1
  let b := (count.toList.filter fun e => 1 < e.2 && (code.get e.1).any blind).map fun e => (e.1, 0, true)
  let L := (b.mergeSort (·.1 ≥ ·.1)).foldl (addB code ms D C isF) .nil
  let mut (z, more) : Z × Std.HashMap Nat Nat := ((x, 0, []), {})
  for _ in [0:n] do
    let S := z.1.1
    if let (some (_, μ), none, true) := (ms.get S.pc, L.get S.pc, decide (1 < count.getD S.pc 0)) then
      let k := Nat.land S.regs.busy (readsOf μ)
      if clear k S.regs.zero = 0 then more := more.insert S.pc k
    let some w := stepB H L code ms D C isF z | return []
    z := w
  return (b ++ more.toList.map fun e => (e.1, e.2, false)).mergeSort (·.1 ≥ ·.1)
/-! ## Blocks -/

/-- The accesses of a block through one form of address, counted from `addr` on. -/
structure Group where
  addr : Addr
  top : Nat          -- all lie below
  need : Nat         -- bytes that are read before the group has touched them
  touch : Nat
  lower : Nat

/-- What k quick rows do together. -/
structure Block where
  k : Nat
  regs : Nat
  fixed : Nat        -- the registers of the addresses
  groups : List Group
  readsMx : Bool
  tests : Nat
  sets : Nat
  marks : Nat        -- from no marks
  wide : Bool × Bool
  flags : Bool × Bool

def addrRegs (a : Addr) : Nat := match a.2.2 with | none => one a.1 | some x => Nat.lor (one a.1) (one x.1)

def Group.add (G : Group) (a : Mem) (d : Nat) : Group :=
  let s := span d a.size
  ⟨G.addr, max G.top (d + a.size + 1), bif a.load then Nat.lor G.need (clear s G.touch) else G.need,
    bif a.load || a.store then Nat.lor G.touch s else G.touch, bif a.lowers then min G.lower d else G.lower⟩

def putMem (a : Mem) : List Group → Option (List Group)
  | [] => none
  | G :: r =>
    if G.addr.1 = a.addr.1 ∧ G.addr.2.2 = a.addr.2.2 ∧ (a.addr.2.1 - G.addr.2.1).toNat < 65536 then some (G.add a (a.addr.2.1 - G.addr.2.1).toNat :: r)
    else (putMem a r).map (G :: ·)

def unions : List (Nat × Bool × Nat) → Nat × Nat
  | [] => (0, 0)
  | (w, _, k) :: r => match unions r with | (a, b) => (Nat.lor w a, Nat.lor k b)

def Block.add (B : Block) (r : Line) : Option Block :=
  bif !r.isF && !r.setsMx && Nat.beq (Nat.land (Nat.lor r.reads r.writes) B.fixed) 0 then
    match (match r.mem with | none => some B.groups | some a => putMem a B.groups), marksL r B.marks with
    | some gs, some m =>
      force (B.k + 1) fun k => force (Nat.lor B.regs (Nat.lor r.reads r.writes)) fun regs => force (Nat.lor B.tests (Nat.lor r.addr (unions r.marks).2)) fun tests =>
      force (Nat.lor B.sets (Nat.lor (unions r.marks).1 r.undef)) fun sets => force m fun m => forceB (B.readsMx || r.readsMx) fun mx =>
      forceB (r.keepsWide && (B.wide.1 || r.wide)) fun w0 => forceB (r.keepsWide && (B.wide.2 || r.wide)) fun w1 =>
      forceB (!r.zeroes && (B.flags.1 || r.flags)) fun f0 => forceB (!r.zeroes && (B.flags.2 || r.flags)) fun f1 =>
      some ⟨k, regs, B.fixed, gs, mx, tests, sets, m, (w0, w1), (f0, f1)⟩
    | _, _ => none
  else none

def Block.start (anchors : List Addr) : Block :=
  ⟨0, 0, anchors.foldr (fun a m => Nat.lor (addrRegs a) m) 0, anchors.map fun a => ⟨a, 0, 0, 0, 4096⟩, false, 0, 0, 0, (false, true), (false, true)⟩

/-- The first k rows, all of them quick, and those that follow. -/
def Block.take : Nat → Block → List (Bool × Line) → Option (Block × List (Bool × Line))
  | 0, B, l => some (B, l)
  | k + 1, B, (true, r) :: l => match B.add r with | some B => take k B l | none => none
  | _, _, _ => none

/-- The bytes that are needed and touched, and the lowest byte. -/
def gather (stack sp : Nat) (R : Regs) (low : Nat) : List Group → Option (Nat × Nat × Nat)
  | [] => some (0, 0, low)
  | G :: r =>
    match place R G.addr, gather stack sp R low r with
    | some w, some (n, t, l) => force w.toNat fun o =>
      bif Nat.ble (o + G.top) stack && Nat.ble (sp - 128) o && Nat.ble low (4096 + o) then
        force (Nat.lor n (Nat.shiftLeft G.need o)) fun n => force (Nat.lor t (Nat.shiftLeft G.touch o)) fun t => force (min l (o + G.lower)) fun l => some (n, t, l)
      else none
    | _, _ => none

def Block.run (stack sp : Nat) (B : Block) : X → Option X
  | (⟨⟨b, z, t⟩, ⟨busy, junk, stale, u, whole, v⟩, pc, n, marks, wrote, calls, low, wide, flags, _⟩, (f1, f2), m) =>
    match gather stack sp ⟨b, z, t⟩ low B.groups with
    | some (need, touch, low) =>
      bif Nat.beq (Nat.land (Nat.land busy (Nat.lor junk stale)) need) 0 && (!B.readsMx || f1) && Nat.beq (Nat.land m B.tests) 0 && Nat.blt stack 4294967296 then
        force (clear b B.regs) fun b => force (clear busy touch) fun busy => force (pc + B.k) fun pc => force (n + B.k) fun n => force (Nat.lor (clear m B.sets) B.marks) fun m =>
        forceB (bif wide then B.wide.2 else B.wide.1) fun wide => forceB (bif flags then B.flags.2 else B.flags.1) fun flags => forceB (B.readsMx || f2) fun f2 =>
        some (⟨⟨b, z, t⟩, ⟨busy, junk, stale, u, whole, v⟩, pc, n, marks, wrote, calls, low, wide, flags, false⟩, (f1, f2), m)
      else none
    | none => none

abbrev Blocks := Trie (Block × List (Bool × Line))

def addBlock (L : Trie (List (Bool × Line))) (t : Blocks) (e : Nat × Nat × List Addr) : Blocks :=
  match Block.take (e.2.1 + 1) (.start e.2.2) ((L.get e.1).getD []) with
  | some x => t.set e.1 x
  | none => t

/-- The state has the number of single steps so far.  Where rows are at hand they are those of the table. -/
def stepC (K : Blocks) (H : Trie Nat) (L : Trie (List (Bool × Line))) (code : Trie Instr) (ms : Trie (Mn × Micro)) (D : Trie (Trie W)) (C : Strict.Cfg) (isF : Instr → Bool) (x : Z × Nat) : Option (Z × Nat) :=
  let single (_ : Unit) : Option (Z × Nat) := match stepB H L code ms D C isF x.1 with | some z => force (x.2 + 1) fun n => some (z, n) | none => none
  match x.1.2.2 with
  | (true, _) :: _ =>
    match K.get x.1.1.1.pc with
    | some (B, rest) => (match B.run C.g.stack x.1.2.1 x.1.1 with | some y => force (x.2 + B.k) fun n => some ((y, x.1.2.1, rest), n) | none => single ())
    | none => single ()
  | _ => single ()

/-- Not trusted: the longest block of the rows, at most `most`, and its anchors. -/
def longest (most : Nat) (l : List (Bool × Line)) : Nat × List Addr := Id.run do
  let l := ((l.take most).takeWhile fun r => r.1 && !r.2.isF && !r.2.setsMx).map (·.2)
  let anchors (l : List Line) : List Addr := l.foldl (init := []) fun as r => match r.mem with
    | none => as
    | some a => if as.any fun b => b.1 = a.addr.1 ∧ b.2.2 = a.addr.2.2 then as.map fun b => if b.1 = a.addr.1 ∧ b.2.2 = a.addr.2.2 ∧ a.addr.2.1.toInt < b.2.1.toInt then a.addr else b else a.addr :: as
  let mut (k, fixed, regs) := (0, 0, 0)
  for r in l do
    let f := Nat.lor fixed ((r.mem.map (addrRegs ·.addr)).getD 0)
    let g := Nat.lor regs (Nat.lor r.reads r.writes)
    if Nat.land f g != 0 then break
    (k, fixed, regs) := (k + 1, f, g)
  let as := anchors (l.take k)
  let mut (B, n) := (Block.start as, 0)
  for r in l.take k do
    let some B' := B.add r | break
    (B, n) := (B', n + 1)
  return (n, anchors (l.take n))

/-- Not trusted: blocks where the run meets quick rows, shortened until they pass; and the number of steps with them. -/
def findBlocks (H : Trie Nat) (L : Trie (List (Bool × Line))) (code : Trie Instr) (ms : Trie (Mn × Micro)) (D : Trie (Trie W)) (C : Strict.Cfg) (isF : Instr → Bool) (n : Nat) (x : X) :
    List (Nat × Nat × List Addr) × Nat := Id.run do
  let mut found : Std.HashMap Nat (Nat × List Addr) := {}
  for _ in [0:20] do
    let mut K : Blocks := found.fold (fun t pc e => if e.1 < 2 then t else addBlock L t (pc, e.1 - 1, e.2)) .nil
    let mut (z, steps, changed) : (Z × Nat) × Nat × Bool := (((x, 0, []), 0), 0, false)
    while z.2 < n do
      let pc := z.1.1.1.pc
      if let (true, _) :: _ := z.1.2.2 then
        let old := found.get? pc
        let mut e := match old with | some e => e | none => longest 2000 z.1.2.2
        let fine := (K.get pc).any fun B => (B.1.run C.g.stack z.1.2.1 z.1.1).isSome
        while 2 ≤ e.1 && !fine && !((Block.take e.1 (.start e.2) z.1.2.2).any fun B => (B.1.run C.g.stack z.1.2.1 z.1.1).isSome) do
          e := longest (e.1 / 2) z.1.2.2
        if old.map (·.1) != some e.1 then
          found := found.insert pc e; changed := changed || old.isSome
          if 2 ≤ e.1 then K := addBlock L K (pc, e.1 - 1, e.2)
      let some w := stepC K H L code ms D C isF z | return ([], 0)
      (z, steps) := (w, steps + 1)
    if !changed then return ((found.toList.filter (2 ≤ ·.2.1)).map fun e => (e.1, e.2.1 - 1, e.2.2), steps)
  return ([], 0)

end NistP.Kernel.Flat
