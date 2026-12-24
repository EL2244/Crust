import NistP.Machine.Safe.Value
import Isa.Sym.Exec
/-!
# A checker for safety and termination of code whose control depends on data

A certificate is a list of nodes: an instruction, an abstract state, a number of steps, and successors.
From every state of a node the code runs to the exit or to a state of a successor, which comes later in
the list or belongs to the same loop with a smaller measure.
-/
namespace Isa.Safe
open Isa.Core X86 Sym

structure St where
  regs : Trie AV               -- absent: nothing is known
  cells : Trie (Trie AV)
  rip : AV
  N : Names
  deriving Inhabited

/-- A contract that is applied when its entry is reached; bounds on inputs and results. -/
structure Sum where
  c : Contract
  inB : List (Nat × Nat × Nat)
  nOut : Nat
  outB : List (Nat × Nat × Nat)
  deriving DecidableEq, Repr, Inhabited

structure Cfg where
  p : Program
  c : Contract
  nD : Nat
  code : Trie Instr
  sems : Trie (Thunk (Option Micro))     -- each meaning is computed once
  data : Trie (Nat × Trie W)
  rs : List Region
  al : Aligns
  sums : Trie (List Sum)
  deep : List (Nat × Nat)       -- instructions whose vector lanes are followed

/-- Code that also serves secrets keeps addresses and counts in vector registers; the moves that put them there, a step right after one, and tests are followed. -/
def wordMove (x : Instr) : Bool := !x.forPublic && (x.mn == .v .vmovq || x.mn == .v .vmovd && !(x.ops matches .mem _ :: _) || x.mn == .v .vpinsrq)

def Cfg.isDeep (g : Cfg) (i : Nat) : Bool :=
  (g.deep.any fun r => r.1 ≤ i && i < r.2) ||
    (g.code.get i).any fun x => wordMove x || (x.mn == .v .vpaddq || x.mn == .v .vpaddd) && (g.code.get (i - 1)).any wordMove ||
      !x.forPublic && (x.mn == .v .vptest || x.mn == .v .vpbroadcastb && (g.code.get (i + 1)).any (·.mn == .v .vptest))

def St.reg (S : St) (l : Loc) : AV := (S.regs.get l).getD .top

def St.cell (S : St) (b k : Nat) : Option AV := (S.cells.get b).bind (·.get k)

def setCell (m : Trie (Trie AV)) (b k : Nat) (v : AV) : Trie (Trie AV) := m.set b (((m.get b).getD .nil).set k v)

def eraseFrom (t : Trie AV) : Nat → Nat → Trie AV
  | 0, _ => t
  | n + 1, k => eraseFrom (if (t.get k).isSome then t.erase k else t) n (k + 1)

/-- Forget the cells that share a byte with `lo .. hi-1`. -/
def forget (m : Trie (Trie AV)) (b lo hi : Nat) : Trie (Trie AV) :=
  match m.get b with
  | some t => m.set b (eraseFrom t ((hi + 7) / 8 - lo / 8) (lo / 8))
  | none => m

def srcA (S : St) (ld : List AV) : Src → AV
  | .loc l => S.reg l
  | .m i => ld.getD i .top
  | .c v => .w (.k v)

def evalA (g : Cfg) (i : Nat) (S : St) (ld : List AV) : E → Names → AV × Names
  | .src s, N => (srcA S ld s, N)
  | .sym (.code j), N => (.code j, N)
  | .sym (.data j), N => (if j < g.nD then .p j (.k 0) else .top, N)
  | .next, N => (.code (i + 1), N)
  | .op o a b c, N =>
    if cancels o && sameE a b then
      let rc := evalA g i S ld c N
      mkA g.rs g.al rc.2 o (.w (.k 0)) (.w (.k 0)) rc.1
    else
      let ra := evalA g i S ld a N
      let rb := evalA g i S ld b ra.2
      let rc := evalA g i S ld c rb.2
      mkA g.rs g.al rc.2 o ra.1 rb.1 rc.1
  | .sel x alts, N =>
    let r := evalA g i S ld x N
    match norm r.2 r.1 with
    | .w (.k v) => (srcA S ld (alts.getD v.toNat (.c 0)), r.2)
    | _ => (.top, r.2)

def wordA (g : Cfg) (S : St) (b k : Nat) : Option AV :=
  match g.data.get b with
  | some (n, t) => if 8 * k + 8 ≤ n then some (.w (.k ((t.get k).getD 0))) else none
  | none => S.cell b k

/-- The first loaded word. -/
def loadA (g : Cfg) (S : St) (b : Nat) (f : Fact) (size : Nat) (N : Names) : AV × Names :=
  let unknown := if 8 < size then (.top, N) else N.range { hi := 2 ^ (8 * min size 8) - 1 }
  if f.lo = f.hi ∧ f.lo % 8 + size ≤ 8 then
    match wordA g S b (f.lo / 8) with
    | some v => if size = 8 then (v, N) else mkA g.rs g.al N (.ext (8 * (f.lo % 8)) (8 * size)) v (.w (.k 0)) (.w (.k 0))
    | none => unknown
  else unknown

/-- The loaded words that are known. -/
def moreWords (g : Cfg) (S : St) (b : Nat) (f : Fact) (size : Nat) : List AV :=
  if f.lo = f.hi ∧ f.lo % 8 = 0 then (List.range (size / 8)).map fun j => (wordA g S b (f.lo / 8 + j)).getD .top else []

def storeWords (g : Cfg) (i : Nat) (S : St) (ld : List AV) (b : Nat) :
    Nat → Nat → List E → Trie (Trie AV) → Names → Trie (Trie AV) × Names
  | n + 1, k, e :: r, m, N =>
    let v := evalA g i S ld e N
    storeWords g i S ld b n (k + 1) r (if v.1 = .top then m else setCell m b k v.1) v.2
  | _, _, _, m, N => (m, N)

/-- Every address `β b + x` with `x` described by `f` is a multiple of `n`. -/
def alignedA (al : Aligns) (b : Nat) (f : Fact) (n : Nat) : Bool :=
  if f.lo = f.hi then alignOk al b (BitVec.ofNat 64 f.lo) n
  else n == 1 || (2 ^ 64 % n == 0 && f.m % n == 0 && f.r < 2 ^ 64 && alignOk al b (BitVec.ofNat 64 f.r) n)

/-- Nothing is kept further than 128 bytes below the stack pointer. -/
def aboveRed (S : St) (N : Names) (b lo : Nat) : Bool :=
  match S.reg 4 with
  | .p b' o => b != b' || (N.fact o).hi ≤ lo + 128
  | _ => true

def normed (r : AV × Names) : AV × Names := (norm r.2 r.1, r.2)

/-- The cell after a store of four bytes into one of its halves. -/
def storeHalf (g : Cfg) (i : Nat) (S : St) (ld : List AV) (b o : Nat) (e : E) (m : Trie (Trie AV)) (N : Names) : Trie (Trie AV) × Names :=
  let v := evalA g i S ld e N
  let w := mkA g.rs g.al v.2 (.ext (8 * (4 - o % 8)) 32) ((S.cell b (o / 8)).getD .top) (.w (.k 0)) (.w (.k 0))
  match v.1, w.1 with
  | .w x, .w y => (setCell m b (o / 8) (if o % 8 = 0 then .pair x y else .pair y x), w.2)
  | _, _ => (m, w.2)

def accessA (g : Cfg) (i : Nat) (S : St) : Option Access → Option (List AV × Trie (Trie AV) × Names)
  | none => some ([], S.cells, S.N)
  | some x =>
    match normed (evalA g i S [] x.addr S.N) with
    | (.p b o, N) =>
      let f := N.fact o
      if (0 < x.size ∧ aboveRed S N b f.lo) ∧ accOk g.rs b f.lo (f.hi - f.lo + x.size) (!x.store.isEmpty) ∧ alignedA g.al b f x.align then
        let l : List AV × Names :=
          if x.load then
            if x.size ≤ 8 then ([(loadA g S b f x.size N).1], (loadA g S b f x.size N).2)
            else (if g.isDeep i then moreWords g S b f x.size else [], N)
          else ([], N)
        if x.store.isEmpty then some (l.1, S.cells, l.2) else
          let m := forget S.cells b f.lo (f.hi + x.size)
          if f.lo = f.hi ∧ f.lo % 8 = 0 ∧ (x.size = 8 ∨ g.isDeep i) then
            some (l.1, storeWords g i S l.1 b (x.size / 8) (f.lo / 8) x.store m l.2)
          else if f.lo = f.hi ∧ f.lo % 4 = 0 ∧ x.size = 4 ∧ accOk g.rs b (8 * (f.lo / 8)) 8 false then
            some (l.1, storeHalf g i S l.1 b f.lo (x.store.headD .next) m l.2)
          else some (l.1, m, l.2)
      else none
    | _ => none

/-- A value without a name gets one when it is put into a general register. -/
def named (l : Loc) : AV × Names → AV × Names
  | (.top, N) => if l < 16 then N.any else (.top, N)
  | r => r

def setsA (g : Cfg) (i : Nat) (S : St) (ld : List AV) : List (Loc × E) → Trie AV → Names → Option (Trie AV × Names)
  | [], out, N => some (out, N)
  | (l, e) :: r, out, N =>
    if l < 32 ∨ (g.isDeep i ∧ l < Loc.count) then
      let v := named l (evalA g i S ld e N)
      setsA g i S ld r (out.set l v.1) v.2
    else if l < Loc.count then setsA g i S ld r (if (out.get l).isSome then out.erase l else out) N else none

def undefA : List Loc → Trie AV → Option (Trie AV)
  | [], out => some out
  | l :: r, out => if l < Loc.count then undefA r (out.erase l) else none

def requireA (g : Cfg) (i : Nat) (S : St) (ld : List AV) : List E → Names → Option Names
  | [], N => some N
  | e :: r, N =>
    let v := evalA g i S ld e N
    match v.1.test with
    | some c => if (v.2.assume c.not).isNone then requireA g i S ld r v.2 else none
    | none => none

def nextA (g : Cfg) (i : Nat) (S : St) (ld : List AV) (regs : Trie AV) (m : Trie (Trie AV)) (N : Names) : Next → List St
  | .fall => [⟨regs, m, .code (i + 1), N⟩]
  | .jump t => let v := evalA g i S ld t N; [⟨regs, m, v.1, v.2⟩]
  | .branch c t =>
    let vt := evalA g i S ld t N
    let vc := evalA g i S ld c vt.2
    match vc.1.test with
    | some k =>
      ((vc.2.assume k).map fun N => (⟨regs, m, vt.1, N⟩ : St)).toList ++
      ((vc.2.assume k.not).map fun N => (⟨regs, m, .code (i + 1), N⟩ : St)).toList
    | none => [⟨regs, m, vt.1, vc.2⟩, ⟨regs, m, .code (i + 1), vc.2⟩]

def stepMicro (g : Cfg) (i : Nat) (μ : Micro) (S : St) : Option (List St) :=
  match accessA g i { S with N := { S.N with memo := [] } } μ.acc with
  | none => none
  | some (ld, m, N) =>
    match requireA g i S ld μ.require N with
    | none => none
    | some N =>
      match setsA g i S ld μ.sets S.regs N with
      | none => none
      | some (regs, N) =>
        match undefA μ.undef regs with
        | none => none
        | some regs => some (nextA g i S ld regs m N μ.next)

/-! ## Applying a contract -/

def peekA (S : St) (nD : Nat) (μ : BaseMap) : Place → AV
  | .reg l => S.reg l
  | .cell b k =>
    match μ.get nD b with
    | some (b', d) => if d % 8 = 0 then (S.cell b' (d / 8 + k)).getD .top else .top
    | none => .top

def guess (S : St) (nD : Nat) : List (Place × Val) → BaseMap → BaseMap
  | [], μ => μ
  | (pl, .ptr b off) :: r, μ =>
    match μ.get nD b, peekA S nD μ pl with
    | none, .p b' o =>
      match S.N.exact o with
      | some x => guess S nD r ((b, b', x - off.toNat) :: μ)
      | none => guess S nD r μ
    | _, _ => guess S nD r μ
  | _ :: r, μ => guess S nD r μ

def fixedOk (S : St) (nD : Nat) (μ : BaseMap) (e : Place × Val) : Bool :=
  match e.2, peekA S nD μ e.1 with
  | .c v, .w o => S.N.exact o == some v.toNat
  | .code j, .code j' => j == j'
  | .ptr b off, .p b' o =>
    match μ.get nD b with
    | some (b'', d) => b'' == b' && S.N.exact o == some (d + off.toNat)
    | none => false
  | .any, _ => true
  | _, _ => false

def boundOk (S : St) (ins : List AV) (e : Nat × Nat × Nat) : Bool :=
  match ins.getD e.1 .top with
  | .w o => e.2.1 ≤ (S.N.fact o).lo && (S.N.fact o).hi ≤ e.2.2 && e.1 < ins.length
  | _ => false

def valA (nD : Nat) (μ : BaseMap) (ins : List AV) : Val → AV
  | .c v => .w (.k v)
  | .code j => .code j
  | .ptr b off => match μ.get nD b with
    | some (b', d) => .p b' (.k (BitVec.ofNat 64 (d + off.toNat)))
    | none => .top
  | .inp i => ins.getD i .top
  | _ => .top

def putA (g : Cfg) (μ : BaseMap) (regs : Trie AV) (m : Trie (Trie AV)) (pl : Place) (v : AV) : Trie AV × Trie (Trie AV) :=
  match pl with
  | .reg l => (regs.set l v, m)
  | .cell b k =>
    match μ.get g.nD b with
    | some (b', d) => if d % 8 = 0 ∧ accOk g.rs b' (d + 8 * k) 8 false ∧ g.nD ≤ b' then (regs, setCell m b' (d / 8 + k) v) else (regs, m)
    | none => (regs, m)

def putKept (g : Cfg) (μ : BaseMap) (ins : List AV) : List (Place × Val) → Trie AV × Trie (Trie AV) → Trie AV × Trie (Trie AV)
  | [], s => s
  | e :: r, s => putKept g μ ins r (putA g μ s.1 s.2 e.1 (valA g.nD μ ins e.2))

def putOuts (g : Cfg) (μ : BaseMap) (pls : List Place) :
    List (Nat × Nat × Nat) → Trie AV × Trie (Trie AV) → Names → (Trie AV × Trie (Trie AV)) × Names
  | [], s, N => (s, N)
  | e :: r, s, N =>
    match pls[e.1]? with
    | some pl =>
      let v := N.range { lo := e.2.1, hi := e.2.2 }
      putOuts g μ pls r (putA g μ s.1 s.2 pl v.1) v.2
    | none => putOuts g μ pls r s N

def regionsAboveRed (g : Cfg) (S : St) (μ : BaseMap) (c : Contract) : Bool :=
  c.regions.all fun r => (match c.pre.lookup (.reg 4) with | some (.ptr b _) => b == r.base | _ => false) ||
    match BaseMap.get g.nD μ r.base with | some (b, d) => aboveRed S S.N b (d + r.lo) | none => true

def applySum (g : Cfg) (u : Sum) (S : St) : Option St :=
  let μ := guess S g.nD u.c.pre (guess S g.nD u.c.pre [])
  let ins := u.c.inPlaces.map (peekA S g.nD μ)
  if fits g.nD g.rs g.al u.c.regions u.c.aligns μ && u.c.fixed.all (fixedOk S g.nD μ) && u.inB.all (boundOk S ins) &&
      (u.c.clobbered.all (· < Loc.count) && regionsAboveRed g S μ u.c) then
    let regs := u.c.clobbered.foldl (·.erase ·) S.regs
    let m := (u.c.image g.nD μ).foldl (fun m r => forget m r.base r.lo r.hi) S.cells
    let s := putOuts g μ (u.c.outPlaces u.nOut) u.outB (putKept g μ ins u.c.kept (regs, m)) S.N
    some ⟨s.1.1, s.1.2, valA g.nD μ ins u.c.exit, s.2⟩
  else none

def stepA (g : Cfg) (S : St) : Option (List St) :=
  match S.rip with
  | .code i =>
    match ((g.sums.get i).getD []).findSome? fun u => if u.c.entry = i then applySum g u S else none with
    | some S' => some [S']
    | none =>
      match (g.sems.get i).bind (·.get) with
      | some μ => stepMicro g i μ S
      | none => none
  | _ => none

/-- Steps of which only the last may have two outcomes. -/
def runA (g : Cfg) : Nat → St → Option (List St)
  | 0, S => some [S]
  | n + 1, S =>
    match stepA g S with
    | some [S'] => runA g n S'
    | some l => if n = 0 ∨ l.isEmpty then some l else none
    | none => none

/-! ## Nodes -/

structure Node where
  pc : Nat
  regs : List (Loc × AV)
  cells : List (Nat × Nat × AV)
  facts : List (Nat × Fact)
  next : Nat
  group : Nat
  measure : Option Nat := none    -- the name of the word that bounds the loop
  steps : Nat
  split : Option Loc := none      -- distinguish the values of this register at the end
  succ : List Nat
  deriving Repr, Inhabited

def Off.lt (n : Nat) : Off → Bool
  | .k _ => true
  | .g i => i < n

def AV.offs : AV → List Off
  | .w o | .p _ o | .cond (.z o) | .cond (.nz o) => [o]
  | .cond (.lt a b) | .cond (.ge a b) | .pair a b | .q a _ _ b => [a, b]
  | _ => []

def Node.state (n : Node) : St :=
  let facts := n.facts.foldl (fun t e => t.set e.1 { e.2 with rel := 0, full := false, plus := none }) .nil
  let facts := match n.measure with
    | some t => facts.set t { (facts.get t).getD {} with rel := 1 }
    | none => facts
  { regs := n.regs.foldl (fun t e => t.set e.1 e.2) .nil,
    cells := n.cells.foldl (fun m e => setCell m e.1 e.2.1 e.2.2) .nil,
    rip := .code n.pc, N := { facts, next := n.next } }

def Node.wf (g : Cfg) (nIn : Nat) (n : Node) : Bool :=
  nIn ≤ n.next && 0 < n.steps && n.regs.all (·.2.offs.all (·.lt n.next)) &&
  n.cells.all (fun e => e.2.2.offs.all (·.lt n.next) && accOk g.rs e.1 (8 * e.2.1) 8 false && g.nD ≤ e.1) &&
  n.facts.all (fun e => e.1 < n.next && e.2.zeq.all fun z => z.1.lt n.next && z.2.lt n.next) &&
  n.measure.all (· < n.next)

/-- What a name of the node stands for in the state. -/
def image (nIn : Nat) (σ : Trie Off) : Off → Off
  | .k c => .k c
  | .g i => if i < nIn then .g i else (σ.get i).getD (.k 0)

def sameOff (N : Names) (a b : Off) : Bool := a == b || ((N.exact a).isSome && N.exact a == N.exact b)

def matchAV (rs : List Region) (nIn : Nat) (σ : Trie Off) (N : Names) : AV → AV → Bool
  | .top, _ => true
  | .p x a, .q n e y b => e < (N.fact n).lo && x == y && sameOff N (image nIn σ a) b
  | .w a, .w b => sameOff N (image nIn σ a) b
  | .p x a, .p y b => x == y && sameOff N (image nIn σ a) b
  | .code i, .code j => i == j
  | .pair a c, .pair b d => sameOff N (image nIn σ a) b && sameOff N (image nIn σ c) d
  | .q a e x c, .q b e' y d => e == e' && x == y && sameOff N (image nIn σ a) b && sameOff N (image nIn σ c) d
  | .q a e x c, .p y d => x == y && e < (N.fact (image nIn σ a)).lo && sameOff N (image nIn σ c) d &&
      0 < (N.fact d).lo && below rs y (N.fact d).hi
  | .q a e _ _, .w b => (N.exact (image nIn σ a) == some e && N.exact b == some 0) || (N.fact (image nIn σ a)).hi < e
  | .q a e _ _, _ => (N.fact (image nIn σ a)).hi < e
  | .cond (.z a), .cond (.z b) | .cond (.nz a), .cond (.nz b) => sameOff N (image nIn σ a) b
  | .cond (.lt a c), .cond (.lt b d) | .cond (.ge a c), .cond (.ge b d) =>
    sameOff N (image nIn σ a) b && sameOff N (image nIn σ c) d
  | _, _ => false

def bindOffs (σ : Trie Off) : List Off → List Off → Trie Off
  | .g i :: r, o :: s => bindOffs (if (σ.get i).isNone then σ.set i o else σ) r s
  | _ :: r, _ :: s => bindOffs σ r s
  | _, _ => σ

def zeqOffs (f : Fact) : List Off := match f.zeq with | some (a, b) => [a, b] | none => []

def bindAV (σ : Trie Off) : AV → AV → Trie Off
  | .q _ _ _ c, .p _ o => bindOffs σ [c] [o]
  | .q a e _ _, .w (.k 0) => bindOffs σ [a] [.k (BitVec.ofNat 64 e)]
  | .q .., .w _ => σ
  | t, v => bindOffs σ t.offs v.offs

/-- A guess at the meaning of the node's names; it is checked by `covers`. -/
def Node.bind (n : Node) (nIn : Nat) (S : St) : Trie Off :=
  let σ := n.regs.foldl (fun σ e => bindAV σ e.2 (norm S.N (S.reg e.1))) .nil
  let σ := n.cells.foldl (fun σ e => bindAV σ e.2.2 ((S.cell e.1 e.2.1).getD .top)) σ
  let σ := n.facts.foldl (fun σ e => bindOffs σ (zeqOffs e.2) (zeqOffs (S.N.fact (image nIn σ (.g e.1))))) σ
  n.facts.foldl (fun σ e => bindOffs σ [.g e.1] [.k (BitVec.ofNat 64 e.2.lo)]) σ

def factOk (nIn : Nat) (σ : Trie Off) (N : Names) (e : Nat × Fact) : Bool :=
  let f := N.fact (image nIn σ (.g e.1))
  (if f.lo = f.hi then f.lo else f.bits) ||| e.2.bits == e.2.bits && e.2.lo ≤ f.lo && f.hi ≤ e.2.hi &&
  (if f.lo = f.hi then f.lo % e.2.m == e.2.r % e.2.m else f.m % e.2.m == 0 && f.r % e.2.m == e.2.r % e.2.m) &&
  match e.2.zeq, f.zeq with
  | none, _ => true
  | some (a, b), some (x, y) => sameOff N (image nIn σ a) x && sameOff N (image nIn σ b) y
  | _, _ => false

/-- Entries of lists are compared as they are. -/
def soft (N : Names) : AV → AV
  | .q n e b o => .q n e b o
  | v => norm N v

def Node.covers (n : Node) (rs : List Region) (nIn : Nat) (σ : Trie Off) (S : St) : Bool :=
  S.rip == .code n.pc && n.regs.all (fun e => matchAV rs nIn σ S.N e.2 (norm S.N (S.reg e.1))) &&
  n.cells.all (fun e => matchAV rs nIn σ S.N e.2.2 (soft S.N ((S.cell e.1 e.2.1).getD .top))) &&
  n.facts.all (factOk nIn σ S.N)

/-- The state leads from node number `i` to node number `j`. -/
def edgeOk (rs : List Region) (nodes : Trie Node) (nIn i : Nat) (n : Node) (S : St) (j : Nat) : Bool :=
  match nodes.get j with
  | none => false
  | some t =>
    let σ := t.bind nIn S
    t.covers rs nIn σ S &&
    (n.group < t.group || (n.group == t.group &&
      match n.measure, t.measure with
      | none, none => i < j
      | some _, some x =>
        let rel := (S.N.fact (image nIn σ (.g x))).rel
        rel == 2 || (rel == 1 && i < j)
      | _, _ => false))

def splitFrom (S : St) (o : Off) : Nat → Nat → List St
  | 0, _ => []
  | n + 1, v => ((S.N.narrow o v v).map fun N => { S with N }).toList ++ splitFrom S o n (v + 1)

def splitA (l : Option Loc) (S : St) : List St :=
  match l.map S.reg with
  | some (.w o) => splitFrom S o ((S.N.fact o).hi + 1 - (S.N.fact o).lo) (S.N.fact o).lo
  | some (.cond c) => ((S.N.assume c).map fun N => { S with N }).toList ++ ((S.N.assume c.not).map fun N => { S with N }).toList
  | _ => [S]

/-! ## Start and end -/

structure Job where
  u : Sum                 -- what is to be shown
  sums : List Sum
  nodes : List Node
  deep : List (Nat × Nat) := []
  finer : Nat := 0                -- if not 0: by cases on the first aligned base modulo this number
  cases : List (List Node) := []
  deriving Repr, Inhabited

def ownVal : Val → AV
  | .c v => .w (.k v)
  | .ptr b off => .p b (.k off)
  | .code j => .code j
  | .inp i => .w (.g i)
  | _ => .top

def Job.nIn (j : Job) : Nat := j.u.c.inPlaces.length

def Job.start (j : Job) : St :=
  { regs := j.u.c.pre.foldl (fun t e => match e.1 with | .reg l => t.set l (ownVal e.2) | _ => t) .nil,
    cells := j.u.c.pre.foldl (fun m e => match e.1 with | .cell b k => setCell m b k (ownVal e.2) | _ => m) .nil,
    rip := .code j.u.c.entry,
    N := { facts := j.u.inB.foldl (fun t e => t.set e.1 { lo := e.2.1, hi := e.2.2 }) .nil, next := j.nIn } }

def St.at (S : St) : Place → AV
  | .reg l => S.reg l
  | .cell b k => (S.cell b k).getD .top

def exitOk (j : Job) (S : St) : Bool :=
  matchAV [] j.nIn .nil S.N (ownVal j.u.c.exit) S.rip && ownVal j.u.c.exit != .top &&
  j.u.c.kept.all (fun e => ownVal e.2 != .top && matchAV [] j.nIn .nil S.N (ownVal e.2) (S.at e.1)) &&
  j.u.outB.all fun e => match ((j.u.c.outPlaces j.u.nOut)[e.1]?).map S.at with
    | some (.w o) => e.2.1 ≤ (S.N.fact o).lo && (S.N.fact o).hi ≤ e.2.2
    | _ => false

def sumsTrie : List Sum → Trie (List Sum)
  | [] => .nil
  | u :: r => let t := sumsTrie r; t.set u.c.entry (u :: (t.get u.c.entry).getD [])

/-- The part that depends on the program only. -/
def tables (p : Program) : Cfg :=
  { p, c := default, nD := p.data.length, code := Trie.ofList p.code,
    sems := Trie.ofList (p.code.map fun i => Thunk.mk fun _ => sem i),
    data := Trie.ofList (p.data.map fun d => (d.size, Trie.ofList d.words)),
    rs := [], al := [], sums := .nil, deep := [] }

def Job.cfg (j : Job) (t : Cfg) : Cfg :=
  let p := t.p
  { t with
    c := j.u.c
    rs := j.u.c.all p, al := j.u.c.aligns ++ dataAligns 0 p.data, sums := sumsTrie j.sums, deep := j.deep }

def nodeOk (j : Job) (g : Cfg) (nodes : Trie Node) (i : Nat) (n : Node) : Bool :=
  n.wf g j.nIn &&
  match runA g n.steps n.state with
  | none => false
  | some l => (l.flatMap (splitA n.split)).all fun S => exitOk j S || n.succ.any (edgeOk g.rs nodes j.nIn i n S)

def allFrom {α : Type} (f : Nat → α → Bool) : Nat → List α → Bool
  | _, [] => true
  | i, a :: r => f i a && allFrom f (i + 1) r

def pkey : Place → Nat
  | .reg l => 2 * l
  | .cell b k => 2 * (b + 2 ^ 32 * k) + 1

/-- The postcondition names every register, every cell of a writable region, and each result once. -/
def postOk (u : Sum) (nD : Nat) : Bool :=
  let keys : Trie Unit := u.c.post.foldl (fun t e => t.set (pkey e.1) ()) .nil
  (match u.c.exit with | .inp i => i < u.c.inPlaces.length | _ => true) &&
  (List.range Loc.count).all (fun l => (keys.get (pkey (.reg l))).isSome) &&
  u.c.writable.all (fun r => r.base < 2 ^ 32 &&
    (List.range ((r.hi + 7) / 8 - r.lo / 8)).all fun k => (keys.get (pkey (.cell r.base (r.lo / 8 + k)))).isSome) &&
  u.c.post.all (fun e => (match e.1 with | .cell b _ => b < 2 ^ 32 && nD ≤ b | _ => true) &&
    match e.2 with
    | .out k => (u.c.outPlaces u.nOut)[k]? == some e.1
    | .inp i => i < u.c.inPlaces.length
    | _ => true)

/-- Inputs are numbered by their places; regions are not data. -/
def ownOk (c : Contract) (nD : Nat) : Bool :=
  c.pre.all (fun e => match e.2 with
    | .inp i => c.inPlaces[i]? == some e.1
    | _ => true) && c.regions.all (nD ≤ ·.base)

def check1 (t : Cfg) (j : Job) : Bool :=
  let g := j.cfg t
  let nodes := Trie.ofList j.nodes
  ownOk j.u.c g.nD && postOk j.u g.nD && j.sums.all (fun u => u.c.tidy g.nD u.nOut) &&
  j.u.c.pre.all (fun e => match e.1 with
    | .cell b k => accOk j.u.c.regions b (8 * k) 8 false
    | _ => true) &&
  j.u.inB.all (·.1 < j.nIn) &&
  (match j.nodes with
    | n :: _ => n.covers g.rs j.nIn (n.bind j.nIn j.start) j.start
    | [] => false) &&
  allFrom (nodeOk j g nodes) 0 j.nodes

def Job.case (j : Job) (a : Nat × Nat × Nat) (nodes : List Node) : Job :=
  { j with u := { j.u with c := { j.u.c with aligns := a :: j.u.c.aligns } }, nodes }

def checkWith (t : Cfg) (j : Job) : Bool :=
  if j.finer = 0 then check1 t j else
  match j.u.c.aligns with
  | (b, m, r) :: _ =>
    0 < m && j.finer % m == 0 && j.cases.length == j.finer / m &&
      allFrom (fun i nodes => check1 t (j.case (b, j.finer, m * i + r) nodes)) 0 j.cases
  | [] => false

def check (p : Program) (j : Job) : Bool := checkWith (tables p) j

def InBounds (b : List (Nat × Nat × Nat)) (x : List W) : Prop :=
  ∀ e ∈ b, e.2.1 ≤ (x.getD e.1 0).toNat ∧ (x.getD e.1 0).toNat ≤ e.2.2

/-- For inputs within bounds the code ends without fault, meets the contract, and its results are within bounds. -/
def Sum.Holds (env : Env) (p : Program) (u : Sum) : Prop :=
  ValidR env p u.c (InBounds u.inB) fun _ y => y.length = u.nOut ∧ InBounds u.outB y

/-- What is asked of a contract that is applied. -/
def Sum.Usable (env : Env) (p : Program) (u : Sum) : Prop :=
  ValidR env p u.c (InBounds u.inB) fun _ y => InBounds u.outB y

end Isa.Safe
