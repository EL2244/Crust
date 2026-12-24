import Std.Data.HashMap
import Ifma
import Isa.Run
import NistP.GoSmall.Asm.NeonCode
import NistP.GoSmall.Check.VectorPlanes
import NistP.GoSmall.Check.VectorPairs
import NistP.GoSmall.Check.VectorTrios
/-! The programs of the theorems (ifma, avx2, neon), or lines of text, against the bytes of a linked program on this processor (hw.c). -/
open Isa Isa.Core Isa.X86 Std
open NistP.GoSmall.Trace (planes pairs trios384 trios521)

@[extern "hw_get"] opaque get (b : @& ByteArray) (i : USize) : UInt64
@[extern "hw_set"] opaque set (b : ByteArray) (i : USize) (v : UInt64) : ByteArray
@[extern "hw_diff"] opaque diff (a b : @& ByteArray) (w n : USize) : Array Nat
@[extern "hw_start"] opaque hwStart (argv : @& Array String) : IO ByteArray
@[extern "hw_map"] opaque hwMap (a n : UInt64) : IO Unit
@[extern "hw_read"] opaque hwRead (a n : UInt64) (shared : Bool) : IO ByteArray
@[extern "hw_write"] opaque hwWrite (a : UInt64) (b : @& ByteArray) : IO Unit
@[extern "hw_gen"] opaque hwGen (seed t : UInt64) (fp : Bool) (consts : @& ByteArray) (a n : UInt64) : IO ByteArray
@[extern "hw_rnd"] opaque rnd : IO UInt64
@[extern "hw_step"] opaque hwStep (pre : @& ByteArray) (pc n : UInt64) (df : Bool) : IO ByteArray
@[extern "hw_next"] opaque hwNext (n : UInt64) : IO ByteArray
@[extern "hw_run"] opaque hwRun : IO ByteArray
@[extern "hw_masks"] opaque hwMasks (fp sr : UInt64) : IO Unit
@[extern "hw_until"] opaque hwUntil (at' : @& ByteArray) : IO ByteArray

def g (b : ByteArray) (i : Nat) : UInt64 := get b i.toUSize
def w (b : ByteArray) (i : Nat) : W := (get b i.toUSize).toBitVec
def u64 (x : W) : UInt64 := UInt64.ofBitVec x
def hex (x : UInt64) : String := String.ofList (Nat.toDigits 16 x.toNat)
def unhex (s : String) : UInt64 := s.foldl (fun a c => a * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87).toUInt64) 0
def words (l : List UInt64) : ByteArray := (l.zipIdx.foldl (fun b (v, i) => set b i.toUSize v) (ByteArray.mk (.replicate (8 * l.length) 0)))
def below (n : Nat) : IO Nat := do return (← rnd).toNat % n

structure Item where
  addr : UInt64
  next : UInt64
  steps : Nat
  μ : Option Micro
  text : String
  form : String
  line : Nat
  deriving Inhabited

structure Ctx where
  a64 : Bool
  items : Array Item
  at' : HashMap UInt64 Nat
  sym : Sym → W
  parse : String → Option Micro
  labels : List (String × Nat) := []
  data : List (UInt64 × Data) := []

@[extern "hw_base"] opaque base : Unit → UInt64
def PAGE : UInt64 := base () + 0x1000

/-! ### Changes of a meaning in one place -/
def arity : Op → Nat
  | .ext .. | .sext _ | .eqz | .lzcnt | .tzcnt | .popcnt | .freduce _ | .freduceOk _ | .cvtI2F | .cvtF2I | .cvtF2IOk | .sbox _ | .mixColumn _ => 1
  | .adc | .sbb | .carry _ | .borrow _ | .ovfAdd _ | .ovfSub _ | .tern _ | .mux | .fma .. | .fmaOk .. | .div2 | .rem2 => 3
  | _ => 2
def near : Op → List Op
  | .add => [.sub, .or, .xor] | .sub => [.add, .xor] | .mul => [.umulh, .mul32u, .mul52lo] | .umulh => [.smulh] | .smulh => [.umulh]
  | .adc => [.add, .sbb] | .sbb => [.sub, .adc]
  | .carry n => [.borrow n, .carry (n - 1), .ovfAdd n] | .borrow n => [.carry n, .borrow (n - 1), .ovfSub n, .borrow (96 - n)]
  | .ovfAdd n => [.ovfSub n, .carry n, .ovfAdd (n - 1)] | .ovfSub n => [.ovfAdd n, .borrow n, .ovfSub (n - 1), .ovfSub (96 - n)]
  | .and => [.or, .xor] | .or => [.xor, .and, .add] | .xor => [.or, .and, .sub]
  | .tern i => (List.range 8).map fun k => .tern (i ^^^ (1 <<< k))
  | .shl => [.shr, .rol] | .shr => [.sar, .shl] | .sar => [.shr] | .rol => [.shl]
  | .ext l n => [.ext (l + 1) n, .ext l (n + 1), .ext l (n - 1)] ++ (if l > 0 then [.ext (l - 1) n] else [])
  | .sext n => [.sext (n - 1), .sext (n + 1), .ext 0 n] | .eqz => [.ext 0 1, .ext 63 1]
  | .ltu => [.lts] | .lts => [.ltu] | .mul52lo => [.mul52hi, .mul, .mul32u] | .mul52hi => [.mul52lo, .umulh]
  | .mul32u => [.mul32s, .mul] | .mul32s => [.mul32u] | .pdep => [.pext] | .pext => [.pdep] | .lzcnt => [.tzcnt] | .tzcnt => [.lzcnt] | .popcnt => [.tzcnt]
  | .fma a b => [.fma (!a) b, .fma a (!b)] | _ => []
def srcs : Src → List Src
  | .loc l => [.loc ((l + 1) % 288), .loc ((l + 8) % 288), .c 0]
  | .m i => [.m (i + 1), .c 0]
  | .c v => [.c (v + 1), .c (v - 1), .c (v ^^^ 0x8000000000000000)]
def short {α} [Repr α] (x : α) : String := ((toString (repr x)).replace "Isa." "").replace "X86." "" |>.replace "\n" " "
partial def mutE : E → List (String × E)
  | .src s => (srcs s).map fun t => (s!"{short s}->{short t}", .src t)
  | .sym s => [("sym->next", .next), ("sym+1", .add (.sym s) (.c 1))]
  | .next => [("next+1", .add .next (.c 1))]
  | .sel x l => (mutE x).map (fun (d, x) => ("sel." ++ d, .sel x l)) ++
      (List.range l.length).map fun k => (s!"sel alt {k}", .sel x (l.set k (l.getD ((k + 1) % l.length) (.c 0) |> fun t => if l.length == 1 then .c 0 else t)))
  | .op o a b c =>
    let n := arity o
    let p := short o
    (near o).map (fun q => (s!"{p}->{short q}", .op q a b c)) ++ [(s!"{p}->first", a)] ++
    (if n ≥ 2 then [(s!"{p}->second", b), (s!"{p} swap", if o == .mux then .op o a c b else .op o b a c)] else []) ++
    (if o == .mul52lo || o == .mul52hi then [51, 50].flatMap fun k => [(s!"{p} a{k}", .op o (a.ext 0 k) b c), (s!"{p} b{k}", .op o a (b.ext 0 k) c)] else []) ++
    (mutE a).map (fun (d, x) => (s!"{p}.1 {d}", .op o x b c)) ++
    (if n ≥ 2 then (mutE b).map fun (d, x) => (s!"{p}.2 {d}", .op o a x c) else []) ++
    (if n ≥ 3 then (mutE c).map fun (d, x) => (s!"{p}.3 {d}", .op o a b x) else [])
def mutList (l : List E) : List (String × List E) := l.zipIdx.flatMap fun (e, k) => (mutE e).map fun (d, x) => (s!"{k}: {d}", l.set k x)
def mutM (μ : Micro) : List (String × Micro) :=
  (μ.sets.zipIdx.flatMap fun ((l, e), k) => [(s!"drop set {l}", { μ with sets := μ.sets.eraseIdx k }), (s!"move set {l}", { μ with sets := μ.sets.set k ((l + 8) % 288, e) })] ++
    (mutE e).map fun (d, x) => (s!"set {l}: {d}", { μ with sets := μ.sets.set k (l, x) })) ++
  (μ.require.zipIdx.map fun (_, k) => (s!"drop require {k}", { μ with require := μ.require.eraseIdx k })) ++
  (mutList μ.require).map (fun (d, x) => ("require " ++ d, { μ with require := x })) ++
  (μ.undef.map fun l => (s!"info: {l} kept, not unspecified", { μ with undef := μ.undef.erase l })) ++
  (match μ.acc with
   | none => []
   | some a => ([("size+1", { a with size := a.size + 1 }), ("size-1", { a with size := a.size - 1 }), ("size*2", { a with size := a.size * 2 }),
        ("align", { a with align := if a.align == 1 then max 2 a.size else 1 }), ("align2", { a with align := if a.align == 1 then 2 else a.align / 2 })] ++
      (if a.load then [("no load", { a with load := false })] else []) ++ (if a.store.isEmpty then [] else [("no store", { a with store := [] })]) ++
      (mutE a.addr).map (fun (d, x) => ("addr " ++ d, { a with addr := x })) ++ (mutList a.store).map fun (d, x) => ("store " ++ d, { a with store := x })).map
        fun (d, a) => (d, { μ with acc := some a })) ++
  (match μ.next with
   | .fall => [("fall->next+1", { μ with next := .jump (.add .next (.c 1)) })]
   | .jump t => ("jump->fall", { μ with next := .fall }) :: (mutE t).map fun (d, x) => ("jump " ++ d, { μ with next := .jump x })
   | .branch c t => [("branch->fall", { μ with next := .fall }), ("branch->jump", { μ with next := .jump t })] ++
      (mutE c).map (fun (d, x) => ("cond " ++ d, { μ with next := .branch x t })) ++ (mutE t).map fun (d, x) => ("target " ++ d, { μ with next := .branch c x }))

partial def leaves : E → List Src
  | .src s => [s] | .op _ a b c => leaves a ++ leaves b ++ leaves c | .sel x l => leaves x ++ l | _ => []
def constants (μ : Micro) : ByteArray :=
  words ((μ.sets.flatMap (leaves ·.2) ++ μ.require.flatMap leaves).filterMap (fun | .c v => some (u64 v) | _ => none)).eraseDups

/-! ### One instruction from one state -/
inductive Out where
  | same | fault | stricter | beyond | differs (why : String)
  deriving BEq
structure Rec where
  pre : ByteArray
  post : ByteArray
  m0 : ByteArray
  m1 : ByteArray
  regs : Array Nat      -- locations that the processor changed
  mems : Array Nat      -- and bytes
def judge (c : Ctx) (seen : ByteArray) (it : Item) (μ : Micro) (r : Rec) (full : Bool) : Out :=
  let page := PAGE.toBitVec
  let constant (a : W) : Option Byte := c.data.findSome? fun (b, d) => let o := (u64 a - b).toNat; if o < d.size then some (byteOf d.words o) else none
  let s : State := { reg := w r.pre, rip := it.addr.toBitVec, mem := fun a => let o := (a - page).toNat; if o < 4096 then (r.m0.get! o).toBitVec else (constant a).getD 0 }
  let faulted := g r.post 289 != 0
  let once := μ.step c.sym it.next.toBitVec (w r.post)
  match once s with
  | none => if faulted then .fault else .stricter
  | some (s', e) =>
    let o := (e.addr - page).toNat
    let out := e.size ≠ 0 ∧ o + e.size > 4096 ∧ (constant e.addr).isNone
    if faulted then (if out then .fault else .differs s!"the processor faults (signal {g r.post 289}, code {g r.post 292}, at {hex (g r.post 291)}), the model doesn't") else
    let locs := if full then List.range 288 else μ.sets.map (·.1) ++ r.regs.toList
    match locs.find? fun l => g seen l != 0 && s'.reg l != w r.post l with
    | some l => .differs s!"loc {l}: was {hex (g r.pre l)} model {hex (u64 (s'.reg l))} processor {hex (g r.post l)}"
    | none =>
      let places := (if e.isStore then (List.range (e.size + 16)).filterMap fun k => let x := (e.addr + .ofNat 64 k - 8 - page).toNat; if x < 4096 then some x else none else []) ++ r.mems.toList
      match places.find? fun x => s'.mem (page + .ofNat 64 x) != (r.m1.get! x).toBitVec with
      | some x => .differs s!"byte {x} (access at {o})"
      | none => if s'.rip != w r.post 288 then .differs s!"next address: model {hex (u64 s'.rip)} processor {hex (g r.post 288)}" else if out then .beyond else .same

def isFp (a64 : Bool) (μ : Micro) : Bool := μ.require.any fun e => (leaves e).contains (.loc Loc.mxcsr) && (!a64 || !μ.undef.isEmpty)

/-- The state number t for an instruction: a register of the address is set so that the access falls in or at an end of a page between two holes. -/
def record (c : Ctx) (it : Item) (μ : Option Micro) (seed t : Nat) (tag := false) (fix : List (Char × Nat × UInt64) := []) (exact := false) : IO Rec := do
  let μ' := μ.getD {}
  let free := fun (k : Char) (l : Nat) => !(exact && fix.any fun (j, i, _) => j == k && i == l)      -- exact: the given values stay as they are
  let mut pre ← hwGen (seed.toUInt64 * 1000003 + it.addr) t.toUInt64 (isFp c.a64 μ') (constants μ') PAGE 512
  for (k, l, v) in fix do if k == 'r' then pre := set pre l.toUSize v
  let zs : List Nat := if it.text.startsWith "sqrdmlah" && t % 4 == 3 then (it.text.splitOn "z").tail.map fun x => (String.ofList (x.toList.takeWhile Char.isDigit)).toNat! else []
  if let [d, a, b] := zs then
    for l in [0, 1] do      -- a sum at the edge of saturation, which random states and the solver do not find
      if t / 8 % 2 == 1 && free 'r' (Loc.v a l) && free 'r' (Loc.v b l) then      -- and a product at the edge of rounding
        let x := get pre (Loc.v a l).toUSize ||| 1
        let inv := (List.range 5).foldl (fun y _ => y * (2 - x * y)) x
        pre := set (set pre (Loc.v a l).toUSize x) (Loc.v b l).toUSize (inv * (0x4000000000000000 * (1 + 2 * (t / 16 % 2)).toUInt64 - (t / 32 % 2).toUInt64))
      let q : Int := (2 * (get pre (Loc.v a l).toUSize).toBitVec.toInt * (get pre (Loc.v b l).toUSize).toBitVec.toInt + 2 ^ 63) / 2 ^ 64
      let r := Int.ofNat (t / 4 % 2)
      if free 'r' (Loc.v d l) then pre := set pre (Loc.v d l).toUSize (UInt64.ofBitVec (BitVec.ofInt 64 (if 0 ≤ q then 2 ^ 63 - 1 - q + r else -2 ^ 63 - q - r)))
  let mut at' : Option UInt64 := none
  if let some a := μ'.acc then
    let size := a.size.toUInt64
    let r ← rnd
    let k := (t / 20 + t) % 10
    let mut want : UInt64 := PAGE + show UInt64 from match k with
      | 0 => 4096 - size | 1 => 4097 - size | 2 => 0 | 3 => 0 - 1 | 4 => 4096 - (r % (size + 1)) | 5 | 6 => 64 * (r % 60) | 7 => 8 * (r % 480) | 8 => (r % 240) * 16 + (r / 4096 % 2) * 8 | _ => r % 3900
    let ls := ((leaves a.addr).filterMap fun | .loc l => some l | _ => none).eraseDups
    let ev := fun (p : ByteArray) => u64 (a.addr.eval c.sym it.next.toBitVec (w p) fun _ => 0)
    if it.text.startsWith "rep" && free 'r' 1 then pre := set pre 1 (1 + r % 4)
    let ls := ls.filter (free 'r')
    match ls.find? fun l => ev (set pre l.toUSize 1) - ev (set pre l.toUSize 0) == 1 with
    | some l =>
      let a0 := ev (set pre l.toUSize 0)
      if c.a64 && l == A64.spLoc then want := want - (want - a0) % 16 + (if t % 8 == 7 then 1 <<< (r / 16 % 4) else 0)
      pre := set pre l.toUSize (want - a0 + if tag then (r >>> 56) <<< 56 else 0)
    | none => if let [l] := ls then      -- one register as base and index, or an index alone
        let a0 := ev (set pre l.toUSize 0)
        let d := ev (set pre l.toUSize 1) - a0
        pre := set pre l.toUSize ((want - a0) / d)
    at' := some (ev pre)
  for (k, i, v) in fix do if let ('m', some a) := (k, at') then if a ≥ PAGE ∧ a + 8 * i.toUInt64 + 8 ≤ PAGE + 4096 then hwWrite (a + 8 * i.toUInt64) (words [v])
  let target := (← rnd) % 0x7fff00000000 &&& (if c.a64 then ~~~3 else ~~~0)
  match μ'.next with
  | .jump (.src (.loc l)) => if free 'r' l then pre := set pre l.toUSize target
  | .jump (.src (.m 0)) => if let some a := at' then if a ≥ PAGE ∧ a + 8 ≤ PAGE + 4096 ∧ free 'm' 0 then hwWrite a (words [target])
  | _ => pure ()
  let m0 ← hwRead PAGE 4096 true
  let post ← hwStep pre it.addr it.steps.toUInt64 (!it.text.startsWith "rep")
  let m1 ← hwRead PAGE 4096 true
  return { pre, post, m0, m1, regs := diff pre post 8 288, mems := diff m0 m1 1 4096 }

structure Tally where
  items : Nat := 0
  states : Nat := 0
  faults : Nat := 0
  stricter : Nat := 0
  beyond : Nat := 0
  differs : Nat := 0
  absent : Nat := 0
  nomeaning : Nat := 0
  extra : UInt64 := 0
  undef : List Nat := []
  deriving Inhabited

/-- each N seed part parts [text mutants] [first]: every instruction in N states. -/
def each (c : Ctx) (seen : ByteArray) (n seed part parts : Nat) (mutants : Option String) (micro tag : Bool) : IO UInt32 := do
  let mut muts : HashMap Nat (List String) := {}
  let mut unread := 0
  if let some f := mutants then
    for l in ← IO.FS.lines f do
      let [a, t] := l.splitOn "\t" | continue
      muts := muts.alter a.toNat! fun o => some (t :: o.getD [])
  let mut tally : HashMap String Tally := {}
  let mut first : HashMap String Unit := {}
  let mut made := 0
  let mut caught := 0
  let mut k := 0
  for (it, i) in c.items.zipIdx do
    if it.steps == 0 then continue
    let new := !first.contains it.form
    first := first.insert it.form ()
    if micro && !new then continue
    k := k + 1
    if k % parts != part then continue
    let read := (muts.getD it.line []).filterMap fun t => (c.parse t).map (t, ·)
    unread := unread + (muts.getD it.line []).length - read.length
    let mut alive := read ++ if micro then (it.μ.map mutM).getD [] else []
    made := made + alive.length
    let mut y : Tally := { tally.getD it.form {} with undef := (it.μ.map (·.undef)).getD [] }
    y := { y with items := y.items + 1 }
    let mut said := 0
    for t in [0:n] do
      let r ← record c it it.μ seed t tag
      let sig := g r.post 289
      let some μ := it.μ | do
        IO.println s!"NOMEANING {i} {it.text}: signal {sig}"
        y := { y with nomeaning := y.nomeaning + 1 }; made := made - alive.length; alive := []; break
      if sig == 4 then IO.println s!"ABSENT {i} {it.text}"; y := { y with absent := y.absent + 1 }; made := made - alive.length; alive := []; break
      let o := judge c seen it μ r (t % 8 == 0 || n ≤ 64)
      y := { y with states := y.states + 1, extra := y.extra ||| g r.post 290 }
      if sig != 0 && (r.regs.any (g seen · != 0) || !r.mems.isEmpty || g r.post 288 != it.addr) then y := { y with extra := y.extra ||| 0x10000 }
      match o with
      | .same => pure ()
      | .fault => y := { y with faults := y.faults + 1 }
      | .stricter => y := { y with stricter := y.stricter + 1 }
      | .beyond => y := { y with beyond := y.beyond + 1 }
      | .differs why =>
        y := { y with differs := y.differs + 1 }
        if said < 2 then IO.println s!"DIFF {i} {it.text} state {t}: {why}"
        said := said + 1
      if !alive.isEmpty then
        let rest := alive.filter fun (_, ν) => judge c seen it ν r false == o
        caught := caught + alive.length - rest.length
        alive := rest
      else if (mutants.isSome || micro) && t > 40 then break
    for (d, _) in alive do IO.println s!"MISSED {i} {it.text} => {d}"
    tally := tally.insert it.form y
  for (f, y) in tally do
    IO.println s!"FORM {f}\t{y.items}\t{y.states}\t{y.faults}\t{y.stricter}\t{y.beyond}\t{y.differs}\t{y.absent}\t{y.nomeaning}\t{hex y.extra}\t{y.undef}"
  IO.println s!"END mutants {made} caught {caught} unread {unread}"
  return 0

/-- ldmxcsr with each of the values below 2^20, stmxcsr with each of 2^16. -/
def sweep (c : Ctx) (seen : ByteArray) : IO UInt32 := do
  for it in c.items do
    let ld := it.text.startsWith "ldmxcsr"
    if !ld && !it.text.startsWith "stmxcsr" then continue
    let some μ := it.μ | continue
    let some a := μ.acc | continue
    let mut n : HashMap String Nat := {}
    for v in [0:if ld then 2 ^ 20 else 2 ^ 16] do
      let mut pre ← hwGen 1 v.toUInt64 false .empty PAGE 8
      pre := set pre 4 0
      pre := set pre 4 (PAGE + 16 - u64 (a.addr.eval c.sym 0 (w pre) fun _ => 0))
      if ld then hwWrite (PAGE + 16) (words [v.toUInt64]) else pre := set pre 20 v.toUInt64
      let m0 ← hwRead PAGE 4096 true
      let post ← hwStep pre it.addr 1 true
      let m1 ← hwRead PAGE 4096 true
      let o := match judge c seen it μ { pre, post, m0, m1, regs := diff pre post 8 288, mems := diff m0 m1 1 4096 } false with
        | .same => "same" | .fault => "fault" | .stricter => s!"stricter, bits from 16 on {v >>> 16}" | .beyond => "beyond" | .differs _ => "DIFF"
      n := n.alter o fun x => some (x.getD 0 + 1)
    IO.println s!"SWEEP {it.text}: {n.toList}"
  return 0

/-! ### Whole calls -/
abbrev Pages := HashMap UInt64 ByteArray
def need (p : Pages) (a : UInt64) : IO (Option Pages) := do
  let b := a &&& ~~~4095
  if p.contains b then return some p
  let x ← hwRead b 4096 false
  return if x.size == 0 then none else some (p.insert b x)

/-- The model runs on its own state from the entry.  After each step the registers are compared, and the memory at the model's access and 64 bytes to
either side, as far as it is mapped; at the end, all the pages that the model holds.  due: a changed meaning that leaves other bytes than the true one has to show at that step. -/
partial def follow (c : Ctx) (seen : ByteArray) (pre : ByteArray) (pc back : UInt64) (pages : Pages) (hits : IO.Ref (Array Nat)) (seeded : Option (Nat × Micro) := none) (native := false) (due := false) : IO (Except String Nat) := do
  let final ← if native then hwRun else pure .empty      -- the processor runs the call at once; the model's unspecified values are random
  let mut cur := pre
  let mut pc := pc
  let mut pages := pages
  let mut n := 0
  while pc != back do
    let some i := c.at'[pc]? | return .error s!"the model is at {hex pc}, outside the program"
    let it := c.items[i]!
    let some μ := (match seeded with | some (j, ν) => if i == j then some ν else it.μ | none => it.μ) | return .error s!"no meaning: {it.text}"
    if let some a := μ.acc then if a.size != 0 then
      let x := u64 (a.addr.eval c.sym it.next.toBitVec (w cur) fun _ => 0)
      for y in [x, x + a.size.toUInt64 - 1] do
        let some q ← need pages y | return .error s!"step {n} {it.text}: the model touches {hex y}, which is not mapped"
        pages := q
      for y in [x - 64, x + a.size.toUInt64 + 63] do pages := (← need pages y).getD pages
    let junk ← rnd
    let mut post ← if native then pure (words ((List.range 288).map fun l => (junk >>> (l % 64).toUInt64) &&& 1)) else hwNext it.steps.toUInt64
    if !native then for _ in [0:16] do      -- padding is not in the program: the processor runs through it, and nothing may change
      if g post 289 != 0 || g post 288 == back || c.at'.contains (g post 288) then break
      let more ← hwNext 1
      if !(diff post more 8 288).isEmpty then return .error s!"step {n} {it.text}: the padding at {hex (g post 288)} changes registers"
      post := more
    let ps := pages
    let cu := cur
    let s : State := { reg := w cu, rip := pc.toBitVec, mem := fun a => let a := u64 a; ((ps.getD (a &&& ~~~4095) .empty).get! (a &&& 4095).toNat).toBitVec }
    let some (s', e) := μ.step c.sym it.next.toBitVec (w post) s | return .error s!"step {n} {it.text}: the model faults"
    if !native && g post 289 != 0 then return .error s!"step {n} {it.text}: signal {g post 289} at {hex (g post 291)}"
    let news := (μ.sets.map (·.1) ++ μ.undef).map fun l => (l, u64 (s'.reg l))
    let stored := if e.isStore then (List.range e.size).map fun k => let a := e.addr + .ofNat 64 k; (u64 a, UInt8.ofBitVec (s'.mem a)) else []
    let (x, y) := (u64 e.addr, u64 e.addr + e.size.toUInt64)
    let (lo, hi) := (if ps.contains ((x - 64) &&& ~~~4095) then x - 64 else x &&& ~~~4095, if ps.contains ((y + 63) &&& ~~~4095) then y + 64 else (y + 4095) &&& ~~~4095)
    if e.isStore && (List.range 8).any fun k => [x - 1 - k.toUInt64, y + k.toUInt64].any fun a => lo ≤ a && a < hi && s'.mem a.toBitVec != s.mem a.toBitVec then
      return .error s!"step {n} {it.text}: the model writes beside its access"
    let due := due && seeded.any (·.1 == i) && (it.μ.bind (·.step c.sym it.next.toBitVec (w post) s)).any fun (t, f) =>
      (List.range f.size).any fun k => t.mem (f.addr + .ofNat 64 k) != s'.mem (f.addr + .ofNat 64 k)
    for (l, v) in news do cur := set cur l.toUSize v
    if let some l := if native then none else (diff cur post 8 288).find? (g seen · != 0) then
      return .error s!"step {n} {it.text}: loc {l} model {hex (g cur l)} processor {hex (g post l)}"
    if !native && g post 290 &&& 0xef != 0 then return .error s!"step {n} {it.text}: state outside the model changed: {hex (g post 290)}"
    for (a, b) in stored do pages := pages.modify (a &&& ~~~4095) (·.set! (a &&& 4095).toNat b)
    if !native && e.size != 0 then
      let (p, q) := (lo &&& ~~~4095, (hi - 1) &&& ~~~4095)
      let mine := (pages.getD p .empty).extract (lo - p).toNat (hi - p).toNat ++ if p == q then .empty else (pages.getD q .empty).extract 0 (hi - q).toNat
      let real ← hwRead lo (hi - lo) false
      if real.size != mine.size then return .error s!"step {n} {it.text}: the memory at the access can't be read"
      if let some k := (diff mine real 1 mine.size.toUSize)[0]? then return .error s!"step {n} {it.text}: byte {Int.ofNat k - Int.ofNat (x - lo).toNat} from the start of the access"
    if due then return .error "missed"
    pc := u64 s'.rip
    if !native && pc != g post 288 then return .error s!"step {n} {it.text}: next address model {hex pc} processor {hex (g post 288)}"
    hits.modify (·.modify i (· + 1))
    n := n + 1
  if native then
    if g final 288 != back ∨ g final 290 &&& 0xff != 0 then return .error s!"the processor ends at {hex (g final 288)}, signal {g final 289}, outside the model {hex (g final 290)}"
    if let some l := (diff cur final 8 288).find? (g seen · != 0) then return .error s!"at the end: loc {l} model {hex (g cur l)} processor {hex (g final l)}"
  for (a, b) in pages do
    let d := diff b (← hwRead a 4096 false) 1 4096
    if !d.isEmpty then return .error s!"at the end: {d.size} bytes of page {hex a} differ, from {d[0]!}"
  return .ok n

/-- Slot k is a mapping of some pages between holes; n bytes lie at its end or at its start. -/
def slot (k : Nat) : UInt64 := base () + 0x100000 + 0x20000 * k.toUInt64
def slotSize (k : Nat) : UInt64 := if k == 0 then 25 * 4096 else if k == 1 then 12 * 4096 else 4096
def place (k n : Nat) : IO UInt64 := do return if (← rnd) &&& 1 == 0 then slot k else slot k + slotSize k - n.toUInt64
def pick {α} [Inhabited α] (l : List α) : IO α := do return l[← below l.length]!

/-- The label, the arguments, the bytes of stack below the return address, and MXCSR, within the premises of the unit's theorem. -/
def call (a64 : Bool) (u : String) (big : Bool) : IO (List UInt64 × Nat × Option UInt64) := do
  let junk ← rnd
  let N := fun (n : Nat) => n.toUInt64
  let guard := some (0x1f80 ||| if junk &&& 64 == 0 then junk &&& 0x3f else 0x3f)
  let some' (n : Nat) : IO Nat := do pick [0, 1, n, ← below 1029, 1028 - n, 4 * (← below 6), 2 ^ 64 - 1, junk.toNat, junk.toNat % 8, 100, 100 + n, 100 - n]
  for V in if a64 then [trios384, trios521] else [planes false, planes true, pairs false, pairs true] do
    if u == ("scan" ++ V.suffix).toLower then repeat
      let (len, count) := (8 * V.planes * (← below 65), ← pick [4, ← below 14, ← below (if big then 256 else 20)])
      let off ← pick [0, len / 2]
      let some s := V.scan len off count (← (List.range (2 + (← below 2))).mapM fun _ => some' count) | continue
      let (t, d) := (← place 1 (8 * len), ← place 3 (2 * count + s.over))
      return ((← place 0 (8 * V.size)) :: s.slots.map fun | .num n => N n | .table o => t + N (8 * o) | .digits => d | .unused => junk, 0, none)
    for x in V.units do if u == (x ++ V.suffix).toLower then repeat
      let n ← below (if big then 1029 else 14)
      let args ← (List.range (2 + (← below 5))).mapM fun _ => some' n
      let some t := V.task x (fun _ => 0) args | continue
      if t.lanes.length > (if big then 1029 else 24) || t.lanes.any fun | (_, .chain (.doubles k) ..) | (_, .chain (.turns k) ..) | (_, .chain (.ahead k) ..) => k > 4 | _ => false then continue
      let plain := x == "sum" || x == "move"
      let w ← place 0 (8 * V.size)
      if a64 then      -- word 186 chooses SVE2
        if junk &&& 1 == 0 || (← IO.getEnv "NOSVE2").isSome then hwWrite (w + 1488) (words [0])
        return (w :: args.map N, if plain then 0 else 32, none)
      return (w :: args.map N, if plain then 0 else 24, if plain then none else guard)
  match u with
  | "divide" | "divide30" => return ([← place 1 (if u == "divide" then 840 else 1344), N (1 + (← below 4)), junk &&& 1], 32, guard)
  | "update" | "update30" => return ([← place 1 (if u == "update" then 840 else 1344), junk], 24, guard)
  | "drain" => return ([← place 2 8], if a64 then 0 else 648, none)
  | "zeroregisters" => return ([N (← below (if (← IO.getEnv "NO512").isSome then 2 else 3))], 0, none)
  | "divideneon" => return ([← place 2 304, ← place 3 76, junk, N (← pick [31, 41]), junk >>> 7 &&& 1], 0, none)
  | "mulwords" | "sqrwords" | "addwords" | "subwords" =>
    let n := 1 + (← below (if big then 80 else 6))
    let period ← if u == "mulwords" then pick [1, n, 1 + (← below n)] else pure n
    let d ← place 1 (48 * n)
    let a ← if junk &&& 3 == 0 then pure d else place 0 (48 * n)
    let b ← if junk &&& 12 == 0 && period == n then pure d else place 2 (48 * period)
    return (if u == "sqrwords" then [d, a, N n] else [d, a, b, N n] ++ if u == "mulwords" then [N period] else [], 32, none)
  | "doublewords" => return ([← place 2 384, N (1 + (← below 4))], 32, none)
  | "stepswords" =>
    let n := 1 + (← below 4)
    return ([← place 2 624, ← place 1 (48 * n), ← place 3 (48 * n), N n], 32, none)
  | "scanthree" =>
    let limbs ← pick [6, 9]
    let groups ← pick [1, 2, 4, 8, 16, 32, 64]
    return ([← place 2 (8 * (3 * limbs + 3)), ← place 1 (8 * ((groups - 1) * 4 * limbs + 12)), N limbs, N groups, ← place 3 8], 0, none)
  | _ => return ([], 0, none)

def entries (c : Ctx) : List (String × Nat) := c.labels.filterMap fun (n, k) =>
  let u := (n.drop 4).toString
  if n.startsWith "fastprun" || n.startsWith "Lm_run" || n.startsWith "Lgo_" && !u.contains '_' then some (u, k) else none

def setUp (c : Ctx) (u : String) (e : Nat) (seed t : Nat) : IO (ByteArray × UInt64 × Pages) := do
  for k in [0:5] do discard <| hwGen (seed.toUInt64 + 77 * k.toUInt64) (if t % 3 == 0 then 10 + 20 * t.toUInt64 else t.toUInt64) false .empty (slot k) (slotSize k / 8)
  let mut pre ← hwGen (seed.toUInt64 * 31 + e.toUInt64) t.toUInt64 false .empty PAGE 0
  let (args, low, mx) ← call c.a64 u (t % 64 == 63)
  let back : UInt64 := base () + 0x800000 + (← rnd) % 0x100000 * 4
  let top := slot 4 + 4096 - 8 * (args.length.toUInt64 + 1)
  let sp := if (← rnd) &&& 1 == 0 then slot 4 + low.toUInt64 else if c.a64 then top &&& ~~~15 else top
  hwWrite (sp + 8) (words args)
  if c.a64 then pre := set (set pre A64.spLoc.toUSize sp) (A64.xLoc 30).toUSize back else
    hwWrite sp (words [back]); pre := set pre 4 sp
  if let some m := mx then pre := set pre 20 m
  let mut pages : Pages := {}
  for k in [0:5] do for j in [0:(slotSize k / 4096).toNat] do pages := (← need pages (slot k + 4096 * j.toUInt64)).get!
  discard <| hwStep pre c.items[e]!.addr 0 false
  return (pre, back, pages)

def report (c : Ctx) (hits : IO.Ref (Array Nat)) : IO Unit := do
  let h ← hits.get
  IO.println s!"HITS {h.toList}"
  IO.println s!"reached {(h.filter (· > 0)).size} of {(c.items.filter (·.μ.isSome)).size}"

def whole (c : Ctx) (seen : ByteArray) (n seed : Nat) (only : String) (native := false) : IO UInt32 := do
  let hits ← IO.mkRef (Array.replicate c.items.size 0)
  for (u, e) in entries c do
    if only != "" && only != u then continue
    let mut steps := 0
    let mut bad := 0
    for t in [0:n] do
      let (pre, back, pages) ← setUp c u e seed t
      match ← follow c seen pre c.items[e]!.addr back pages hits none native with
      | .ok k => steps := steps + k
      | .error why => bad := bad + 1; if bad < 3 then IO.println s!"DIFF {u} call {t}: {why}"
    IO.println s!"UNIT {u}\t{n}\t{steps}\t{bad}"
  report c hits
  return 0

/-- The control: in each call the meaning of one instruction is changed in one place. -/
def wholeSeeded (c : Ctx) (seen : ByteArray) (n seed : Nat) : IO UInt32 := do
  for (u, e) in entries c do
    let mut caught := 0
    let mut made := 0
    for t in [0:n] do
      let hits ← IO.mkRef (Array.replicate c.items.size 0)
      let t := t + t / 63
      let (pre, back, pages) ← setUp c u e seed t
      let .ok _ ← follow c seen pre c.items[e]!.addr back pages hits | continue
      let i ← pick ((← hits.get).toList.zipIdx.filterMap fun (h, i) => if h > 0 then some i else none)
      let ms := mutM c.items[i]!.μ.get!
      let (d, ν) := ms[← below ms.length]?.getD ("none", {})
      let (pre, back, pages) ← setUp c u e seed t
      made := made + 1
      match ← follow c seen pre c.items[e]!.addr back pages hits (some (i, ν)) with
      | .ok _ => IO.println s!"MISSED {i} {c.items[i]!.text} => {d}"
      | .error _ => caught := caught + 1
    IO.println s!"SEEDED {u}\t{made}\t{caught}"
  return 0

/-- The control for stores: in each call one store of the model is shorter than the processor's, or left out. -/
def stores (c : Ctx) (seen : ByteArray) (n seed : Nat) : IO UInt32 := do
  for (u, e) in entries c do
    let mut r := (0, 0, 0)
    for t in [0:n] do
      let hits ← IO.mkRef (Array.replicate c.items.size 0)
      let t := t + t / 63
      let (pre, back, pages) ← setUp c u e seed t
      let .ok _ ← follow c seen pre c.items[e]!.addr back pages hits | continue
      let all := (← hits.get).toList.zipIdx.filterMap fun (h, i) => c.items[i]!.μ.bind fun μ => μ.acc.bind fun a => if h > 0 && !a.store.isEmpty then some (i, μ, a) else none
      let some (i, μ, a) := all[← below all.length]? | continue
      let some (d, a) := [("size-1", { a with size := a.size - 1 }), ("size/2", { a with size := a.size / 2 }), ("no store", { a with store := [] })][← below 3]? | continue
      if a.size == 0 then continue
      let (pre, back, pages) ← setUp c u e seed t
      match ← follow c seen pre c.items[e]!.addr back pages hits (some (i, { μ with acc := some a })) false true with
      | .ok _ => r := (r.1, r.2.1 + 1, r.2.2)
      | .error "missed" => IO.println s!"MISSED {i} {c.items[i]!.text} => {d}"; r := (r.1, r.2.1, r.2.2 + 1)
      | .error _ => r := (r.1 + 1, r.2)
    IO.println s!"STORES {u}\t{r.1}\t{r.2.1}\t{r.2.2}"
  return 0

/-- The program runs its own tests; of each unit the first calls and then one in every are followed, up to a number of steps. -/
partial def real (c : Ctx) (seen : ByteArray) (every budget : Nat) : IO UInt32 := do
  let hits ← IO.mkRef (Array.replicate c.items.size 0)
  let es := entries c
  let marks := words (es.map fun (_, e) => c.items[e]!.addr)
  let mut n : HashMap String (Nat × Nat × Nat × Nat) := {}
  let mut mx : HashMap String Nat := {}
  let mut total := 0
  while total < budget do
    let pre ← hwUntil marks
    if pre.size == 0 then break
    let pc := g pre 288
    let some (u, _) := es.find? fun (_, e) => c.items[e]!.addr == pc | throw (.userError s!"stopped at {hex pc}")
    let (calls, done, steps, bad) := n.getD u (0, 0, 0, 0)
    mx := mx.alter s!"{u} control {hex (g pre 20 &&& (if c.a64 then ~~~0 else ~~~0x3f))} DF {g pre 294 >>> 10 &&& (if c.a64 then 0 else 1)}" fun x => some (x.getD 0 + 1)
    let asked ← match ← IO.getEnv "FLAG" with      -- a word of the program that asks for the call to be followed
      | some a => do pure (g (← hwRead (unhex a) 8 false) 0 != 0)
      | none => pure (calls < 20)
    if asked || calls % every == 0 then
      for (a, d) in c.data do
        if (← hwRead a d.size.toUInt64 false).toList != (words (d.words.map u64)).toList.take d.size then IO.println s!"DIFF {u}: data at {hex a} is not the program's"
      let back ← if c.a64 then pure (g pre (A64.xLoc 30)) else do pure (g (← hwRead (g pre 4) 8 false) 0)
      match ← follow c seen pre pc back {} hits with
      | .ok k => n := n.insert u (calls + 1, done + 1, steps + k, bad); total := total + k; if k > 5000 then IO.eprintln s!"CALL {u} {calls} {k}"
      | .error why => IO.println s!"DIFF {u} call {calls}: {why}"; n := n.insert u (calls + 1, done + 1, steps, bad + 1)
    else
      discard <| hwNext 1
      n := n.insert u (calls + 1, done, steps, bad); total := total + 1
  for (u, (a, b, s, d)) in n do IO.println s!"REAL {u}\t{a}\t{b}\t{s}\t{d}"
  IO.println s!"ENTRY {mx.toList}"
  report c hits
  return 0

/-- Rows for the kernel: states before and after, as Lean text. -/
def rows (c : Ctx) (seen : ByteArray) (n seed : Nat) : IO UInt32 := do
  let l := fun (b : ByteArray) (k : Nat) => " ".intercalate ((List.range k).map fun i => hex (g b i))
  IO.println s!"SEEN {l seen 288}"
  IO.println s!"CODE {" ".intercalate ((List.range (c.items.size + 1)).map fun k => hex (u64 (c.sym (.code k))))}"
  IO.println s!"DATA {" ".intercalate (c.data.map (hex ·.1))}"
  for (it, i) in c.items.zipIdx do
    let some μ := it.μ | continue
    let mut k := 0
    for t in [0:40 * n] do
      if k == n then break
      let r ← record c it it.μ seed (7 * t + i)
      if g r.post 289 == 0 && judge c seen it μ r true != .beyond && judge c seen it μ r true != .stricter then
        let a := (μ.acc.map fun a => (u64 (a.addr.eval c.sym it.next.toBitVec (w r.pre) fun _ => 0) - PAGE).toNat).getD 0
        let lo := min (a / 8 - 2) 490
        let win := fun (b : ByteArray) => " ".intercalate ((List.range 22).map fun j => hex (g b (lo + j)))
        if r.mems.all fun x => 8 * lo ≤ x ∧ x < 8 * lo + 176 then
          IO.println s!"ROW {i} {hex it.addr} {hex it.next} {hex (PAGE + 8 * lo.toUInt64)} {hex (g r.post 288)} | {l r.pre 288} | {l r.post 288} | {win r.m0} | {win r.m1}"
          k := k + 1
  return 0

/-! ### Changes that no state showed, as questions to an SMT solver: is there a state in which the two meanings differ? -/
def bv (v : W) : String := "#x" ++ v.toHex
def smtOp (o : Op) (a b c : String) : Option String :=
  let t := fun (x : String) => s!"(ite {x} {bv 1} {bv 0})"
  let low := fun (n : Nat) (x : String) => s!"(bvand {x} {bv (.ofNat 64 (2 ^ n - 1))})"
  let z := fun (n : Nat) (x : String) => s!"((_ zero_extend 64) {low n x})"
  let sx := fun (n : Nat) (x : String) => if n == 0 then "(_ bv0 128)" else s!"((_ sign_extend {128 - min n 64}) ((_ extract {min n 64 - 1} 0) {x}))"
  let sv := fun (n : Nat) (x : String) => if n > 64 then z 64 x else sx n x
  let lo := fun (x : String) => s!"((_ extract 63 0) {x})"
  let ovf := fun (n : Nat) (s : String) => t s!"(or (bvslt (bvadd {s} {s}) (bvneg (_ bv{2 ^ n} 128))) (bvsle (_ bv{2 ^ n} 128) (bvadd {s} {s})))"
  match o with
  | .add => s!"(bvadd {a} {b})" | .sub => s!"(bvsub {a} {b})" | .mul => s!"(bvmul {a} {b})"
  | .umulh => s!"((_ extract 127 64) (bvmul {z 64 a} {z 64 b}))" | .smulh => s!"((_ extract 127 64) (bvmul {sx 64 a} {sx 64 b}))"
  | .adc => s!"(bvadd {a} {b} {low 1 c})" | .sbb => s!"(bvsub (bvsub {a} {b}) {low 1 c})"
  | .carry n => t s!"(bvule (_ bv{2 ^ n} 128) (bvadd {z n a} {z n b} {z 1 c}))"
  | .borrow n => t s!"(bvult {z n a} (bvadd {z n b} {z 1 c}))"
  | .ovfAdd n => ovf n s!"(bvadd {sv n a} {sv n b} {z 1 c})" | .ovfSub n => ovf n s!"(bvsub (bvsub {sv n a} {sv n b}) {z 1 c})"
  | .and => s!"(bvand {a} {b})" | .or => s!"(bvor {a} {b})" | .xor => s!"(bvxor {a} {b})"
  | .tern i => some ((List.range 8).foldl (fun acc k => if !i.testBit k then acc else
      let f := fun (j : Nat) (x : String) => if k.testBit j then x else s!"(bvnot {x})"
      s!"(bvor {acc} (bvand {f 2 a} {f 1 b} {f 0 c}))") (bv 0))
  | .shl => s!"(bvshl {a} {b})" | .shr => s!"(bvlshr {a} {b})" | .sar => s!"(bvashr {a} {b})"
  | .rol => s!"(bvor (bvshl {a} {low 6 b}) (bvlshr {a} (bvsub {bv 64} {low 6 b})))"
  | .ext l n => low n s!"(bvlshr {a} {bv (.ofNat 64 l)})" | .sext n => lo (sv n a)
  | .eqz => t s!"(= {a} {bv 0})" | .ltu => t s!"(bvult {a} {b})" | .lts => t s!"(bvslt {a} {b})" | .mux => s!"(ite (= {a} {bv 0}) {c} {b})"
  | .mul52lo => low 52 (lo s!"(bvmul {z 52 a} {z 52 b})") | .mul52hi => lo s!"(bvlshr (bvmul {z 52 a} {z 52 b}) (_ bv52 128))"
  | .mul32u => lo s!"(bvmul {z 32 a} {z 32 b})" | .mul32s => lo s!"(bvmul {sx 32 a} {sx 32 b})"
  | _ => none
partial def smt (c : Ctx) (it : Item) (a : Option Access) : E → String
  | .src s => src s
  | .sym s => bv (c.sym s) | .next => bv it.next.toBitVec
  | .op o x y z => let (x, y, z) := (smt c it a x, smt c it a y, smt c it a z); (smtOp o x y z).getD s!"(|{short o}| {x} {y} {z})"
  | .sel x l => let x := smt c it a x; s!"(let ((i {x})) {l.zipIdx.foldr (fun (s, k) r => s!"(ite (= i {bv (.ofNat 64 k)}) {src s} {r})") (bv 0)})"
where src : Src → String
  | .loc l => s!"r{l}" | .c v => bv v
  | .m i => match a with
    | some a => if a.load then s!"(bvand m{i} {bv (.ofNat 64 (2 ^ (8 * min 8 (a.size - 8 * i)) - 1))})" else bv 0
    | none => bv 0
/-- placed: only states that a run can show count, where an access faults unless it lies in the page at the address "page" and jumps lead to user addresses. -/
def question (c : Ctx) (seen : Nat → Bool) (it : Item) (μ ν : Micro) (placed := false) : String :=
  let f := fun (x : Micro) => smt c it x.acc
  let addr := fun (x : Micro) => (x.acc.map fun a => smt c it none a.addr).getD (bv 0)
  let good := fun (x : Micro) => s!"(and true {" ".intercalate (x.require.map fun e => s!"(distinct {f x e} {bv 0})")} (= (bvurem {addr x} {bv (.ofNat 64 ((x.acc.map (·.align)).getD 1))}) {bv 0}))"
  let size := fun (x : Micro) => (x.acc.map (·.size)).getD 0
  let good := fun (x : Micro) => if placed && size x != 0 then s!"(and {good x} (bvule (bvsub {addr x} page) {bv (.ofNat 64 (4096 - size x))}))" else good x
  let out := fun (x : Micro) (l : Nat) => ((x.sets.reverse.lookup l).map (f x)).getD s!"r{l}"
  let locs := ((μ.sets ++ ν.sets).map (·.1)).eraseDups.filter fun l => seen l && !(μ.undef.contains l && ν.undef.contains l)
  let stored := fun (x : Micro) (k : Nat) => match x.acc with
    | some a => if a.store.isEmpty then s!"m{k}" else s!"(bvand {f x (a.store.getD k (.c 0))} {bv (.ofNat 64 (2 ^ (8 * min 8 (a.size - 8 * k)) - 1))})"
    | none => bv 0
  let nx := fun (x : Micro) => match x.next with
    | .fall => bv it.next.toBitVec | .jump t => f x t | .branch k t => s!"(ite (= {f x k} {bv 0}) {bv it.next.toBitVec} {f x t})"
  let ds := locs.map (fun l => s!"(distinct {out μ l} {out ν l})") ++ (List.range ((size μ + 7) / 8)).map (fun k => s!"(distinct {stored μ k} {stored ν k})") ++
    [s!"(distinct {nx μ} {nx ν})", if placed && size μ == 0 then "false" else s!"(distinct {addr μ} {addr ν})",
     if (size μ == size ν || placed && ν.acc.all (·.store.isEmpty)) ∧ μ.undef == ν.undef then "false" else "true"]
  let user := if placed then s!"(assert (= (bvand {nx μ} {bv (if c.a64 then 0xffff800000000003 else 0xffff800000000000)}) {bv 0}))" else ""
  s!"{user}(assert (or (distinct {good μ} {good ν}) (and {good μ} (or {" ".intercalate ds}))))"
def questions (c : Ctx) (vl : Nat) (file : String) (placed := false) : IO UInt32 := do
  let seen := fun l => if c.a64 then (16 ≤ l && l ≤ 20) || l == A64.spLoc || l == A64.ditLoc || (32 ≤ l && (l % 8 < vl / 64 || l % 8 == 7 || (l % 8 == 4 && l < 160))) else l < 21 || 24 ≤ l
  let mut ms : HashMap Nat (HashMap String Micro) := {}
  for l in ← IO.FS.lines file do
    let [a, d] := l.splitOn " => " | continue
    let i := (a.splitOn " ")[1]!.toNat!
    let it := c.items[i]!
    if !ms.contains i then ms := ms.insert i (.ofList (mutM it.μ.get!))
    let some ν := ms[i]![d]? <|> c.parse d | continue
    IO.println s!"{l}\t{question c seen it it.μ.get! ν placed}"
  return 0

/-- The solver's states for changes that no state showed, on the processor. -/
def replay (c : Ctx) (seen : ByteArray) (file : String) (exact := false) : IO UInt32 := do
  let mut n := (0, 0)
  for l in ← IO.FS.lines file do
    let [a, model] := l.splitOn "\t" | continue
    let [a, d] := a.splitOn " => " | continue
    let it := c.items[(a.splitOn " ")[2]!.toNat!]!
    let some μ := it.μ | continue
    let some ν := (mutM μ).lookup d <|> c.parse d | continue
    let fix := (model.splitOn " ").filterMap fun x => match x.splitOn "=" with | [k, v] => (k.drop 1).toString.toNat?.map (k.front, ·, unhex v) | _ => none
    let mut caught := false
    for t in [0:40] do
      let r ← record c it μ 5 t false fix exact
      let o := judge c seen it μ r true
      if let .differs why := o then IO.println s!"DIFF {it.text}: {why}"
      if judge c seen it ν r true != o then caught := true
    if !caught then IO.println s!"STILL {a} => {d}"
    n := (n.1 + 1, if caught then n.2 + 1 else n.2)
  IO.println s!"REPLAYED {n.1} caught {n.2}"
  return 0

def meaning (a64 : Bool) (vl : Nat) (look : String → P (Sym × Nat)) (t : String) : Option Micro :=
  match (do (← if a64 then A64.parseRaw t.toList vl else parseRaw true t.toList).resolve look : P Instr) with
  | .ok i => sem i
  | .error _ => none

/-- The program of the theorems, at the addresses of the map. -/
def goCtx (a64 : Bool) (text map : String) : IO Ctx := do
  let r ← readFiles [text] false a64
  let p := if text.endsWith "machine.S" then r.prog else if a64 then NistP.GoSmall.Asm.neon else if text.endsWith "avx2.S" then NistP.GoSmall.Asm.avx2 else NistP.GoSmall.Asm.ifma
  if r.prog.code != p.code ∨ r.prog.data != p.data ∨ r.prog.labels != p.labels then throw (.userError "the text is not that of the theorems' program")
  let src ← IO.FS.lines text
  let mut byLine : HashMap Nat (UInt64 × Nat × String) := {}
  let mut names : HashMap String UInt64 := {}
  for l in ← IO.FS.lines map do
    match l.splitOn "\t" with
    | ["c", n, a, k, f] => byLine := byLine.insert n.toNat! (unhex a, k.toNat!, f)
    | ["d", n, a] => names := names.insert n (unhex a)
    | _ => pure ()
  let stop := names["end"]!
  let pac := (← IO.getEnv "PAC").isSome      -- paciasp and autiasp, which the text has as nop, leave x30 to the processor
  let pl := r.lines.toArray.map fun (_, l) => byLine.getD l (stop, 0, "")
  let addr := fun (k : Nat) => (pl[k]?.map (·.1)).getD stop
  let da := (List.range p.data.length).map fun j => (r.dataLabels.find? fun x => x.2.1 == j ∧ x.2.2 == 0).map (names[·.1]!) |>.getD 0
  let items := (p.code.zip r.lines).zipIdx.toArray.map fun ((ins, _, l), k) =>
    ({ addr := addr k, next := addr (k + 1), steps := pl[k]!.2.1, μ := if pac && pl[k]!.2.2 == "pac" then some { undef := [A64.xLoc 30] } else sem ins, text := (src.getD (l - 1) "").trimAscii.toString, form := pl[k]!.2.2, line := l } : Item)
  let look := fun n => match p.labels.lookup n, r.dataLabels.lookup n with
    | some k, _ => pure (Sym.code k, 0) | _, some (j, o) => pure (Sym.data j, o) | _, _ => throw n
  return { a64, items, at' := .ofList (items.toList.zipIdx.filterMap fun (x, k) => if x.steps == 0 then none else some (x.addr, k)), labels := p.labels, data := da.zip p.data,
           sym := fun | .code k => (addr k).toBitVec | .data j => (da.getD j 0).toBitVec, parse := meaning a64 A64.anyVl look }

/-- Lines of text, each at its address; T is a code label and D a place in the page. -/
def lineCtx (a64 : Bool) (vl : Nat) (map : String) : IO Ctx := do
  let mut items := #[]
  let mut T : UInt64 := 0
  let look := fun n => if n == "T" then pure (Sym.code 0, 0) else if n == "D" then pure (Sym.data 0, 0) else throw n
  for l in ← IO.FS.lines map do
    match l.splitOn "\t" with
    | ["l", n, a, b, k, f, t] => items := items.push ({ addr := unhex a, next := unhex b, steps := k.toNat!, μ := meaning a64 vl look t, text := t, form := f, line := n.toNat! } : Item)
    | ["d", "T", a] => T := unhex a
    | _ => pure ()
  return { a64, items, at' := {}, sym := fun | .code _ => T.toBitVec | .data _ => 0x20001800, parse := meaning a64 vl look }

/-- hw TEXT|lines MAP MODE.. -- PROGRAM ARGS.. -/
def main (args : List String) : IO UInt32 := do
  let (mine, prog) := args.span (· != "--")
  let a64 := ((← IO.getEnv "A64").map (· == "1")).getD (System.Platform.target.startsWith "aarch64")
  let text :: map :: mode := mine | return 2
  let c ← if text.startsWith "lines" then lineCtx a64 (text.drop 5).toString.toNat?.get! map else goCtx a64 text map
  if let ["questions", vl, f] := mode then return ← questions c vl.toNat! f
  if let ["placed", vl, f] := mode then return ← questions c vl.toNat! f true
  let seen ← hwStart prog.tail.toArray
  if mode.head? != some "real" then
    hwMap PAGE 4096
    for k in [0:5] do hwMap (slot k) (slotSize k)
    for (a, d) in c.data do      -- constants have to be there; variables are filled
      let want := (words (d.words.map u64)).extract 0 d.size
      let have' ← hwRead a d.size.toUInt64 false
      if have'.toList != want.toList then
        if have'.toList.any (· != 0) then IO.println s!"DIFF data at {hex a}" else hwWrite a want
    if a64 then      -- the bits of FPCR and FPSR that this core keeps
      let some it := c.items.find? (·.text.startsWith "mov x") | throw (.userError "no move")
      let pre ← hwGen 1 0 false .empty PAGE 0
      let post ← hwStep (set (set pre 20 0xffffffff) A64.fpsrLoc.toUSize 0xffffffff) it.addr 1 false
      IO.println s!"KEPT fpcr {hex (g post 20)} fpsr {hex (g post A64.fpsrLoc)}"
      hwMasks (g post 20) (g post A64.fpsrLoc)
  let n := fun (s : String) => s.toNat!
  match mode with
  | ["each", a, s, p, q] => each c seen (n a) (n s) (n p) (n q) none false false
  | ["tagged", a, s, p, q] => each c seen (n a) (n s) (n p) (n q) none false true
  | ["text", a, s, p, q, f] => each c seen (n a) (n s) (n p) (n q) (some f) false false
  | ["micro", a, s, p, q] => each c seen (n a) (n s) (n p) (n q) none true false
  | ["replay", f] => replay c seen f
  | ["exact", f] => replay c seen f true
  | ["sweep"] => sweep c seen
  | ["whole", a, s] => whole c seen (n a) (n s) ""
  | ["whole", a, s, u] => whole c seen (n a) (n s) u
  | ["native", a, s] => whole c seen (n a) (n s) "" true
  | ["native", a, s, u] => whole c seen (n a) (n s) u true
  | ["seeded", a, s] => wholeSeeded c seen (n a) (n s)
  | ["stores", a, s] => stores c seen (n a) (n s)
  | ["real", e, b] => real c seen (n e) (n b)
  | ["rows", a, s] => rows c seen (n a) (n s)
  | _ => return 2
