import NistP.Machine.Strict.Check
import NistP.Machine.Strict.Order
import Isa.Text
/-! strictx JOBS FILE.. : runs the checker of `Strict` on functions.  Each line of JOBS: NAME STACK ALIAS CLEARS MX M ARG..
(ALIAS, CLEARS 0 or 1; MX a number or -; M the modulus of the stack pointer; ARG in:N or out:N).  Not trusted. -/
open Isa Isa.Core Isa.X86 Isa.Strict

def vs (v : V) : String :=
  match v with
  | .c w => s!"c{w.toNat}" | .p b o => s!"p({(repr b).pretty}+{o.toInt})" | .same => "same" | .junk => "junk"

def why (C : Cfg) (lines : Array (Nat × Nat)) (files : Array String) (S : St) : String :=
  let loc := match lines[S.pc]? with | some (f, l) => s!"{(files.getD f "?").splitOn "/" |>.getLast!}:{l}" | none => "?"
  match C.code[S.pc]?, C.sems[S.pc]?, S.sp with
  | some i, some (some μ), some sp =>
    let ins := (repr i.mn).pretty ++ " " ++ ((i.ops.map fun o => (repr o).pretty).toString)
    let head := s!"{loc} pc {S.pc} t {S.t} sp {sp} low {S.low} {ins}"
    let ld := match access C S sp i μ.acc with | some r => some r.1 | none => none
    let addr := μ.acc.map fun x => s!"addr {vs (evalV C S.pc S.regs #[] x.addr)} size {x.size} load {x.load} store {x.store.length}"
    match ld with
    | none => s!"ACCESS {head} {addr}"
    | some ld =>
      let ev := evalV C S.pc S.regs ld
      let bad := (μ.leaks ++ μ.require).filter (fun e => (ev e).isJunk)
      if !bad.isEmpty then s!"JUNKLEAK {head} {addr}" else
      match nextV C S ld i μ.next with
      | none => s!"NEXT {head} regs {(List.range 16).map fun l => vs (getReg S.regs l)} " ++ (match μ.next with | .jump t => vs (ev t) | .branch c t => vs (ev c) ++ " " ++ vs (ev t) | .fall => "fall")
      | some _ => s!"OTHER {head} {addr}"
  | some i, _, some _ => s!"NOMEANING {loc} pc {S.pc} {(repr i).pretty 200}"
  | _, _, none => s!"SP {loc} pc {S.pc} sp {vs (getReg S.regs Isa.rsp)}"
  | _, _, _ => s!"PC pc {S.pc}"

def baseNum : Base → Nat
  | .stk => 1 | .arg i => 10 + i | .dat j => 100 + j | .code i => 1000000 + i | .ret => 2


/-! ## Provenance, for the classification of marked loads -/

inductive Kind where
  | pub | bit | inp | sel | prod
  deriving DecidableEq, Repr, Inhabited, Hashable

structure Tag where
  k : Kind
  hi : Nat      -- an upper bound on the bit length
  gen : Nat     -- the latest step at which a product that it depends on was made
  src : Nat := 0  -- the instruction that made it a selection
  deriving DecidableEq, Repr, Inhabited

def Tag.pub (hi : Nat := 64) : Tag := ⟨.pub, hi, 0, 0⟩

structure TS where
  regs : Array Tag
  stk : Array Tag      -- per byte
  last : Std.HashMap Nat Nat := {}   -- pc of a marked load: step of its last execution
  seen : Std.HashMap (Nat × Kind × Nat × Bool) Nat := {}   -- pc, kind, hi, fresh: count
  selsrc : Std.HashMap (Nat × Nat) Nat := {}   -- marked load, instruction that selected: count
  stores : Array (Nat × Bool) := #[]   -- the last stores: step, secret
  hazard : Std.HashMap Nat (Nat × Nat × Nat × Bool) := {}   -- pc of a plain load of a public word: times, times after a secret store among the last 64 stores, least distance in steps, pointer

def Kind.data (k : Kind) : Bool := k != .pub

def joinK : Kind → Kind → Kind
  | .prod, _ | _, .prod => .prod
  | .inp, _ | _, .inp => .inp
  | .sel, _ | _, .sel => .sel
  | .bit, _ | _, .bit => .bit
  | _, _ => .pub

def isMul : Op → Bool
  | .mul | .umulh | .smulh | .mul52lo | .mul52hi | .mul32u | .mul32s => true
  | _ => false

def isFlagOp : Op → Bool
  | .carry _ | .borrow _ | .ovfAdd _ | .ovfSub _ | .eqz | .ltu | .lts => true
  | _ => false

def bitLen (w : W) : Nat := if w.toNat = 0 then 0 else w.toNat.log2 + 1

def mkT (k : Kind) (hi gen : Nat) : Tag := { k, hi, gen }

def tagOp0 (t : Nat) (o : Op) (a b c : Tag) (va vb vc : V) : Tag :=
  let data := [a, b, c].filter (·.k.data)
  let gen := data.foldl (fun m x => max m x.gen) 0
  let k := data.foldl (fun m x => joinK m x.k) .pub
  if data.isEmpty then
    match va, vb, vc with
    | .c x, .c y, .c z => Tag.pub (bitLen (o.eval x y z))
    | _, _, _ => Tag.pub
  else if isFlagOp o then (mkT (.bit) (1) (gen))
  else match o with
  | .mul | .umulh | .smulh | .mul52lo | .mul52hi | .mul32u | .mul32s =>
    if a.k.data && b.k.data then
      let hi := match o with | .umulh => a.hi + b.hi - 64 | .mul52hi => min a.hi 52 + min b.hi 52 - 52 | .mul52lo => 52 | _ => min 64 (a.hi + b.hi)
      (mkT (.prod) (hi) (t))
    else let x := if a.k.data then a else b; (mkT (x.k) (min 64 (a.hi + b.hi)) (x.gen))
  | .and =>
    if a.k.data && b.k.data then (mkT (if a.k = .prod && b.k = .prod then .prod else .sel) (min a.hi b.hi) (gen))
    else (mkT (k) (min a.hi b.hi) (gen))
  | .or | .xor | .tern _ => if [a, b, c].all (fun x => x.k.data → x.k = .prod) then (mkT (.prod) (max a.hi (max b.hi c.hi)) (gen)) else (mkT (k) (max a.hi (max b.hi c.hi)) (gen))
  | .add | .sub | .adc | .sbb => (mkT (k) (min 64 (max a.hi b.hi + 1)) (gen))
  | .shl => match vb with | .c s => (mkT (a.k) (min 64 (a.hi + s.toNat)) (a.gen)) | _ => (mkT (.sel) (64) (gen))
  | .shr => match vb with | .c s => (mkT (a.k) (a.hi - s.toNat) (a.gen)) | _ => (mkT (.sel) (64) (gen))
  | .sar => match vb with | .c _ => (mkT (a.k) (64) (a.gen)) | _ => (mkT (.sel) (64) (gen))
  | .rol => match vb with | .c _ => (mkT (a.k) (64) (a.gen)) | _ => (mkT (.sel) (64) (gen))
  | .ext lo len => (mkT (a.k) (min len (a.hi - lo)) (a.gen))
  | .sext _ => (mkT (a.k) (64) (a.gen))
  | .mux => (mkT (.sel) (max b.hi c.hi) (gen))
  | _ => (mkT (k) (64) (gen))

def tagOp (pc t : Nat) (o : Op) (a b c : Tag) (va vb vc : V) : Tag := Id.run do
  let r := tagOp0 t o a b c va vb vc
  if r.k = .sel && !(a.k = .sel || b.k = .sel || c.k = .sel) then return { r with src := pc }
  let s := if a.k = .sel then a.src else if b.k = .sel then b.src else c.src
  return { r with src := if r.k = .sel then s else 0 }

def tagSrc (T : TS) (ld : Array Tag) : Src → Tag
  | .loc l => T.regs.getD l (Tag.pub)
  | .m i => ld.getD i (Tag.pub)
  | .c v => Tag.pub (bitLen v)

partial def tagE (C : Cfg) (i t : Nat) (regs ldv : Array V) (T : TS) (ld : Array Tag) : E → Tag
  | .src s => tagSrc T ld s
  | .sym _ | .next => Tag.pub
  | .op o a b c =>
    if Sym.cancels o && Sym.sameE a b then Tag.pub 1 else
    match o, evalV C i regs ldv a with
    | .mux, .c v => if v = 0 then tagE C i t regs ldv T ld c else tagE C i t regs ldv T ld b
    | _, va => tagOp i t o (tagE C i t regs ldv T ld a) (tagE C i t regs ldv T ld b) (tagE C i t regs ldv T ld c) va (evalV C i regs ldv b) (evalV C i regs ldv c)
  | .sel x alts =>
    match evalV C i regs ldv x with
    | .c v => tagSrc T ld (alts.getD v.toNat (.c 0))
    | _ => { k := .sel, hi := 64, gen := 0, src := i }

def wordTag (ts : List Tag) : Tag :=
  match ts with
  | [] => Tag.pub
  | t :: r => if r.all (· == t) then { t with hi := min t.hi (8 * ts.length) } else
      ⟨(ts.foldl (fun m x => joinK m x.k) .pub), 8 * ts.length, ts.foldl (fun m x => max m x.gen) 0, (ts.find? (·.k = .sel)).elim 0 (·.src)⟩

def tagStep (C : Cfg) (S : St) (T0 : TS) : TS := Id.run do
  let mut T := T0
  let some i := C.code[S.pc]? | return T
  let some (some μ) := C.sems[S.pc]? | return T
  let some sp := S.sp | return T
  let some (ldv, _, _, _, _) := access C S sp i μ.acc | return T
  let mut ld : Array Tag := #[]
  let mut stk := T.stk
  if let some x := μ.acc then
    match evalV C S.pc S.regs #[] x.addr with
    | .p .stk o =>
      if x.load then
        ld := ((List.range ((x.size + 7) / 8)).map fun k => wordTag ((List.range (min 8 (x.size - 8 * k))).map fun j => stk.getD (o.toNat + 8 * k + j) Tag.pub)).toArray
    | .p (.arg _) _ => if x.load then ld := Array.replicate ((x.size + 7) / 8) (mkT .inp 64 0)
    | _ => if x.load then ld := ldv.map fun v => match v with | .c w => Tag.pub (bitLen w) | _ => Tag.pub
  let ev := tagE C S.pc S.t S.regs ldv T ld
  let mut seen := T.seen
  let mut last := T.last
  if i.plainLoad && !i.forPublic then
    let v := ldv.getD 0 .same
    let tg := ld.getD 0 Tag.pub
    if tg.k = .pub then
      let near := T.stores.toList.filter (·.2)
      let dist := near.foldl (fun m s => min m (S.t - s.1)) 1000000000
      let (a, b, c, _) := T.hazard.getD S.pc (0, 0, 1000000000, false)
      let ptr := match v with | .p _ _ => true | _ => false
      T := { T with hazard := T.hazard.insert S.pc (a + 1, b + (if near.isEmpty then 0 else 1), min c dist, ptr) }
  if i.plainLoad && i.forPublic then
    let tg := ld.getD 0 Tag.pub
    let prev := last.getD S.pc 0
    let key := (S.pc, tg.k, tg.hi, decide (tg.k = .prod ∧ tg.gen ≥ prev))
    seen := seen.insert key (seen.getD key 0 + 1)
    if tg.k = .sel then
      T := { T with selsrc := T.selsrc.insert (S.pc, tg.src) (T.selsrc.getD (S.pc, tg.src) 0 + 1) }
    last := last.insert S.pc S.t
  if let some x := μ.acc then
    if !x.store.isEmpty then
      let secret := x.store.any fun e => (ev e).k.data
      T := { T with stores := (if T.stores.size ≥ 64 then T.stores.extract 1 64 else T.stores).push (S.t, secret) }
      match evalV C S.pc S.regs #[] x.addr with
      | .p .stk o =>
        let ws := x.store.map ev
        for j in List.range x.size do
          let w := ws.getD (j / 8) Tag.pub
          stk := stk.set! (o.toNat + j) w
      | _ => pure ()
  let mut regs := T.regs
  for (l, e) in μ.sets do
    if l < regs.size then regs := regs.set! l (ev e)
  for l in μ.undef do
    if l < regs.size then regs := regs.set! l Tag.pub
  return { T with regs, stk, seen, last }

/-- For the rule on loaded words in addresses (STRICT_LOADS): the general registers that a load filled since the last lfence,
with the load that did, and the accesses whose address uses one. -/
def srcGprs : Src → List Loc × Bool
  | .loc l => ([l], false)
  | .m _ => ([], true)
  | .c _ => ([], false)

partial def eUse : E → List Loc × Bool
  | .src s => srcGprs s
  | .sym _ => ([], false)
  | .next => ([], false)
  | .op _ a b c => let (x, p) := eUse a; let (y, q) := eUse b; let (z, r) := eUse c; (x ++ y ++ z, p || q || r)
  | .sel i alts => alts.foldl (fun (acc, q) s => let (y, r) := srcGprs s; (acc ++ y, q || r)) (eUse i)

structure LA where
  bits : Array (Option (List Nat)) := Array.replicate Loc.count none   -- the chain from the load, newest last
  viol : Std.HashMap (Nat × Nat) Nat := {}      -- access, load: count
  chains : Std.HashMap (Nat × Nat) (List Nat) := {}

def laStep (C : Cfg) (lf : Std.HashSet Nat) (S : St) (L0 : LA) : LA := Id.run do
  let mut L := L0
  let some i := C.code[S.pc]? | return L
  let some (some μ) := C.sems[S.pc]? | return L
  if lf.contains S.pc then return { L with bits := Array.replicate Loc.count none }
  if let some x := μ.acc then
    if 0 < x.size then
      for r in (eUse x.addr).1 do
        if let some ch := L.bits.getD r none then
          let o := ch.headD 0
          L := { L with viol := L.viol.insert (S.pc, o) (L.viol.getD (S.pc, o) 0 + 1), chains := L.chains.insert (S.pc, o) ch }
  let loads := match μ.acc with | some x => x.load | none => false
  let mut bits := L.bits
  for (l, e) in μ.sets do
    if l < Loc.count then
      let (rs, ld) := eUse e
      bits := bits.set! l (if i.zeroIdiom then none else if ld && loads && (l < 20 || (24 ≤ l && l < 32)) then some [S.pc] else (rs.foldl (fun m r => m.orElse fun _ => L.bits.getD r none) none).map fun ch => if ch.getLast? == some S.pc then ch else (ch ++ [S.pc]).take 24)
  for l in μ.undef do
    if l < Loc.count then bits := bits.set! l none
  return { L with bits }

partial def eMentions (l : Loc) : E → Bool
  | .src (.loc l') => l == l'
  | .src _ => false
  | .sym _ => false
  | .next => false
  | .op _ a b c => eMentions l a || eMentions l b || eMentions l c
  | .sel i alts => eMentions l i || alts.any (· == .loc l)

/-- For the order of the fences around MXCSR (STRICT_FENCE): whether an lfence came after the last ldmxcsr, and whether an
instruction whose leak depends on MXCSR ran since the last lfence. -/
structure FN where
  fenced : Bool := true
  used : Option Nat := none
  bad : Std.HashMap (Nat × String) Nat := {}

def fnStep (C : Cfg) (lf : Std.HashSet Nat) (S : St) (F0 : FN) : FN := Id.run do
  let mut F := F0
  let some i := C.code[S.pc]? | return F
  let some (some μ) := C.sems[S.pc]? | return F
  if lf.contains S.pc then return { F with fenced := true, used := none }
  if μ.sets.any (·.1 == Loc.mxcsr) || μ.undef.contains Loc.mxcsr then
    if let some u := F.used then
      F := { F with bad := F.bad.insert (u, "no lfence between this instruction and the next ldmxcsr") (F.bad.getD (u, "no lfence between this instruction and the next ldmxcsr") 0 + 1) }
    return { F with fenced := false, used := none }
  if μ.leaks.any (eMentions Loc.mxcsr) then
    if !F.fenced then
      F := { F with bad := F.bad.insert (S.pc, "runs before an lfence after the last ldmxcsr") (F.bad.getD (S.pc, "runs before an lfence after the last ldmxcsr") 0 + 1) }
    F := { F with used := some S.pc }
  return F

structure Extra where
  tags : Option TS := none
  ev : Option (Array String) := none
  la : Option LA := none
  lf : Std.HashSet Nat := {}
  fn : Option FN := none

partial def go (C : Cfg) (W : St → String) (S : St) (h : UInt64) (n : Nat) (X : Extra) : Except String (St × UInt64 × Extra) :=
  if S.done then .ok (S, h, X) else
  if n = 0 then .error "fuel" else
  let (h, evl) := match C.sems[S.pc]? with
    | some (some μ) => match μ.acc with
      | some x => match evalV C S.pc S.regs #[] x.addr with
        | .p b o => (mixHash (mixHash h (hash (S.pc, baseNum b))) (hash (o.toNat, x.size, x.store.isEmpty)),
            s!"{S.pc} {match b with | .stk => "S" | .arg i => s!"A{i}" | .dat j => s!"D{j}" | .code _ => "C" | .ret => "R"} {o.toNat} {x.size} {if x.store.isEmpty then 0 else 1}")
        | _ => (mixHash h (hash S.pc), s!"{S.pc} ?")
      | none => (mixHash h (hash S.pc), s!"{S.pc}")
    | _ => (h, s!"{S.pc}")
  let X := { X with tags := X.tags.map (tagStep C S), ev := X.ev.map (·.push evl), la := X.la.map (laStep C X.lf S), fn := X.fn.map (fnStep C X.lf S) }
  match step C S with
  | some S' => go C W S' h (n - 1) X
  | none => .error (W S)

/-- The largest alignment of the stack pointer by an and. -/
def maxAlign (p : Program) : Nat :=
  p.code.foldl (fun m i => match i.mn, i.ops with
    | .s .and, [.r 4 64, .imm v] => max m (2 ^ 64 - v.toNat)
    | _, _ => m) 16

def main (args : List String) : IO UInt32 := do
  let jobs :: files := args | IO.eprintln "strictx JOBS FILE.."; return 2
  let P ← Isa.Core.readFiles files
  if let some d := (← IO.getEnv "STRICT_EV") then
    IO.FS.writeFile s!"{d}/pcmap" (String.intercalate "\n" (P.lines.zipIdx.map fun ((f, l), i) => s!"{i} {files.getD f "?"} {l}") ++ "\n")
    IO.FS.writeFile s!"{d}/datalabels" (String.intercalate "\n" (P.dataLabels.map fun (n, j, o) => s!"{n} {j} {o}") ++ "\n")
  let p := P.prog
  let mut bad := 0
  -- the instructions that are lfence, from the text
  let texts ← files.mapM fun (f : String) => do return ((← IO.FS.readFile ⟨f⟩).splitOn "\n").toArray
  let lf : Std.HashSet Nat := (P.lines.zipIdx.filter fun ((f, l), _) =>
    (((texts.getD f #[]).getD (l - 1) "").dropWhile Char.isWhitespace).startsWith "lfence").foldl (fun s (_, i) => s.insert i) {}
  let loadsMode := (← IO.getEnv "STRICT_LOADS").isSome
  let fenceMode := (← IO.getEnv "STRICT_FENCE").isSome
  for line in (← IO.FS.readFile jobs).splitOn "\n" do
    let w := (line.splitOn " ").filter (· ≠ "")
    let name :: stack :: al :: cl :: mx :: m :: rest := w | continue
    let some entry := p.labels.lookup name | IO.println s!"{name}: no label"; bad := bad + 1; continue
    let argsL := rest.map fun a => match a.splitOn ":" with
      | [k, n] => (⟨n.toNat!, k == "out"⟩ : Arg)
      | _ => ⟨0, false⟩
    let g : Sig := { entry, args := argsL, stack := stack.toNat!, «alias» := al == "1", clears := cl == "1",
                     mx := if mx == "-" then none else some (BitVec.ofNat 64 mx.toNat!) }
    let m := match (← IO.getEnv "STRICT_M") with | some v => v.toNat! | none => max m.toNat! (maxAlign p)
    let only := (← IO.getEnv "STRICT_R").map String.toNat!
    let one := (← IO.getEnv "STRICT_ONE").isSome
    for k in List.range (if one then 1 else m / 16) do
      if only.isSome && only != some (16 * k + 8) then continue
      let r := 16 * k + 8
      let C := Cfg.of p g m ((r + m - g.stack % m) % m)
      let t0 ← IO.monoMsNow
      let tags := (← IO.getEnv "STRICT_TAGS").isSome && k == 0
      let evd ← IO.getEnv "STRICT_EV"
      let X : Extra := { tags := if tags then some { regs := Array.replicate Loc.count Tag.pub, stk := Array.replicate (g.stack + 8) Tag.pub } else none,
                         ev := evd.map fun _ => #[], la := if loadsMode && k == 0 then some {} else none, lf, fn := if fenceMode && k == 0 then some {} else none }
      match go C (why C P.lines.toArray files.toArray) (C.start g.entry) 0 100000000 X with
      | .ok (S, h, X) =>
        if let some d := evd then
          IO.FS.writeFile s!"{d}/{name}.r{r}.ev" (String.intercalate "\n" X.ev.get!.toList ++ "\n")
        if let some T := X.tags then
          for ((pc, kd, hi, fresh), cnt) in T.seen.toList do
            let loc := match P.lines[pc]? with | some (f, l) => s!"{(files.getD f "?").splitOn "/" |>.getLast!}:{l}" | none => "?"
            IO.println s!"TAG {name} {loc} pc {pc} {(repr kd).pretty} hi {hi} fresh {fresh} n {cnt}"
          for ((pc, src), cnt) in T.selsrc.toList do
            let loc := fun q => match P.lines[q]? with | some (f, l) => s!"{(files.getD f "?").splitOn "/" |>.getLast!}:{l}" | none => "?"
            IO.println s!"SELSRC {name} {loc pc} from {loc src} n {cnt}"
          for (pc, (a, b, dist, ptr)) in T.hazard.toList do
            let loc := match P.lines[pc]? with | some (f, l) => s!"{(files.getD f "?").splitOn "/" |>.getLast!}:{l}" | none => "?"
            IO.println s!"PUBLOAD {name} {loc} pc {pc} n {a} near {b} dist {dist} ptr {ptr}"
        if let some L := X.la then
          let loc := fun q => match P.lines[q]? with | some (f, l) => s!"{(files.getD f "?").splitOn "/" |>.getLast!}:{l}" | none => "?"
          let total := L.viol.fold (fun s _ n => s + n) 0
          let origins := (L.viol.toList.map (·.1.2)).eraseDups
          IO.println s!"LOADADDR {name} loads {origins.length} sites {L.viol.size} times {total}"
          for ((pc, o), cnt) in L.viol.toList do
            let ch := (L.chains.getD (pc, o) []).map loc
            IO.println s!"LOADADDR {name} {loc pc} from {loc o} n {cnt} via {String.intercalate " " ch}"
        if let some F := X.fn then
          let loc := fun q => match P.lines[q]? with | some (f, l) => s!"{(files.getD f "?").splitOn "/" |>.getLast!}:{l}" | none => "?"
          IO.println s!"FENCE {name} sites {F.bad.size} times {F.bad.fold (fun s _ n => s + n) 0}{if F.used.isSome then " (ends with an unfenced use)" else ""}"
          for ((pc, what), cnt) in F.bad.toList do
            IO.println s!"FENCE {name} {loc pc} {what} n {cnt}"
        let t1 ← IO.monoMsNow
        let fin := S.final C
        if !fin then bad := bad + 1
        let junkRegs := (List.range S.regs.size).filter fun l => (S.regs.getD l .same).isJunk
        let junkStk := (List.range S.stk.size).filter fun o => S.stk.getD o .same == .junk
        IO.println s!"{name} r{r}: {if fin then "ok" else "FINAL"} steps {S.t} trace {h} {t1 - t0} ms wide {S.wide} flags {S.flags} calls {S.calls} junkregs {junkRegs.take 8} junkstk {junkStk.length}"
      | .error e =>
        bad := bad + 1
        IO.println s!"{name} r{r}: REFUSED {e}"
  return if bad = 0 then 0 else 1
