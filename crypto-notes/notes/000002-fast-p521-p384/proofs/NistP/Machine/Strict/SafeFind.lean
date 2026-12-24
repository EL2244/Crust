import NistP.Machine.Strict.SafeCheck
import NistP.Machine.Safe.Jobs
/-!
# Certificates for the safety checker on the watched machine

The nodes come from `Safe/Explore.lean`; they are weakened until they hold where others write, and marked.  Nothing here is trusted.
-/
namespace Isa.Safe.Watched
open Isa.Core X86 Sym

def big : Nat := 2 ^ 32

structure Seen where
  lo : Nat := big
  hi : Nat := 0
  need : Nat := big
  lowOut : Nat := 0
  wide : Nat := 0

def Seen.ask (s : Seen) (T : XS) (b : Nat) : Seen := if T.low > b then { s with need := min s.need b } else s

def record (X : XC) (T : XS) (s : Seen) : Except String Seen := do
  let .code i := T.S.rip | throw "not at code"
  let some l := T.calls | throw s!"a step after the last return at {where_ X.g.p i}"
  let us := (X.sums.get i).getD []
  match us.find? fun e => e.1.c.entry = i && (applyX X e.1 e.2 l T).isSome with
  | some (u, B) =>
    let μ := mapOf X.g u T.S
    let d0 := ((μ.get X.g.nD B.b0).map (·.2)).getD 0
    let s := { s with lo := min s.lo (d0 + B.spLo), hi := max s.hi (d0 + B.spHi) }
    let s := s.ask T (d0 + B.lowIn)
    pure (u.c.regions.foldl (fun s r => if r.base == B.b0 then s else match μ.get X.g.nD r.base with
      | some (b, d) => if b == X.A.b0 then s.ask T (d + r.lo + pageSize) else s
      | none => s) s)
  | none =>
    if us.any fun e => e.1.c.entry = i && (applySum X.g e.1 T.S).isSome then throw s!"the contract at {where_ X.g.p i} does not apply"
    let some f := spOf X.A.b0 T.S | throw s!"rsp is not known at {where_ X.g.p i}"
    let s := { s with lo := min s.lo f.lo, hi := max s.hi f.hi }
    let s := s.ask T (f.lo + pageSize)
    match X.g.code.get i, (X.g.sems.get i).bind (·.get) with
    | some ins, some μ => match accX X i ins T f.hi μ.acc with
      | some (need, _) => pure (s.ask T need)
      | none => throw s!"address unknown or below the red zone at {where_ X.g.p i}"
    | _, _ => throw s!"no meaning at {where_ X.g.p i}"

partial def trace (X : XC) (n : Nat) (T : XS) (s : Seen) : Except String (List XS × Seen) := do
  if n == 0 then return ([T], s)
  let s ← record X T s
  match stepX X T with
  | some [T'] => trace X (n - 1) T' s
  | some l => if n == 1 || l.isEmpty then pure (l, s) else throw s!"two ways at {where_ X.g.p ((pcOf T.S).getD 0)}"
  | none => throw s!"refused at {where_ X.g.p ((pcOf T.S).getD 0)} calls {T.calls} regs {(List.range 16).map fun l => showAV T.S (T.S.reg l)}"

/-- The part of the node that holds of the state. -/
partial def weaken (rs : List Region) (nIn : Nat) (t : Node) (S : St) : Node :=
  let σ := t.bind nIn S
  let t' := { t with regs := t.regs.filter fun e => matchAV rs nIn σ S.N e.2 (norm S.N (S.reg e.1)),
                     cells := t.cells.filter fun e => matchAV rs nIn σ S.N e.2.2 (soft S.N ((S.cell e.1 e.2.1).getD .top)),
                     facts := t.facts.filter (factOk nIn σ S.N) }
  if size t' == size t then t else weaken rs nIn t' S
where size (t : Node) := t.regs.length + t.cells.length + t.facts.length

def lineOf (b0 : Nat) (n : Node) : Nat := n.cells.foldl (fun m e => if e.1 == b0 then min m (8 * e.2.1) else m) big

/-- The nodes of one case. -/
partial def markNodes (t : Cfg) (x : XJob) (s0 : Seen) : Except String (List Node × List Mark × Seen) := do
  let X := { x.cfg t with slack := 2 ^ 40 }
  let j := x.j
  let A := x.A
  let mut nodes := j.nodes.toArray.map fun n => { n with cells := n.cells.filter fun e => e.1 == A.b0 || A.keep.contains e.1 }
  let mut marks : Array (Option Mark) := Array.replicate nodes.size none
  marks := marks.set! 0 (some ⟨0, big, [], 1⟩)
  let mut queue : Std.TreeSet Nat := Std.TreeSet.empty.insert 0
  let mut s := s0
  let mut budget := 40 * nodes.size + 100
  while !queue.isEmpty do
    budget := budget - 1
    if budget == 0 then throw "no fixed point"
    let i := queue.min!
    queue := queue.erase i
    let n := nodes[i]!
    let m := { marks[i]!.get! with line := lineOf A.b0 n }
    let (l, s') ← trace X n.steps (start n m) s
    s := s'
    for T in l.flatMap (splitX n.split) do
      if exitOk j T.S then
        if T.calls != (if A.pops.isSome then none else some []) then throw s!"open calls {T.calls} at the exit"
        s := { s with lowOut := max s.lowOut T.low, wide := max s.wide T.wide }
        continue
      let some cs := T.calls | throw s!"returned, but not as the contract says, from {where_ t.p n.pc}"
      let fits := n.succ.filter fun k => T.S.rip == .code nodes[k]!.pc && (marks[k]!.all (·.calls == cs))
      let one (k : Nat) (u : Node) := edgeOk X.g.rs ((Trie.nil : Trie Node).set k u) j.nIn i n T.S k
      let k ← match fits.find? fun k => one k nodes[k]! with
        | some k => pure k
        | none =>
          let ws := (fits.map fun k => (k, weaken X.g.rs j.nIn nodes[k]! T.S)).filter fun (k, u) => one k u
          let weight (u : Node) := 100000 * (u.regs.length + u.facts.length) + u.cells.length
          let lost (e : Nat × Node) := weight nodes[e.1]! - weight e.2
          match ws with
          | [] => throw s!"no edge from {where_ t.p n.pc} to {where_ t.p ((pcOf T.S).getD 0)}"
          | w :: r =>
            let (k, u) := r.foldl (fun b e => if lost e < lost b then e else b) w
            nodes := nodes.set! k u
            queue := queue.insert k
            pure k
      match marks[k]! with
      | none => marks := marks.set! k (some ⟨0, T.low, cs, T.wide⟩); queue := queue.insert k
      | some o =>
        if T.low > o.low || T.wide > o.wide then
          marks := marks.set! k (some { o with low := max o.low T.low, wide := max o.wide T.wide }); queue := queue.insert k
  -- nodes that are not reached keep no way out
  let out := (nodes.zip marks).map fun (n, m) => match m with
    | some m => (n, { m with line := lineOf A.b0 n })
    | none => (n, (⟨0, 0, [0], 0⟩ : Mark))
  if marks.any (·.isNone) then throw "a node is not reached"
  pure (out.toList.map (·.1), out.toList.map (·.2), s)

def annotateWith (t : Cfg) (j : Job) (uses : List (Sum × Ann)) (b0 : Nat) (keep : List Nat) : Except String XJob := do
  let pops := match j.u.c.exit with | .inp k => some k | _ => none
  let A : Ann := { b0, spLo := 0, spHi := big, lowIn := big, lowOut := big, keep, wide := 2, pops }
  let x : XJob := { j, A, uses, marks := [] }
  let fin (s : Seen) : Ann := { A with spLo := s.lo, spHi := s.hi, lowIn := s.need, lowOut := min s.lowOut s.need, wide := s.wide }
  let cap (s : Seen) (l : List Mark) := l.map fun m => { m with low := min m.low s.need }
  if j.finer == 0 then
    let (n, m, s) ← markNodes t x {}
    pure { x with j := { j with nodes := n }, marks := cap s m, A := fin s }
  else
    let (b, m, r) := j.u.c.aligns.head!
    let mut s : Seen := {}
    let mut cs := #[]
    for (nodes, i) in j.cases.zipIdx do
      let (n, k, s') ← markNodes t (x.case (b, j.finer, m * i + r) (nodes, [])) s
      s := s'
      cs := cs.push (n, k)
    pure { x with j := { j with cases := cs.toList.map (·.1) }, cases := cs.toList.map fun c => cap s c.2, A := fin s }

/-- As few bases as will do are kept from others. -/
def annotate (t : Cfg) (j : Job) (done : List (Sum × Ann)) : Except String XJob := do
  let some (.ptr b0 _) := j.u.c.pre.lookup (.reg 4) | throw "rsp is not a pointer"
  let uses ← j.sums.mapM fun u => match done.find? (·.1 == u) with | some e => pure e | none => throw "a contract is missing"
  let all := ((j.u.c.regions.map (·.base)).filter (· != b0)).eraseDups
  match annotateWith t j uses b0 [] with
  | .ok x => pure x
  | .error _ =>
    let mut best ← annotateWith t j uses b0 all
    for b in all do
      if best.A.keep.length > 1 then
        if let .ok x := annotateWith t j uses b0 (best.A.keep.erase b) then best := x
    pure best

/-- Pieces that do not name the stack pointer get it as a pointer; results need no names. -/
def withRsp (text : String) : String :=
  String.intercalate "\n" <| (blocks text).flatMap fun (head, ls) =>
    let ls := ls.filter (· != ["outs"])
    let ls := if head[1]! == "seg" && !ls.any (·.take 2 == ["ptr", "rsp"]) then
      ls.takeWhile (fun l => l.head! == "stop" || l.head! == "ptr") ++ [["ptr", "rsp"]] ++ ls.dropWhile fun l => l.head! == "stop" || l.head! == "ptr" else ls
    [String.intercalate " " (head[1]! :: head[0]! :: head.drop 2)] ++ ls.map (String.intercalate " ") ++ ["end"]

/-- The wrapper around the job `NAME_body`. -/
def findTop (t : Cfg) (jobs : List (String × Job)) (name : String) (args : List Arg) (stack : Nat) : Except String Job := do
  let p := t.p
  let some body := jobs.lookup (name ++ "_body") | throw s!"no job for {name}"
  let some entry := p.labels.lookup name | throw s!"no label {name}"
  let u := topSum { entry, args, stack, «alias» := false, clears := false } p.data.length
  let finer := ((p.code.drop entry).takeWhile fun i => i.mn != .s .call && i.mn != .s .ret).foldl (fun m i => match i.mn, i.ops with
    | .s .and, [.r 4 64, .imm v] => max m (-v).toNat
    | _, _ => m) 0
  if finer ≤ 16 then explore t u [body.u] {} else
  let j : Job := { u, sums := [body.u], nodes := [], finer }
  let (b, m, r) := u.c.aligns.head!
  let cases ← (List.range (finer / m)).mapM fun i => (·.nodes) <$> explore t (j.case (b, finer, m * i + r) []).u [body.u] {}
  pure { j with cases }

def findAll (p : Program) (text : String) (entries : List (String × List Arg × Nat × Bool)) : Except String (List XJob) := do
  let t := tables p
  let jobs ← findJobs { prog := p, dataLabels := [], notes := [], lines := [] } (withRsp text)
  let tops ← entries.mapM fun e => do pure (e.1, ← (findTop t jobs e.1 e.2.1 e.2.2.1).mapError (s!"{e.1}: " ++ ·))
  let xs ← (jobs ++ tops).foldlM (fun (done : List XJob) (name, j) => do
    pure (done ++ [← (annotate t j (done.map fun x => (x.j.u, x.A))).mapError (s!"{name}: " ++ ·)])) []
  pure xs

/-- The public functions (symbol, arguments, stack, whether others may write the buffers) are safe in the strict sense, by the jobs of the text. -/
def strictLibrary (p : Program) (text : String) (entries : List (String × List Arg × Nat × Bool)) : Bool :=
  match findAll p text entries with
  | .error e => dbgTrace e fun _ => false
  | .ok xs => checkAll (tables p) [] xs &&
      entries.all fun e => xs.any fun x => topOk p e.1 e.2.1 e.2.2.1 e.2.2.2 (x.j.u, x.A)

/-- watchx JOBS ENTRIES FILE..; ENTRIES: NAME:STACK:in96:out48..,NAME.. -/
def main (args : List String) : IO UInt32 := do
  let jobs :: ents :: files := args | IO.eprintln "watchx JOBS ENTRIES FILE.."; return 2
  let P ← readFiles files
  let P := { P with dataLabels := [], notes := [] }
  let p := P.prog
  let t := tables p
  let entries := (ents.splitOn ",").map fun e => match e.splitOn ":" with
    | n :: s :: r => (n, r.map (fun a => if a.startsWith "in" then (⟨(a.drop 2).toString.toNat!, false⟩ : Arg) else ⟨(a.drop 3).toString.toNat!, true⟩), s.toNat!)
    | _ => ("", [], 0)
  let mut found : List (String × Job) := []
  let mut done : List XJob := []
  let mut rc : UInt32 := 0
  let show_ (name : String) (j : Except String Job) (t0 : Nat) (done : List XJob) : IO (Option XJob) := do
    match j with
    | .error e => IO.println s!"{name}: NOT FOUND {e.replace "\n" " "}"; pure none
    | .ok j =>
      let t1 ← IO.monoMsNow
      match ← IO.lazyPure fun _ => annotate t j (done.map fun x => (x.j.u, x.A)) with
      | .error e => IO.println s!"{name}: REFUSED {e.replace "\n" " "}"; pure none
      | .ok x =>
        let t2 ← IO.monoMsNow
        let ok ← IO.lazyPure fun _ => checkWith t x
        let t3 ← IO.monoMsNow
        let A := x.A
        IO.println s!"{name}: check {ok} sp {A.spLo}..{A.spHi} low {A.lowIn} -> {A.lowOut} keep {A.keep.map (· - p.data.length)} wide {A.wide} pops {A.pops} nodes {j.nodes.length + (j.cases.map (·.length)).sum}, {t1 - t0} + {t2 - t1} + {t3 - t2} ms"
        pure (some x)
  for (head, ls) in blocks (withRsp (← IO.FS.readFile jobs)) do
    let t0 ← IO.monoMsNow
    let j ← IO.lazyPure fun _ => findJob t P found head ls
    if let .ok j := j then found := found ++ [(head.head!, j)]
    match ← show_ head.head! j t0 done with
    | some x => done := done ++ [x]
    | none => rc := 1
    (← IO.getStdout).flush
  for (name, args, stack) in entries do
    let t0 ← IO.monoMsNow
    let j ← IO.lazyPure fun _ => findTop t found name args stack
    match ← show_ name j t0 done with
    | some x => IO.println s!"TOP {name} apart {topOk p name args stack false (x.j.u, x.A)} shared {topOk p name args stack true (x.j.u, x.A)}"
    | none => rc := 1
  return rc

end Isa.Safe.Watched
