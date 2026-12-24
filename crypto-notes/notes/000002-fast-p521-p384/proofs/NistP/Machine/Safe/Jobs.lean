import NistP.Machine.Safe.Explore
/-!
# Job files for the safety checker

```
fn NAME LABEL ARG ..        -- ARG: in:BYTES, out:BYTES (read and written), w, w:LO:HI
  result LO HI              -- bounds of rax
  outs                      -- the written words and rax are named as results
  stack N                   -- bytes below the return address (else found)
  finer M                   -- by cases on rsp modulo M
  align M R                 -- rsp = R (mod M) at the entry (default 16 8)
  key LABEL WORDS           -- states at LABEL and after are kept apart by these values
  measure LABEL WORD        -- the loop at LABEL ends because this word falls
  split LABEL REGISTER      -- distinguish the values of the register before LABEL
  list LABEL A D N E S      -- at LABEL the words at rsp + A + D i, i < N, are pointers (such as rsp + E) up to a zero,
                            -- whose address plus S may be held elsewhere
  strict                    -- report a contract that does not apply
  deep LABEL LABEL          -- follow the lanes of vector registers between these places
  use NAME ..               -- earlier functions, applied by their contracts (which then keep the vector lanes that they leave alone)
end
core NAME LABEL ARG ..      -- the part of a function after it has aligned its stack
  stop LABEL
  align M R
  keep REGISTER ..
  frame BELOW ABOVE         -- bytes of stack below and above rsp
end
seg NAME LABEL              -- a piece of code with its own conventions; regions are inferred
  stop LABEL | stop ret
  ptr PLACE [M R]           -- PLACE (register or [reg+d], reg named before) holds a pointer, = R (mod M)
  near REGISTER D           -- the register holds the first pointer plus D
  ptr auto [M]              -- further registers are tried (aligned to M)
  word PLACE LO HI          -- an input with bounds
  key, measure, split, use as above
end
```
Nothing here is trusted.
-/
namespace Isa.Safe
open Isa.Core X86 Sym

partial def lowest (g : Cfg) (n : Nat) (S : St) (m : Nat) : Nat :=
  let m := match S.reg 4 with
    | .p _ o => min m (S.N.fact o).lo
    | _ => m
  let m := match pcOf S with
    | some i => ((g.sums.get i).getD []).foldl (fun m u =>
        let μ := guess S g.nD u.c.pre (guess S g.nD u.c.pre [])
        (u.c.image g.nD μ).foldl (fun m r => if r.base == g.nD then min m r.lo else m) m) m
    | none => m
  if n == 0 then m else
  match stepA g S with
  | some (S' :: _) => lowest g (n - 1) S' m
  | _ => m

def parseArg (s : String) : Except String Sum.Arg :=
  match s.splitOn ":" with
  | ["in", n] => do pure (.ptr (← nat n) false)
  | ["out", n] => do pure (.ptr (← nat n) true)
  | ["w"] => pure (.word 0 (2 ^ 64 - 1))
  | ["w", a, b] => do pure (.word (← nat a) (← nat b))
  | _ => throw s!"argument {s}"

/-- All accesses on the way from a node: base, first byte, end, store. -/
partial def accesses (g : Cfg) (n : Nat) (S : St) (acc : Array (Nat × Nat × Nat × Bool)) : Array (Nat × Nat × Nat × Bool) :=
  if n == 0 then acc else
  let i := (pcOf S).getD 0
  let acc := match ((g.sums.get i).getD []).find? fun u => (applySum g u S).isSome with
    | some u =>
      let μ := guess S g.nD u.c.pre (guess S g.nD u.c.pre [])
      acc ++ (u.c.regions.filterMap (μ.region g.nD)).map fun r => (r.base, r.lo, r.hi, r.w)
    | none => match ((g.code.get i).bind sem).bind (·.acc) with
      | some a => match normed (evalA g i S [] a.addr S.N) with
        | (.p b o, N) => acc.push (b, (N.fact o).lo, (N.fact o).hi + a.size, !a.store.isEmpty)
        | _ => acc
      | none => acc
  match stepA g S with
  | some (S' :: _) => accesses g (n - 1) S' acc
  | _ => acc

def segContract (nD entry : Nat) (stop : Option Nat) (ptrs : List (Watch × Nat × Nat)) (words : List (Watch × Nat × Nat))
    (mid : Nat → Nat) (same : List (Loc × Int)) (regions : List Region) (kept : Loc → Val → Bool) : Except String Sum := do
  let mut pre : List (Place × Val) := []
  for ((w, _), k) in ptrs.zipIdx do pre := pre ++ [(← watchPlace pre w, .ptr (nD + k) (BitVec.ofNat 64 (mid k)))]
  pre := pre ++ same.map fun (l, d) => (.reg l, .ptr nD (BitVec.ofInt 64 (mid 0 + d)))
  let ret ← if stop.isNone then do pure [← watchPlace pre (.mem 4 0)] else pure []
  let ws ← words.mapM (watchPlace pre ·.1)
  let others := ((List.range 16 ++ [Loc.mxcsr]).map Place.reg).filter fun pl => !pre.any (·.1 == pl) && !ws.contains pl
  pre := pre ++ (ret ++ ws ++ others).mapIdx fun i pl => (pl, .inp i)
  let after (l : Loc) : Val := match pre.lookup (.reg l) with
    | some (.ptr b o) => if l == 4 && stop.isNone then .ptr b (o + 8) else .ptr b o
    | some v => v
    | none => .any
  let post : List (Place × Val) := (List.range Loc.count).map (fun l => (.reg l, if kept l (after l) then after l else .any)) ++
    ((regions.filter (·.w)).flatMap fun x => (List.range ((x.hi + 7) / 8 - x.lo / 8)).map fun k => (Place.cell x.base (x.lo / 8 + k), Val.any)).eraseDups
  let aligns := ptrs.zipIdx.filterMap fun ((_, m, r), k) => if m > 1 then some (nD + k, m, (r + m - mid k % m) % m) else none
  pure { c := { entry, regions, aligns, pre, post, exit := match stop with | some e => .code e | none => .inp 0, pub := [] },
         inB := words.mapIdx fun i (_, lo, hi) => (ret.length + i, lo, hi), nOut := 0, outB := [] }

def findSeg (t : Cfg) (P : Parsed) (entry : Nat) (stop : Option Nat) (ptrs words : List (Watch × Nat × Nat)) (same : List (Loc × Int)) (sums : List Sum) (h : Hints)
    (lanes : Sum → Sum := id) : Except String Job := do
  let nD := P.prog.data.length
  let big := 2 ^ 16
  let u ← segContract nD entry stop ptrs words (fun _ => big) same [] (fun _ _ => false)
  let u := { u with c := { u.c with post := [], regions := (List.range ptrs.length).map fun k => ⟨nD + k, 0, 2 * big, true⟩ } }
  let j ← explore t u sums h
  let g := j.cfg t
  let acc := j.nodes.foldl (fun a n => accesses g n.steps n.state a) #[]
  let acc := acc ++ u.c.pre.filterMap fun | (.cell b k, _) => some (b, 8 * k, 8 * k + 8, false) | _ => none
  let low (k : Nat) := (acc.foldl (fun m a => if a.1 == nD + k then min m a.2.1 else m) big) / 8 * 8
  let regions := (List.range ptrs.length).flatMap fun k => [true, false].flatMap fun w =>
    (mergeRanges 0 ((acc.filter fun a => a.1 == nD + k && (a.2.2.2 || !w)).map fun a => (a.2.1 - low k, a.2.2.1 - low k))).map
      fun (lo, hi) => (⟨nD + k, lo, hi, w⟩ : Region)
  let ends := j.nodes.flatMap fun n => ((runA g n.steps n.state).getD []).filter (exitOk j)
  let all ← segContract nD entry stop ptrs words (fun _ => big) same [] (fun _ _ => true)
  let kept (l : Loc) (_ : Val) := match all.c.post.lookup (.reg l) with
    | some v => v != .any && ends.all fun S => matchAV [] j.nIn .nil S.N (ownVal v) (S.reg l)
    | none => false
  explore t (lanes (← segContract nD entry stop ptrs words (fun k => big - low k) same regions kept)) sums h

def findJob (t : Cfg) (P : Parsed) (done : List (String × Job)) (head : List String) (lines : List (List String)) : Except String Job := do
  let _ :: kind :: label :: args := head | throw "fn NAME LABEL .."
  let nD := P.prog.data.length
  let mut h : Hints := {}
  let mut result := none
  let mut al := (16, 8)
  let mut sums := []
  let mut stop := none
  let mut phase := 0
  let mut lastKey := [""]
  let mut same := []
  let mut keep := []
  let mut finer := 0
  let mut frame := (0, 0)
  let mut stack := none
  let mut outs := false
  let mut auto := false
  let mut autoAl := 1
  let mut ptrs := []
  let mut words := []
  let mut kept := false
  for l in lines do
    match l with
    | ["result", a, b] => result := some (← nat a, ← nat b)
    | ["stop", x] => stop ← if x == "ret" then pure none else some <$> findLabel P x
    | ["stack", n] => stack := some (← nat n)
    | ["finer", n] => finer ← nat n
    | ["frame", a, b] => frame := (← nat a, ← nat b)
    | "keep" :: rs => keep ← rs.mapM parseLoc
    | ["list", x, a, d, n, e, s] => h := { h with lists := h.lists.insert (← findLabel P x) (← num a, ← nat d, ← nat n, ← num e, ← nat s) }
    | ["near", r, d] => same := same ++ [(← parseLoc r, ← num d)]
    | ["strict"] => h := { h with strict := true }
    | ["outs"] => outs := true
    | ["lanes"] => kept := true
    | ["ptr", "auto"] => auto := true
    | ["ptr", "auto", m] => auto := true; autoAl ← nat m
    | ["ptr", w] => ptrs := ptrs ++ [((← parseWords nD w).head!, 1, 0)]
    | ["ptr", w, m, r] => ptrs := ptrs ++ [((← parseWords nD w).head!, ← nat m, ← nat r)]
    | ["word", w, a, b] => words := words ++ [((← parseWords nD w).head!, ← nat a, ← nat b)]
    | ["deep", a, b] => h := { h with deep := (← findLabel P a, ← findLabel P b) :: h.deep }
    | ["align", a, b] => al := (← nat a, ← nat b)
    | "key" :: x :: ws => 
      let i ← findLabel P x
      h := { h with keys := h.keys.insert i (← ws.mapM (parseWords nD)).flatten, phase := h.phase.insert i (if ws == lastKey then phase else phase + 1) }
      if ws != lastKey then phase := phase + 1
      lastKey := ws
    | ["measure", x, w] => h := { h with measure := h.measure.insert (← findLabel P x) (← parseWords nD w).head! }
    | ["split", x, r] => h := { h with split := h.split.insert (← findLabel P x) (← parseLoc r) }
    | "use" :: ns => sums := sums ++ (← ns.mapM fun n => match done.lookup n with | some j => pure j.u | none => throw s!"use {n}")
    | _ => throw s!"line {l}"
  let entry ← findLabel P label
  let lanes : Sum → Sum := if kept then keepLanes t sums else id
  if kind == "seg" then
    let mut cur := findSeg t P entry stop ptrs words same sums h lanes
    for _ in [0:if auto then 8 else 0] do
      let .error e := cur | break
      for r in [6, 1, 7, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 5, 0] do
        if ptrs.any (·.1 matches .reg _) && ptrs.any (fun x => match x.1 with | .reg l => l == r | _ => false) then continue
        let t := findSeg t P entry stop (ptrs ++ [(.reg r, autoAl, 0)]) words same sums h lanes
        if (match t with | .error e' => e' != e | _ => true) then
          ptrs := ptrs ++ [(.reg r, autoAl, 0)]; cur := t; break
    return ← cur
  let args ← args.mapM parseArg
  let declared := stack <|> P.notes.findSome? fun (i, t) => match (t.splitOn " ").filter (· != "") with
    | ["stack", n] => if i == entry || i == entry + 1 then n.toNat? else none
    | _ => none
  if kind == "core" then
    -- after the alignment of the stack: rsp, then the pointer arguments
    let regs : List Loc := [7, 6, 2, 1, 8, 9]
    let ps := args.zipIdx.filterMap fun | (.ptr n w, i) => some (regs[i]!, n, w) | _ => none
    let ws := args.zipIdx.filterMap fun | (.word a b, i) => some (Watch.reg regs[i]!, a, b) | _ => none
    let regions : List Region := ⟨nD, 0, frame.1 + frame.2, true⟩ :: ps.mapIdx fun k (_, n, w) => ⟨nD + 1 + k, 0, n, w⟩
    let u ← segContract nD entry stop ((.reg 4, al.1, al.2) :: ps.map fun x => (.reg x.1, 1, 0)) ws
      (fun k => if k == 0 then frame.1 else 0) [] regions (fun l _ => l == 4 || l == Loc.mxcsr || keep.contains l)
    return ← explore t (lanes u) sums h
  if finer != 0 then
    let u := lanes (callContract nD entry (declared.getD 0) al.1 al.2 args result outs)
    let j : Job := { u, sums, nodes := [], deep := h.deep, finer }
    let (b, m, r) := u.c.aligns.head!
    let cases ← (List.range (finer / m)).mapM fun i => (·.nodes) <$> explore t (j.case (b, finer, m * i + r) []).u sums h
    return { j with cases }
  if let some n := declared then
    if let .ok j := explore t (lanes (callContract nD entry (max n 8) al.1 al.2 args result outs)) sums h then return j
  let big := 2 ^ 17
  let u := callContract nD entry big al.1 al.2 args result
  let j ← explore t { u with c := { u.c with post := u.c.post.take Loc.count } } sums h
  let g := j.cfg t
  let low := j.nodes.foldl (fun m n => lowest g n.steps n.state m) big
  explore t (lanes (callContract nD entry (big - low) al.1 al.2 args result outs)) sums h

def blocks (text : String) : List (List String × List (List String)) := Id.run do
  let mut out := #[]
  for l in text.splitOn "\n" do
    let ws := ((l.splitOn "--").head!.splitOn " ").filter (· != "")
    match ws with
    | "fn" :: n :: r => out := out.push (n :: "fn" :: r, [])
    | "core" :: n :: r => out := out.push (n :: "core" :: r, [])
    | "seg" :: n :: r => out := out.push (n :: "seg" :: r, [])
    | [] | ["end"] => pure ()
    | _ => out := out.modify (out.size - 1) fun (a, b) => (a, b ++ [ws])
  let used := out.toList.flatMap fun b => b.2.flatMap fun | "use" :: ns => ns | _ => []
  return out.toList.map fun (a, b) => (a, if used.contains (a.head!.replace "@" "") && !(a.getD 2 "").endsWith "_body" then b ++ [["lanes"]] else b)

def findJobs (P : Parsed) (text : String) : Except String (List (String × Job)) :=
  let t := tables P.prog
  (blocks text).foldlM (fun done (head, ls) => do
    let j ← (findJob t P done head ls).mapError (s!"{head.head!}: " ++ ·)
    pure (done ++ [(head.head!, j)])) []

def main (args : List String) : IO UInt32 := do
  let jobs :: files := args | IO.eprintln "safex JOBS FILE.."; return 2
  let P ← readFiles (files.filter (· != "-l")) (files.contains "-l")
  let t := tables P.prog
  let mut done := []
  let mut rc : UInt32 := 0
  for (head, ls) in blocks (← IO.FS.readFile jobs) do
    let t0 ← IO.monoMsNow
    match ← IO.lazyPure fun _ => findJob t P done head ls with
    | .error e => IO.println s!"{head.head!}: REFUSED {e.replace "Isa.X86." "" |>.replace "\n" " "}"; rc := 1
    | .ok j =>
      let t1 ← IO.monoMsNow
      let ok ← IO.lazyPure fun _ => checkWith t j
      let t2 ← IO.monoMsNow
      IO.println s!"{head.head!}: check {ok}, regions {j.u.c.regions.length}, nodes {j.nodes.length}, steps {(j.nodes.map (·.steps)).sum}, stack {j.u.c.regions.head!.hi}, {t1 - t0} + {t2 - t1} ms"
      if !ok then
        rc := 1
        let g := j.cfg t
        let nodes := Trie.ofList j.nodes
        if let some (n, i) := j.nodes.zipIdx.find? fun (n, i) => !nodeOk j g nodes i n then
          IO.println s!"  node {i} wf {n.wf g j.nIn} at {where_ P.prog n.pc} group {n.group} measure {n.measure} why {((runA g n.steps n.state).getD []).flatMap (splitA n.split) |>.map fun S => n.succ.filterMap fun k => (nodes.get k).bind fun t => if S.rip != .code t.pc then none else let σ := t.bind j.nIn S; some (repr (t.regs.filter fun e => !matchAV g.rs j.nIn σ S.N e.2 (norm S.N (S.reg e.1))), repr ((t.cells.filter fun e => !matchAV g.rs j.nIn σ S.N e.2.2 (soft S.N ((S.cell e.1 e.2.1).getD .top))).take 2), repr ((t.facts.filter (!factOk j.nIn σ S.N ·)).take 2))} succ {n.succ.map fun k => (nodes.get k).map fun t => (k, t.pc, t.group, t.measure)}"
      done := done ++ [(head.head!, j)]
    (← IO.getStdout).flush
  return rc

end Isa.Safe
