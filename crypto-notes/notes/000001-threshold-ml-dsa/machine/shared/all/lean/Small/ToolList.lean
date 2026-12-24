import Small.ToolImage
/-! Tool: the map of a binary, from which listing.py writes the listing. It takes the validator's steps (Walk) through each function,
alongside the program's statements, and records where each statement starts and what each address names. No theorem uses it. -/
namespace Small.Tool
open Threshold Threshold.Processor
open Lang Ir

/-! E always holds the value numbers of Num.lean, whose opening comment explains them and the numbers of locations; p is a position
of Walk.lean. -/

/-- The function at hand. F, tbl and me are as in Walk.lean; place and table name an offset in the frame and in the binary. -/
structure Fun where
  F : Fr
  tbl : Nat → Option Info
  me : Info
  (place table : Nat → String)
  /-- the names of the arguments of a callee, if it is a procedure -/
  args : Nat → Option (List String)
abbrev Log := ReaderT Fun (OptionT (StateM (Array String)))
/-- The procedure whose text is shown (owner: its name, if it is inlined), its first variable, and the names of variables. -/
structure Scope where
  h : Head
  owner : String
  (vb depth : Nat)
  names : List (Nat × String)
  /-- the arguments of the call at hand -/
  args : List String := []
  /-- the next line continues an else -/
  chained : Bool := false

def plus (n : String) (k : Nat) : String := if k == 0 then n else s!"{n}+{k}"
def regName (T : Target) (r : Nat) : String :=
  if !T.pushes then (if r < 32 then s!"x{r}" else s!"v{r - 32}")
  else if 32 ≤ r then s!"xmm{r - 32}" else ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"].getD r s!"r{r}"
/-- A constant, an address, or a variable that has the value k. -/
def valueName (x : Scope) (E : Num) (k : Nat) : Log (Option String) := do
  let f ← read
  pure (match k % 4 with
    | 1 => some (toString (k / 4)) | 2 => some ("&" ++ f.place (k / 4)) | 3 => some ("&" ++ f.table (k / 4))
    | _ => if k == 0 then none else (x.names.find? fun (v, _) => fget E.A v == k).map (·.2))
/-- The thing named by address a; stored: the value written to it. -/
def adrName (x : Scope) (E : Num) (a : Adr) (stored : Option Nat) : Log (Option String) := do
  let f ← read
  let k := E.reg f.F a.base
  if let some l := E.slot f.F a then
    if l < 96 then return s!"argument {x.args.getD (l - 64) ""}" else
      let v := stored.getD (fget E.B l)
      return (← valueName x E v).map fun n => if v % 4 == 1 then "=" ++ n else n
  if k % 4 == 2 then return f.place (k / 4 + a.disp)
  if k % 4 == 3 then return f.table (k / 4 + a.disp)
  pure ((← valueName x E k).map (plus · a.disp))
/-- Writes what the operation m at pc addresses. -/
def note (x : Scope) (E : Num) (pc : Nat) (m : Mop) : Log Unit := do
  let f ← read
  let n ← match m with
    | .get _ _ (.mem a) | .alu _ _ _ _ (.mem a) | .cmp _ (.mem a) => adrName x E a none
    | .put _ a r => adrName x E a (E.reg f.F r)
    | .lea d a => if d != f.F.T.fp && tagged (E.reg f.F a.base) && E.reg f.F a.base % 4 != 1 && a.disp < 2 ^ 32 then
        valueName x E (E.reg f.F a.base + 4 * a.disp) else pure none
    | _ => pure none
  if let some n := n then modify (·.push s!"{pc}\t{n}")
/-- The variables xs that have names and lie in registers or are known. -/
def places (x : Scope) (p : Pos) (xs : List Nat) : Log (List String) := do
  let (f, some E) := (← read, p.E) | pure []
  xs.eraseDups.filterMapM fun v => do
    let some n := x.names.lookup v | pure none
    let k := fget E.A v
    let at_ ← if tagged k then valueName x E k else pure (((List.range 64).find? fun r => k != 0 && E.reg f.F r == k).map (regName f.F.T))
    pure (at_.map (s!"{n}={·}"))
/-- Lines of the text, at the place p. -/
def say (x : Scope) (p : Pos) (lines : List String) (xs : List Nat := []) : Log Unit := do
  if p.E.isNone then return
  let w := " ".intercalate (← places x p xs)
  for (l, j) in lines.zipIdx do modify (·.push s!"{p.pc}\t{x.depth}\t{x.owner}\t{l}\t{if j == 0 then w else ""}")

/-- The moves before a node, as Pos.pre in Walk.lean; tailAt: those at the end of a block. -/
def pre (x : Scope) (p : Pos) (E : Num) : Log (Bool × Num × Pos) := do
  let (h, p) := p.hint (·, ·)
  let mut (E, pc, L) := (E, p.pc, p.L)
  for (m, n) in p.L.take (h / 2) do
    note x E pc m
    let some (E', _) := E.free (← read).F (pc + n) m | failure
    (E, pc, L) := (E', pc + n, L.drop 1)
  pure (h % 2 == 1, E, { p with E := some E, pc := pc, L := L })
def tailAt (x : Scope) (p : Pos) : Log Pos := match p.E with | some E => (·.2.2) <$> pre x p E | none => pure p
/-- A comparison and its jump. -/
def test (x : Scope) (p : Pos) : Log Pos := do
  let (some E, (m, n) :: (_, n') :: l) := (p.E, p.L) | failure
  note x E p.pc m
  pure { p with pc := p.pc + n + n', L := l }
/-- As iteStep and loopStep in Walk.lean. -/
def iteAt (x : Scope) (a b : Pos → Log Pos) (p : Pos) : Log Pos := do
  let some E := p.E | pure p
  let (skips, E, p) ← pre x p E
  let q ← tailAt x (← a (← test x p))
  let some (els, L, _) := skipStep skips q | failure
  let some r := join q.E (← tailAt x (← b ⟨some E, els, L, q.H⟩)) | failure
  pure r
def loopAt (x : Scope) (body : Pos → Log Pos) (p : Pos) : Log Pos := do
  let some E := p.E | pure p
  let (_, E, p) ← pre x p E
  let (cl, m, p) := p.classes E
  test x (← tailAt x (← body { p with E := some (cl.num m) }))
/-- Code within one statement. -/
partial def bare (x : Scope) (c : Code) (p : Pos) : Log Pos := do
  match c, p.E with
  | .skip, _ | _, none => pure p
  | .seq a b, _ => bare x b (← bare x a p)
  | .ite _ _ _ a b, _ => iteAt x (bare x a) (bare x b) p
  | .loop _ _ _ b, _ => loopAt x (bare x b) p
  | c, some E =>
    let f ← read
    let (_, E, q) ← pre (match c with 
      | .call g as _ => { x with args := "io" :: (f.args g).getD (if as.length == 4 then ["p", "len", "word"] else ["p", "len", "q", "q_len"]) }
      | _ => x) p E
    let some (r, _) := walk f.F f.tbl f.me c p | failure
    if c matches .zero .. then modify (·.push s!"{q.pc}\tzeros"); return r
    let mut pc := q.pc
    for (m, n) in q.L.take (q.L.length - r.L.length) do note x E pc m; pc := pc + n
    pure r

/-- The variables that the code reads, and whether it works on 128 bits. -/
partial def used : Code → List Nat
  | .seq a b => used a ++ used b
  | .ins i => reads i
  | .ite _ a b x y => opdVars a ++ opdVars b ++ used x ++ used y
  | .loop _ _ _ b => used b
  | .call _ as _ => as.flatMap opdVars
  | _ => []
partial def inLanes : Code → Bool
  | .seq a b | .ite _ _ _ a b => inLanes a || inLanes b
  | .loop _ _ _ b => inLanes b
  | .ins (.vec ..) | .ins (.dup ..) | .ins (.get 16 ..) | .ins (.put 16 ..) => true
  | _ => false
/-- The parts of counted: the start, whether a test guards the loop, the counter, the body and the step. -/
def roundsOf : Code → Option (Code × Bool × Nat × Code × Code)
  | .seq s@(.ins _) (.loop i _ _ (.seq (.seq a b) t)) => some (s, false, i, .seq a b, t)
  | .seq s@(.ins _) (.seq s' (.ite _ _ _ (.loop i _ _ (.seq (.seq a b) t)) .skip)) => some (.seq s s', true, i, .seq a b, t)
  | _ => none
/-- The code has the form that lowC gives the statement. -/
partial def follows : Stmt → Code → Bool
  | .skip, .skip | .set .., .seq _ (.ins (.mov ..)) | .put .., .seq _ (.seq _ (.seq _ (.ins (.put ..)))) => true
  | .seq a b, .seq p q | .ite _ a b, .seq _ (.ite _ _ _ p q) => follows a p && follows b q
  | .for _ lo hi b, .seq _ (.seq _ c) => match roundsOf c, c with
    | some (_, _, _, .seq _ p, _), _ => follows b p
    | none, .skip => (lit? lo).isSome && (lit? hi).isSome
    | _, _ => false
  | .skip, _ | .set .., _ | .put .., _ | .seq .., _ | .ite .., _ | .for .., _ => false
  | _, _ => true
/-- The lines that the printer of C gives a statement, with the variables declared after it; and the line for a result. -/
def text (h : Head) (sc : List Nat) (s : Stmt) : List String × List Nat := let t := C.toS h sc s.link; (t.1.lines "", t.2)
def returns (h : Head) (res : Expr) : List String := (C.result h res).toList.map fun r => s!"return {r.2.text};"

/-- The statement s beside its code c; sc: the declared variables, as in C.toS. -/
partial def along (x : Scope) (sc : List Nat) (s : Stmt) (c : Code) (p : Pos) : Log (Pos × List Nat) := do
  let inner := { x with depth := x.depth + 1, chained := false }
  match s, c with
  | .skip, _ => pure (p, sc)
  | .seq a b, .seq u v => let (p, sc) ← along x sc a u p; along x sc b v p
  | .ite e a b, .seq u (.ite _ o o' v w) =>
    say x p (((text x.h sc (.ite e .skip .skip)).1.take 1).map ((if x.chained then "} else " else "") ++ ·)) (used u ++ opdVars o ++ opdVars o')
    let other (p : Pos) := do
      if b matches .ite .. then return (← along { x with chained := true } sc b w p).1
      unless (text x.h sc b).1.isEmpty do say x p ["} else {"]
      (·.1) <$> along inner sc b w p
    pure (← iteAt x (fun p => (·.1) <$> along inner sc a v p) other (← bare x u p), sc)
  | .for i lo hi b, .seq u (.seq v w) =>
    say x p ((text x.h sc (.for i lo hi .skip)).1.take 1) (used u ++ used v ++ (roundsOf w).elim [] (used ·.1))
    let p ← bare x v (← bare x u p)
    let some (start, guarded, n, .seq first body, step) := roundsOf w | pure (p, sc)
    let name := C.name (x.h.var i).name
    let x := { x with names := (n, name) :: x.names ++ if C.fixed hi then [] else [(n + 1, (x.h.var i).name ++ "_end")] }
    let go := loopAt x fun p => do
      let (p, _) ← along { x with depth := x.depth + 1 } (i :: sc) b body (← bare x first p)
      say x p ["}"] [n, n + 1]
      bare x step p
    let p ← bare x start p
    pure (← if guarded then iteAt x go pure p else go p, sc)
  | .call g body res .., .seq u (.seq v (.seq w (.seq b rest))) =>
    let t := text x.h sc s
    say x p t.1 (used u ++ used v ++ used w ++ if b matches .call .. then used b else [])
    let p ← bare x w (← bare x v (← bare x u p))
    match b, rest with
    | .call .., _ => pure (← bare x rest (← bare x b p), t.2)
    | _, .seq r last =>
      let vb := match w with | .seq (.ins (.mov d _)) _ => d | _ => 0
      let outer := x.names.map fun (v, n) => (v, if n.contains '.' then n else s!"{x.h.name}.{n}")
      let y : Scope := ⟨g, g.name, vb, x.depth + 1, (g.vars.zipIdx.map fun (v, j) => (vb + j, C.name v.name)) ++ outer, [], false⟩
      pure (← bare x last (← whole y body res b r p), t.2)
    | _, _ => failure
  | s, c =>
    let t := text x.h sc s
    say x p t.1 (used c)
    pure (← bare x c p, t.2)
where
  /-- The body of a procedure and its result. If the code does not follow the text, the text comes first. -/
  whole (y : Scope) (body : Stmt) (res : Expr) (b r : Code) (p : Pos) : Log Pos := do
    let sc := List.range y.h.nargs
    if follows body b && !inLanes b then
      let (p, _) ← along y sc body b p
      say y p (returns y.h res) (used r)
      bare y r p
    else
      say y p ((text y.h sc body).1 ++ returns y.h res) (used b)
      bare y r (← bare y b p)

def arrayNames (h : Head) : List String := h.params.flatMap fun a => if a.size.isSome then [C.name a.name] else [C.name a.name, a.name ++ "_len"]
/-- The lines for the procedure p with the code q, whose operations L start at pc. -/
def mapFn (D : Data) (table : Nat → String) (args : Nat → Option (List String)) (entry : Bool) (p : Proc) (q : Fn) (me : Info) (L : List (Mop × Nat)) (H : Nat) : Option (Array String) := do
  let h := p.head
  let arrays := ((if q.gap < q.frame && (scalars p.body || h.locals.isEmpty) then [("scratch", q.gap)] else []) ++
    (h.locals.zip (localAcc h.locals (q.gap + if scalars p.body then 16 else 0)).1).map fun ((a : Arr), (c : Acc)) => (C.name a.name, c.disp)).reverse
  let place (k : Nat) : String := if q.frame ≤ k then plus "next frame" (k - q.frame) else
    match arrays.find? (·.2 ≤ k) with | some (n, a) => plus n (k - a) | none => s!"frame+{k}"
  let x : Scope := ⟨h, "", 1, 0, (h.vars.zipIdx.map fun (v, j) => (1 + j, C.name v.name)) ++
    ((arrayNames h).zipIdx.map fun (n, j) => (1 + h.vars.length + j, n)) ++ [(0, "io")], [], false⟩
  let E : Num := q.ps.zipIdx.foldl (fun E (x, j) => ⟨fset E.A x E.n, fset E.B (96 + j) E.n, E.n + 4⟩) ⟨0, 0, 4⟩
  let (pc, L, _) ← enterStep D.T me.at_ L
  let go : Log Unit := do
    let start : Pos := ⟨some E, pc, L, H⟩
    let frame := s!"frame of {q.frame} bytes at {regName D.T D.T.fp}: arguments and saved values from 0" ++ String.join (arrays.reverse.map fun (n, a) => s!", {n} from {a}") ++
      if inLanes q.body then "; loops work on 128 bits at a time" else ""
    modify (·.push s!"{me.at_}\t0\t\t{h.name}({C.params p entry})\t{frame}")
    let r ← match q.body with
      | .seq z (.seq b r) => if inLanes q.body then along.whole x p.body p.res q.body .skip start else do along.whole x p.body p.res b r (← bare x z start)
      | _ => failure
    let _ ← tailAt x r
  let (r, lines) := (go.run ⟨⟨D.T, q.gap, q.frame, maskOf D.T⟩, D.tbl, me, place, table, args⟩).run #[]
  r.map fun _ => lines

/-- Lines "table OFFSET BYTES COUNT", "code OFFSET END", then for each function "OFFSET DEPTH OWNER TEXT PLACES" (a line of the printed C)
and "OFFSET NAME" (what the instruction addresses), with tabs. -/
def map (B : Built) (vec : Proc → Option (Fn × (Dyn → K Unit))) : Except String String := do
  let D := B.D
  let first := D.parts.length - B.items.size
  let all := B.S.E ++ B.S.L ++ B.S.H
  let starts := ((List.range first).map fun j => (B.names[j]!, D.off j)).reverse
  let table (k : Nat) := (starts.find? (·.2 ≤ k)).elim "" fun (n, a) => plus n (k - a)
  let args (f : Nat) := (all.lookup f).map fun p => (p.head.vars.take p.head.nargs).map (C.name ·.name) ++ arrayNames p.head
  let mut s := #[]
  for (n, a) in starts.reverse do
    let some t := (all.flatMap (·.2.tables)).find? (·.name == n) | throw n
    s := s.push s!"table\t{a}\t{nb t.w}\t{t.data.size}"
  for (x, j) in B.items.zipIdx do
    let a := D.off (first + j)
    s := s.push s!"code\t{a}\t{a + (x.2.map (·.length)).sum}"
    let some (f, u) := D.pieces.find? (·.2.part == first + j) | continue
    let some p := all.lookup f | do
      let n := (["commit", "reveal", "reply"].drop (3 - (D.pieces.filter (isOut ·.1)).length)).getD (f - 1) ""
      s := s.push s!"{a}\t0\t\tcalls the callback {n}\tclears the other registers first{if n == "commit" then "; on a refusal it returns for its caller too" else ""}"
      continue
    let some lines := do
      let (n, v) ← D.parts[u.part]?
      mapFn D table args (B.S.E.lookup f).isSome p (← if (B.S.H.lookup f).isSome then D.hfn B.S f else D.fn vec B.S f) (← D.tbl f) (decodes D.T u.count n v) u.hints
      | throw s!"{p.head.name}: no map"
    s := s ++ lines
  pure (String.join (s.toList.map (· ++ "\n")))

end Small.Tool
