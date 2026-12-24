import NistP.GoSmall.Check.ReadWords
import NistP.Edge.Sym.Check
import NistP.Edge.Sym.Forms
import Isa.Word.Text
import Lean
/-! wordx table DUMP JOBS, with the JSON of Words/dump/main.go: writes JOBS.fn (word functions) and prints the jobs as terms.  A job is a line NAME FUNCTION [over] [fault] and a letter a
parameter, hidden ones first: w word, i read, o written, x both, =K read and the object of parameter K, kN the number N; outside: assembly.
wordx run DUMP JOBS: calls from the standard input, one a line.  wordx order DUMP JOBS: the variables and copies that are to be read, callees first.  Not trusted. -/
open NistP.Edge NistP.Edge.Sym Isa Isa.Sym NistP.Word Isa.Word NistP.GoSmall

partial def why (E : Env) (c : Code) (s : S) : String :=
  let show' (c : Code) := ((reprStr c).replace "NistP.Edge.Code." "").replace "\n" "" |>.replace "  " "" |>.take 900 |>.toString
  match c with
  | .seq a b => match stmt E 100000 a s with
    | some (.next _, s) => why E b s
    | some _ => "?"
    | none => why E a s
  | .scope x k al b => match (do let .k kk ← expr E 1000 k | fail
                                    setVar x (← Sym.birth kk al) : SM Unit) s with
    | some (_, s) => why E b s
    | none => "scope"
  | .ite c a b => match expr E 1000 c s with
    | some (_, s) => if (stmt E 100000 a s).isNone then why E a s else if (stmt E 100000 b s).isNone then why E b s else "merge " ++ show' c
    | none => show' c
  | .loop b n => Id.run do
    let mut s := s
    for _ in [0:2000] do
      match stmt E 100000 b s with
      | none => return why E b s
      | some (_, t) => match expr E 1000 n t with | some (_, t) => s := t | none => return "next"
    return "loop"
  | .set _ (.seq (.call (.fn f) a) _) | .set _ (.call (.fn f) a) | .call (.fn f) a | .ret (.call (.fn f) a) => match exprs E 1000 a s with
    | none => show' c
    | some (l, s) => if E.sums.any (·.name == f) then s!"summary {f} {repr l}" else
      match E.funcs.lookup f with
      | some F => match enter F l s with | some (_, s) => s!"in {f}: " ++ why E F.body s | none => "enter"
      | none => "no " ++ f
  | c => show' c

def digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
def unhex : List Char → List Cell
  | a :: b :: r => .byte (UInt8.ofNat (16 * digit a + digit b)) :: unhex r
  | _ => []
def hex (c : Array Cell) : String := String.join (c.toList.map fun
  | .byte b => String.ofList [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)]
  | _ => "??")

namespace NistP.GoSmall.Words
open Lean
deriving instance FromJson for T, O, BuiltIn, X
deriving instance Repr for Copy
/-- The arguments of constructors get their names. -/
def binders : List (String × List String) := by_elab do
  let cs := (← [``T, ``X].mapM getConstInfoInduct).flatMap (·.ctors)
  toExpr <$> cs.mapM fun c => do pure (c.getString!, (← getConstInfo c).type.getForallBinderNames.map (·.toString))
partial def named : Json → Json
  | .arr l => .arr (l.map named)
  | .obj o => Json.mkObj (o.toList.map fun (k, v) => (k, Json.mkObj (((binders.lookup k).getD []).zip ((v.getArr?.toOption.getD #[]).toList.map named))))
  | j => j
def pair {α β} [FromJson α] [FromJson β] (j : Json) : Except String (α × β) := do pure (← fromJson? (← j.getArrVal? 0), ← fromJson? (← j.getArrVal? 1))
def list {α} (f : Json → Except String α) (j : Json) : Except String (List α) := do (← j.getArr?).toList.mapM f
def package (j : Json) : Except String Package := do
  pure ⟨← list pair (← j.getArrVal? 0), ← list (fun d => do
    pure ⟨← fromJson? (← d.getArrVal? 0), ← list pair (← d.getArrVal? 1), ← list pair (← d.getArrVal? 2), ← list pair (← d.getArrVal? 3),
      ← fromJson? (← d.getArrVal? 4), ← fromJson? (← d.getArrVal? 5)⟩) (← j.getArrVal? 1)⟩

partial def need (P : Package) (busy : List String) (k : String) : StateT (Known × Array Nat × Array Copy) (Except String) Unit := do
  let (K, vs, cs) ← get
  if busy.contains k then throw s!"recursion: {k}"
  let again (e : String) := if e.startsWith "?" || e.startsWith "$" then do need P (k :: busy) e; need P busy k else throw s!"{k}: {e}"
  let x := (k.drop 1).toString
  if k.startsWith "$" then
    let some i := P.vars.findIdx? (·.1 == x) | throw s!"no variable {x}"
    match global K (P.vars.getD i ("", .none)) with
    | .ok K => set (K, vs.push i, cs)
    | .error e => again e
  else if (K.sigs.lookup x).isNone then
    let head :: fixed := x.splitOn "#" | throw k
    let (f, g) := ((head.splitOn "@").head!, (head.splitOn "@")[1]?)
    let fixed := fixed.map fun s => ((s.splitOn "=").head!.toNat!, (s.splitOn "=")[1]!.toNat!)
    let some (d, i) := P.funcs.zipIdx.find? (·.1.name == f) | throw s!"no function {f}"
    match function K d g fixed with
    | .ok K => set (K, vs, cs.push ⟨i, g, fixed⟩)
    | .error e => again e
end NistP.GoSmall.Words

def main (args : List String) : IO UInt32 := do
  let [mode, dump, jobs] := args | return 2
  let lines := (((← IO.FS.readFile jobs).splitOn "\n").map fun l => (l.splitOn " ").filter (· != "")).filter fun l => l != [] && l.head! != "#"
  let G ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile dump) >>= (Words.package ∘ Words.named))
  let (_, K, vars, copies) ← IO.ofExcept ((lines.forM fun l => Words.need G [] ("?" ++ l[1]!)).run ({}, #[], #[]))
  let P := G.program vars.toList copies.toList
  if mode == "order" then
    IO.println s!"{vars.toList}\n[{", ".intercalate (copies.toList.map fun c => s!"⟨{c.func}, {repr c.static}, {c.fixed}⟩")}]"
    return 0
  if mode == "run" then
    let data : NistP.Edge.Mem := (P.data.map fun d => (⟨(d.2.flatMap Init.cells).toArray, false, d.1, none⟩ : Block)).toArray
    let inp ← IO.getStdin
    repeat
      let l ← inp.getLine
      if l.isEmpty then break
      let f :: ws := (l.trimAscii.toString.splitOn " ") | continue
      let (m, vs) := ws.foldl (fun ((m, vs) : NistP.Edge.Mem × Array NistP.Edge.Val) w =>
        if w.startsWith "x" then
          let c := (unhex (w.toList.drop 1)).toArray
          (m.push ⟨c, true, 8, none⟩, vs.push (.ptr ⟨m.size, 0, c.size, 0⟩))
        else if w.startsWith "=" then (m, vs.push vs[(w.drop 1).toString.toNat!]!)
        else (m, vs.push (.int w.toNat!))) (data, #[])
      match NistP.Edge.run P (fun _ _ _ => none) 100000 f vs.toList ⟨#[], m, []⟩ with
      | some (.ok v, s) => IO.println (" ".intercalate ((v.nat.elim "-" toString) :: (s.mem.extract data.size).toList.map fun b => "x" ++ hex b.cells))
      | _ => IO.println "stuck"
    return 0
  let B : Base := ⟨P.funcs, globsOf P.data 0, goRules, 100000⟩
  let names := (lines.flatMap fun l => (if l.contains "fault" then [l.head! ++ "_fault"] else []) ++ [l.head!]).eraseDups
  let mut (T, sums, bad) := ((names.map fun _ => none : Table), ([] : List Sum), false)
  for l in lines do
    let name :: key :: rest := l | continue
    let (over, letters) := (rest.contains "over", rest.filter fun x => x != "over" && x != "fault" && x != "outside")
    let g := (K.sigs.lookup key).get!
    let ts := (if Words.hidden g.results then g.results.map .ptr else []) ++ g.params
    let mut (objs, place, ps) := ((#[] : Array Shape), (#[] : Array Nat), (#[] : Array Sym.Param))
    for (t, c) in ts.zip letters do
      let inner := match t with | .ptr p => p | p => p
      if c == "w" then ps := ps.push .word; place := place.push 0
      else if c.startsWith "k" then ps := ps.push (.num (c.drop 1).toString.toNat!); place := place.push 0
      else if c.startsWith "=" then ps := ps.push (.arr place[(c.drop 1).toString.toNat!]! true false); place := place.push 0
      else place := place.push objs.size; ps := ps.push (.arr objs.size (c != "o") (c != "i")); objs := objs.push ⟨inner.unit, inner.bytes, c != "i"⟩
    let u : Sum := ⟨key, ps.toList, objs.toList, over, !Words.hidden g.results && g.results.length == 1, names.idxOf name, if rest.contains "fault" then some (names.idxOf (name ++ "_fault")) else none⟩
    if rest.contains "outside" then
      IO.println s!"⟨{(repr u).pretty 100000}, []⟩"; sums := sums ++ [u]; continue
    if let (some i, some (ins, _, s)) := (u.fault, whole (B.env (sums.filter (·.name != key)) u []) u B.fuel) then
      if let some (outs, b) := toAtoms [s.fault] s.b then
        let at' := ins.zipIdx.foldr (fun x (t : Trie Isa.Slice) => match x.1 with | .n i => t.set i ⟨.n x.2, 0, 64⟩ | _ => t) .nil
        T := T.set i (normAt false .nil 0 ⟨b.base, b.body, outs⟩ ins.length ((List.range b.base).map fun i => (at'.get i).toList))
    if (fnAt T u.id).isNone then T := T.set u.id (extract B (sums.filter (·.name != key)) u)
    if checkJob B T sums ⟨u, []⟩ then IO.println s!"⟨{(repr u).pretty 100000}, []⟩"
    else
      bad := true
      let E := B.env sums u []
      let o := startObjs u.params u.objs 0 0
      let a := startArgs u.objs u.params o.2
      let some F := P.funcs.lookup key | continue
      match whole E u B.fuel, enter F a.1 ⟨Bld.init a.2, cst 0, [], .nil, 0, o.1, u.objs.length, 1, []⟩ with
      | none, some (_, s) => IO.eprintln s!"FAILED {l}: {why E F.body s}"
      | some (_, _, s), _ => IO.eprintln s!"FAILED {l}: differs, fault {repr s.fault}"
      | _, _ => IO.eprintln s!"FAILED {l}: parameters"
    sums := sums ++ [u]
  IO.FS.writeFile (jobs ++ ".fn") (String.join ((names.zip T).zipIdx.map fun ((n, f), i) => f.elim s!"extern {i} {n}\n" (fnText i n)))
  return bad.toUInt32
