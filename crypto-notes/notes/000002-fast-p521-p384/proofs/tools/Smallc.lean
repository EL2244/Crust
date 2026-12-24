import NistP.Small.Check.Text
import NistP.Small.Check.Expect
import Isa.Word.Text
import NistP.Edge.Print
/-! smallc units|runs|calls|init|head SWITCHES DUMP JOBS DIR [..]: the word functions of the units (JOBS.fn), the runs, the paths of a call,
a run of fastp_init, or the words that it writes before the tables of G. Not trusted. -/
open NistP.Edge NistP.Edge.Sym Isa Isa.Sym NistP.Word Isa.Word NistP.Small

partial def why (E : Env) (c : Code) (s : S) : String :=
  let show' (c : Code) := ((reprStr c).replace "NistP.Edge.Code." "").take 1500 |>.toString
  let vars (c : Code) := String.join ((gets' c).eraseDups.map fun x => s!"\n v{x} = {((reprStr (s.vars.get x)).take 300).toString}")
  match c with
  | .seq a b => match stmt E 1000000 a s with
    | some (.next _, s) => why E b s
    | some _ => "?"
    | none => why E a s
  | .scope x k al b => match (do let .k kk ← expr E 1000 k | fail
                                    setVar x (← Sym.birth kk al) : SM Unit) s with
    | some (_, s) => why E b s
    | none => "scope"
  | .ite c a b => match expr E 1000 c s with
    | some (v, s) => match condAt E v s with
      | some (.inl t, _) => why E (if t then a else b) s
      | some (.inr (z, neg), _) => match E.path[s.tests.length]? with
        | some nz => (((assume z nz) s).map fun (_, s) => why E (if nz != neg then a else b) s).getD "assume"
        | none => if (stmt E 1000000 a s).isNone then why E a s else if (stmt E 1000000 b s).isNone then why E b s else "merge " ++ show' c
      | none => "condition " ++ show' c
    | none => show' c ++ vars c
  | .loop b n => if !E.turns.isEmpty && limited E.caps c then "outline " ++ show' c ++ vars c else Id.run do
    let mut s := s
    for _ in [0:20000] do
      match stmt E 1000000 b s with
      | none => return why E b s
      | some (_, t) => match expr E 1000 n t with | some (_, t) => s := t | none => return "next"
    return "loop"
  | .store _ _ a@(.call ..) | .cast _ _ a@(.call ..) | .set _ a@(.call ..) | .ret a@(.call ..) => why E a s
  | .call (.fn f) a => match exprs E 1000000 a s with
    | none => match a with | .arg x .nil => why E x s | _ => show' c ++ vars c
    | some (l, s) => if E.sums.any (·.name == f) then s!"summary {f} {repr l}" else
      match E.funcs.lookup f with
      | some F => match enter F l s with | some (_, s) => s!"in {f}: " ++ why E F.body s | none => "enter"
      | none => "no " ++ f
  | .call p a => match expr E 1000000 p s with | some (.fn f, s) => why E (.call (.fn f) a) s | _ => "pointer"
  | c => show' c ++ vars c
where gets' : Code → List Nat
  | .get x => [x]
  | .set _ a | .cast _ _ a | .load _ a | .ret a | .span a => gets' a
  | .bin _ _ a b | .step _ _ a b | .store _ a b | .narrow a b | .arg a b | .call a b | .seq a b => gets' a ++ gets' b
  | .ite a b c | .copy _ a b c => gets' a ++ gets' b ++ gets' c
  | _ => []

def firstNew (g : Fn) (ins : List SV) (b : Bld) : String := Id.run do
  let mut e := SEnv.setAll .nil 0 g.nIn ins
  let mut b := b
  let mut i := g.nIn
  let mut out := ""
  let mut k := 0
  let find (b : Bld) (n : Nat) := ((b.rev.find? (fun x => x.1 ≤ n)).map fun x => s!"{x.1}: {(stmtText x.2).take 200}").getD ""
  for (s, d) in g.body.zip (deadOf g) do
    if !d then
      let t := symStmt false keepCall s i e b
      if t.2.next != b.next && k < 4 then
        k := k + 1
        let new := (t.2.rev.takeWhile (·.1 ≥ b.next)).reverse
        out := out ++ s!"\nat {i}: {(stmtText s).take 200}" ++ String.join (new.map fun x => s!"\n  new {x.1}: {(stmtText x.2).take 300}" ++
          String.join ((x.2.atoms.take 4).map fun | .n m => "\n     " ++ find b m | _ => ""))
      e := t.1; b := t.2
    i := i + s.width
  return out

def explain (E : Env) (u : Sum) : String :=
  match whole E u 1000000 with
  | some (_, _, s) => s!"ends, with {s.tests.length} tests and the fault {repr s.fault}"
  | none =>
    let o := startObjs u.params u.objs 0 0
    let a := startArgs u.objs u.params o.2
    match E.funcs.lookup u.name with
    | some F => match enter F a.1 ⟨Bld.init a.2, cst 0, [], .nil, 0, o.1, u.objs.length, 1, []⟩ with
      | some (_, s) => why E F.body s
      | none => "enter"
    | none => "not in the program"

partial def first (call : String → List NistP.Edge.Val → M NistP.Edge.Val) (c : Code) (s : State) : String :=
  match c with
  | .seq a b => match eval call 100000000 a s with
    | some (.ok _, t) => first call b t
    | _ => first call a s
  | .scope x (.num n) al b => match (do assign x (← birth n al) : M Unit) s with
    | some (_, t) => first call b t
    | none => "scope"
  | c => ((toString (repr c)).take 900).toString ++ s!" {(repr s.vars).pretty.take 600}"

partial def traced (P : Program) (f : String) (args : List NistP.Edge.Val) : M NistP.Edge.Val := fun s =>
  match P.funcs.lookup f with
  | none => dbgTrace s!"no {f}" fun _ => none
  | some F =>
    let t := { s with vars := args.toArray ++ Array.replicate (F.vars - F.params) .unset }
    match (closing s.mem.size (fun _ => s.vars) <| tryCatch (do let _ ← eval (traced P) 100000000 F.body; pure .unset) fun | .ret v => pure v | _ => stuck) t with
    | none => dbgTrace s!"stuck in {f}: {first (run P (fun _ _ _ => none) 1000000) F.body t}" fun _ => none
    | r => r

def main (args : List String) : IO UInt32 := do
  let how :: sw :: dump :: jobs :: dir :: only := args | return 2
  let D := Dump.parse (← IO.FS.readFile dump)
  let load (l : List String) := l.mapM fun (n : String) => do pure (n, ← IO.FS.readFile s!"{dir}/{n}")
  let more := if (sw.splitOn "!__ELF__").length > 1 then [] else if (sw.splitOn "aarch64").length > 1 then ["neon.c"] else ["ifma.c", "avx2.c"]
  let units ← load (["machine.c", "modulus.c", "p384.c", "p521.c"] ++ more ++ ["formulas.c", "comb.c", "layouts.c", "windows.c", "curve.c"])
  let heads ← load ["machine.h", "fastp.h", "words.h", "comb.h", "routines.h", "chains.h", "public.h"]
  let sys ← ["builtin.h", "stddef.h", "stdint.h", "string.h"].mapM fun (n : String) => do pure (s!"<{n}>", ← IO.FS.readFile s!"NistP/Edge/include/{n}")
  let read (driver : String) := do pure (← IO.ofExcept (C.reading (C.switches sw) (units ++ ("driver.c", driver) :: heads ++ sys) (units.length + 1))).prog
  if how == "init" then
    let t0 ← IO.monoMsNow
    let P ← read ""
    let m : Mem := (P.data.map fun d => (⟨(d.2.flatMap Init.cells).toArray, false, d.1, none⟩ : Block)).toArray.push ⟨.replicate (8 * curveWords) .unset, true, 8, none⟩ |>.push ⟨.replicate 80000 .unset, true, 8, none⟩
    match run P (fun _ _ _ => none) 100000000 "fastp_init" [.ptr ⟨P.data.length, 0, (8 * curveWords), 0⟩, .ptr ⟨P.data.length + 1, 0, 80000, 0⟩, .int D.form.bits, .int 0] ⟨#[], m, []⟩ with
    | some (_, s) => IO.println s!"ends {s.seen.length} {(← IO.monoMsNow) - t0}"
    | none => IO.println s!"stuck {(traced P "fastp_init" [.ptr ⟨P.data.length, 0, (8 * curveWords), 0⟩, .ptr ⟨P.data.length + 1, 0, 80000, 0⟩, .int D.form.bits, .int 0] ⟨#[], m, []⟩).isSome}"
    return 0
  if how == "head" then      -- the words before the tables of G, with machines that do nothing
    let P ← read ""
    let n := P.data.length
    let m : Mem := (P.data.map fun d => (⟨(d.2.flatMap Init.cells).toArray, false, d.1, none⟩ : Block)).toArray.push ⟨.replicate (8 * curveWords) (.byte 0), true, 8, none⟩ |>.push ⟨.replicate 80000 (.byte 0), true, 8, none⟩
    let some (_, s) := run P (fun _ _ m => some (.int 0, m)) 100000000 "fastp_init_with" [.ptr ⟨n, 0, (8 * curveWords), 0⟩, .ptr ⟨n + 1, 0, 80000, 0⟩, .int D.form.bits, .int only.head!.toNat!, .int (only.getD 1 "0").toNat!] ⟨#[], m, []⟩ | discard <| pure (traced P "fastp_init" [.ptr ⟨n, 0, 8 * curveWords, 0⟩, .ptr ⟨n + 1, 0, 80000, 0⟩, .int D.form.bits, .int only.head!.toNat!] ⟨#[], m, []⟩).isSome; return 1
    let word (i k : Nat) := ((decode (s.mem.read ⟨n, 0, (8 * curveWords), i⟩ k)).bind (·.nat)).getD 0
    IO.println (" ".intercalate ((List.range (256 + word (8 * 179 + 4 * 28) 4)).map fun i => String.ofList (Nat.toDigits 16 (word (8 * i) 8))))
    return 0
  let runs := (List.range D.programs.length).map D.run
  let image ← if how == "calls" then IO.FS.readFile only.head! else pure ""
  let head := ((image.splitOn "\n").head!.splitOn " ").map hex
  let calls := if how == "calls" then [(only[1]!.toNat!, only[2]!.toNat!)] else []
  let P ← read (if how == "calls" then Text.caller D head calls else Text.driver D.form.bits runs)
  let B := Text.base P
  let (fns, js) := Text.parseJobs (← IO.FS.readFile jobs)
  let mut T : Table := fns.map fun _ => none
  let mut sums := []
  let mut bad := 0
  for j in js do
    if how == "units" then
      if (fnAt T j.sum.id).isNone then T := T.set j.sum.id (extract B sums j.sum)
      if !checkJob B T sums j then bad := 1; IO.eprintln s!"FAILED {fns[j.sum.id]!} {repr j.sum.params}: {(explain (B.env sums j.sum []) j.sum).take 1500}"
    sums := sums ++ [j.sum]
  if how == "units" then
    let Q := (← IO.ofExcept (C.reading (C.switches sw) (("parts.c", ← IO.FS.readFile (only.head! ++ ".c")) :: units ++ heads ++ sys))).prog
    let (names, parts) := Text.parseJobs (← IO.FS.readFile (only.head! ++ ".jobs"))
    let more := names.zip (parts.map fun j => (extract (Text.base Q) [] j.sum).bind (flatten .nil 0))
    for (n, f) in more do if f.isNone then IO.eprintln s!"FAILED {n}"
    IO.FS.writeFile (jobs ++ ".fn") (String.join ((fns.zip T ++ more).zipIdx.map fun ((n, f), i) => fnText i n (f.getD default)))
    return bad
  let todo := if how == "calls" then calls.flatMap fun (a, n) => (Expect.paths (Expect.api unit D.consts a n)).map (Text.entry D a n, ·) else runs.zipIdx.map fun (r, i) => (Text.whole r i 0, [])
  for (u, π) in todo do
    let t0 ← IO.monoMsNow
    let E := pathEnv P Text.rules sums u π
    match pathFn E u 1000000 with
    | none => IO.eprintln s!"FAILED {u.name} {π}: {(explain E u).take 2500}"
    | some g =>
      let raw := g.body.filter fun | .op .. | .sel .. | .assert _ => true | _ => false
      IO.println s!"{u.name} {π}: {g.body.length} statements, {raw.length} operations {(raw.take 3).map stmtText}, {(← IO.monoMsNow) - t0} ms"
  return bad
