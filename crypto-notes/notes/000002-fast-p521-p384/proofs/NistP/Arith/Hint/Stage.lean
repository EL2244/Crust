import NistP.Arith.Hint.Text
import NistP.Arith.Hint.Given
import NistP.Arith.CertData
import NistP.Arith.SlpEquivFind
/-!
# The tool behind `stage.py` (not trusted)

Chains as text: `chain NAME N`, then for each formula `app N`, `line E`.., `outs I..`, `arg E`..;
then `res E`.. and `end`.
-/
namespace NistP.Arith.Hint
open Isa NistP.Word Isa.Word

def parseChains (text : String) : Except String (List (String × Chain × List (List Bool))) := do
  let mut res := []
  let mut n := ""
  let mut kp : List (List Bool) := []
  let mut c : Chain := default
  let upd (c : Chain) (k : Slp × List NistP.Expr → Slp × List NistP.Expr) : Chain :=
    { c with apps := c.apps.dropLast ++ [k c.apps.getLast!] }
  for line in text.splitOn "\n" do
    match (line.splitOn " ").filter (· ≠ "") with
    | [] => pure ()
    | ["chain", a, k] => n := a; c := ⟨← parseNat k, [], []⟩; kp := []
    | ["app", k] => c := { c with apps := c.apps ++ [(⟨← parseNat k, [], []⟩, [])] }; kp := kp ++ [[]]
    | "flags" :: r => kp := kp.dropLast ++ [r.map (· == "1")]
    | "line" :: r => let e := (← parseExpr r).1; c := upd c fun (s, a) => ({ s with lines := s.lines ++ [e] }, a)
    | "outs" :: r => let o ← r.mapM parseNat; c := upd c fun (s, a) => ({ s with outs := o }, a)
    | "arg" :: r => let e := (← parseExpr r).1; c := upd c fun (s, a) => (s, a ++ [e])
    | "res" :: r => c := { c with outs := c.outs ++ [(← parseExpr r).1] }
    | ["end"] => res := (n, c, kp) :: res
    | l => throw s!"bad line {l}"
  pure res

/-- `stagex FUNCTIONS SPECS CHAINS DIR [NAME..]`: writes DIR/NAME.cert and DIR/NAME.spec. -/
def stageCli (args : List String) : IO UInt32 := do
  let fnFile :: specFile :: chFile :: dir :: only := args | IO.eprintln "stagex FUNCTIONS SPECS CHAINS DIR [NAME..]"; return 2
  let t ← IO.ofExcept (parseTable (← IO.FS.readFile fnFile))
  let jobs ← IO.ofExcept (parseJobs (← IO.FS.readFile specFile))
  let chains ← IO.ofExcept (parseChains (← IO.FS.readFile chFile))
  let mut done : List (String × Nat × Spec) := []
  let mut bad := 0
  for j in jobs do
    let some i := t.findIdx? (·.1 == j.fn) | throw (IO.userError s!"no function {j.fn}")
    let some f := t[i]!.2 | throw (IO.userError s!"no body for {j.fn}")
    if !only.isEmpty && !only.contains j.name then
      if ← System.FilePath.pathExists s!"{dir}/{j.name}.spec" then
        let old ← IO.ofExcept (parseJobs (← IO.FS.readFile s!"{dir}/{j.name}.spec"))
        done := (j.name, i, old[0]!.spec) :: done
      continue
    let calls := j.uses.filterMap (done.lookup ·)
    let t0 ← IO.monoMsNow
    let pr := (fnFile.dropEnd 2).toString ++ "probes"
    let mut limbs : Std.HashSet Nat := {}
    if ← System.FilePath.pathExists pr then
      for l in (← IO.FS.lines pr) do
        if let "probe" :: n :: _ :: _ :: ws := l.splitOn " " then
          if n == j.fn then for w in ws do if w.startsWith "n" then if let some k := (w.drop 1).toString.toNat? then limbs := limbs.insert k
    let verbose := (← IO.getEnv "ARITH_V").isSome
    let signed := (← IO.getEnv "ARITH_SIGNED").isSome
    let attempt := fun (o : Opts) =>
      if j.given then searchGiven { j.spec with prog := flattenChain (chains.lookup j.name).get!.1 } calls (tableFn t) f { o with verbose, signed, plain := true }
      else search j.spec j.infer calls (tableFn t) f { o with limbs, verbose, signed }
    let good := fun (r : Except String Result) => match r with | .ok r => r.complete | .error _ => false
    let first := attempt j.opts
    -- short functions get other settings, too
    let others := if good first || f.body.length > 1500 then [] else
      [{ j.opts with lowAtomise := if j.opts.lowAtomise = 6 then 100000 else 6 }, { j.opts with keepInputs := true }, { j.opts with patience := 40 },
       { j.opts with patience := 40, ends := true }, { j.opts with lpLong := 4 }]
    match (others.findSome? fun o => let r := attempt o; if good r then some r else none).getD first with
    | .error e => bad := bad + 1; IO.println s!"{j.name}: FAILED (search): {e.take 3000}"
    | .ok r =>
      let t1 ← IO.monoMsNow
      let ok := r.complete && checkIf r.spec (j.opts.zero.map (·, ⟨-1, 0⟩)) calls f r.cert r.final
      IO.FS.writeFile s!"{dir}/{j.name}.spec" (jobText j r.spec)
      let t2 ← IO.monoMsNow
      if !ok then
        for l in r.log.extract 0 6 ++ r.log.extract (max 6 (r.log.size - 2)) r.log.size do IO.println s!"  {l.take 400}"
        bad := bad + 1; IO.println s!"{j.name}: NOT PROVED (words)"; continue
      done := (j.name, i, r.spec) :: done
      let (ch, kp) := (chains.lookup j.name).getD (r.spec.prog.chain, [])
      let plain := (chains.lookup j.name).isNone
      let h := if plain then {} else EquivFind.find r.spec.m r.spec.prog ch kp
      let c : Cert := ⟨r.spec.prog, r.cert, r.final, h⟩
      let txt := (Lean.toJson c).compress
      IO.FS.writeFile s!"{dir}/{j.name}.cert" txt
      let ok := if plain then (Cert.ofText txt).checkWords r.spec.m r.spec.inp r.spec.out calls f
        else (Cert.ofText txt).checkIf r.spec.m r.spec.inp r.spec.out (j.opts.zero.map (·, ⟨-1, 0⟩)) calls f ch
      let t3 ← IO.monoMsNow
      if ok then IO.println s!"{j.name}: PROVED ({f.body.length} statements, {r.cert.length} commands, {txt.length} bytes; search {t1 - t0} ms, check {t2 - t1} ms, formulas {t3 - t2} ms)"
      else
        bad := bad + 1
        IO.println s!"{j.name}: words proved, FORMULA DIFFERS; terms and degree by line: {EquivFind.report r.spec.m r.spec.prog ch kp}"
        IO.println (EquivFind.explain r.spec.m r.spec.prog ch kp)
  pure (if bad = 0 then 0 else 1)

end NistP.Arith.Hint
