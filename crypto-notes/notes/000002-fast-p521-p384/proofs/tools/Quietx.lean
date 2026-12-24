import NistP.Edge.ReadC
import NistP.Edge.Switches
import NistP.Edge.QuietFind
/-! quietx SWITCHES FAR ENTRIES FILE.. [-- FILE..]: the verdict of the checker of constant time on the entries (names with commas; all if empty).
With a second list of files, the text is changed: the plan for the first text, a plan that is searched anew, and their verdicts.  Not trusted. -/
open NistP.Edge NistP.Edge.Q

def readC (sw : String) (paths : List String) : IO Program := do
  let files ← paths.mapM fun (p : String) => do pure (C.fileName p, ← IO.FS.readFile p)
  (·.prog) <$> IO.ofExcept (C.reading (C.switches sw) files)

def names (s : String) : List String := (s.splitOn ",").filter (· != "")

def main (args : List String) : IO UInt32 := do
  let sw :: far :: es :: paths := args | return 2
  let (first, second) := paths.span (· != "--")
  let P ← readC sw first
  let far := names far
  let wide := widest P far [] sponge (if es == "" then P.funcs.map (·.1) else names es)
  let (K, _) := find P far [] sponge wide []
  let passes (P : Program) (K : Plan) := K.ok P && wide.all fun e => K.enters P e.1 e.2
  if second.isEmpty then
    IO.println s!"{P.funcs.length} functions, {wide.length} quiet, checked {passes P K}"
    for (f, e) in (find P far [] sponge ((if es == "" then P.funcs.map (·.1) else names es).map (·, []))).2 do IO.println s!"refused {f}: {e}"
    for (f, s) in wide do IO.println s!"quiet {f} {s}"
    -- forged plans: a secret variable called public, one at a time
    let mut (forged, taken) := (0, 0)
    for ((k, l), i) in K.sigs.zipIdx do
      let some (_, F) := P.funcs.find? (key ·.1 == k) | continue
      for x in (List.range F.vars).filter (fun x => l.head!.vars >>> (4 * x) % 16 == 0) |>.take 3 do
        let s := { l.head! with vars := l.head!.vars + 2 * 16 ^ x }
        forged := forged + 1
        if s.fits P { K with sigs := K.sigs.set i (k, s :: l.tail) } F then taken := taken + 1; IO.println s!"forged plan taken: {x} of {(P.funcs.find? (key ·.1 == k)).map (·.1)}"
    IO.println s!"{forged} forged plans, {taken} taken"
  else
    let P' ← readC sw second.tail
    let (K', bad) := find P' far [] sponge wide []
    IO.println s!"old plan {passes P' K}, new plan {passes P' K'}: {bad.head?.map (·.2)}"
  return 0
