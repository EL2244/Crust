import RowTerms
/-! What the two drivers share. -/
namespace Driver
def hex (l : List TowerField.K) : String := String.join (l.flatMap fun x => (List.range 16).map fun i => String.singleton (Nat.digitChar (x.toNat >>> (8 * (i / 2) + 4 - 4 * (i % 2)) % 16)))
/-- advice that is made when a part first needs it -/
unsafe def later {α : Type} (x : Unit → IO α) : Thunk α := .mk fun _ => match unsafeIO (try x () catch e => IO.eprintln e; IO.Process.exit 2) with
  | .ok r => r
  | .error _ => unsafeCast ()
def part (name : String) (f : Unit → Bool) : String × (Unit → Bool) := (name, f)
def named (names : List String) (l : Unit → List (Unit → Bool)) : List (String × (Unit → Bool)) := names.zipIdx.map fun x => (x.1, fun _ => ((l ())[x.2]?.map (· ())).getD false)
def sideNames : List String := ["wires", "formats", "link.c2", "link.c3", "link.c4", "link.c5", "row.agree", "row.layout", "link.idle1", "link.idle2", "row.idle1", "row.idle2"]
/-- runs the named parts, or all of them -/
def run (parts : List (String × (Unit → Bool))) (want : List String) : IO UInt32 := do
  let mut ok := true
  for w in if want.isEmpty then parts.map (·.1) else want do
    let some (p : Unit → Bool) := parts.lookup w | throw (.userError s!"no part {w}")
    let t0 ← IO.monoMsNow; let r ← IO.lazyPure p
    IO.println s!"{w}: {r}"; IO.eprintln s!"{w}: {(← IO.monoMsNow) - t0} ms"; (← IO.getStdout).flush
    ok := ok && r
  IO.Process.exit (if ok then 0 else 1)
end Driver
