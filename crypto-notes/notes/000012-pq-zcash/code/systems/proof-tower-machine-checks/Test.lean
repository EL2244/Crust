import Advice.Leaf
import Advice.Batch
import Advice.Top
import Advice.Circuits
import Advice.Child
import TowerChecks.PlainFromModel
import TowerBytes.LevelMargins
import LedgerRules.GradedTowerEnd
/-! test IMAGE ADVICE DIGEST [PART ..] : runs the named parts of the test, each on its own, or all of them and then the whole test.
DIGEST is the circuit digest in hex, or - for the file's own. -/
open TowerProofs TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes TowerProofs.SliceQuantum SlotProgramsModel CompiledCircuits Advice

def hexByte (s : List Char) : ByteArray := match s with
  | a :: b :: l => let d := fun (c : Char) => if c.isDigit then c.toNat - 48 else c.toNat - 87; ByteArray.mk #[.ofNat (16 * d a + d b)] ++ hexByte l
  | _ => .empty
def hexD (d : Rows.D) : String := String.join (d.l.flatMap fun x => (List.range 16).map fun i => String.singleton (Nat.digitChar (x.toNat >>> (8 * (i / 2) + 4 - 4 * (i % 2)) % 16)))

/-- runs f, and prints its verdict and time -/
def timed (name : String) (f : Unit → Bool) : IO Bool := do
  let t0 ← IO.monoMsNow
  let r ← IO.lazyPure f
  let t1 ← IO.monoMsNow
  IO.println s!"{name}: {r}"
  IO.eprintln s!"{name}: {t1 - t0} ms"
  (← IO.getStdout).flush
  pure r

/-- advice that is made when a part first needs it -/
unsafe def later {α : Type} (name : String) (x : Unit → IO α) : Thunk α := .mk fun _ =>
  let y := unsafeIO do
    let t0 ← IO.monoMsNow
    let r ← try x () catch e => IO.eprintln e; IO.Process.exit 2
    IO.eprintln s!"advice for {name}: {(← IO.monoMsNow) - t0} ms"
    pure r
  match y with
  | .ok r => r
  | .error _ => unsafeCast ()

def part (name : String) (f : Unit → Bool) : String × (Unit → Bool) := (name, f)

unsafe def main (args : List String) : IO UInt32 := do
  let file :: dir :: digest :: want := args | throw (.userError "test IMAGE ADVICE DIGEST [PART ..]")
  let m ← IO.FS.readBinFile file
  let c := Kit.c4
  if !(← timed "raw" fun _ => rawTop m) && want.isEmpty then return 1
  let I := opn m
  let pin := if digest = "-" then I.fd else GSeal.ImagePinning.d32 (hexByte digest.toList) 0
  IO.eprintln s!"bytes {m.size}, digest {hexD I.fd}"
  let lf := later "leaf" fun _ => Leaf.advice I dir
  let tp := later "batch and top" fun _ => do let b ← Batch.advice I dir; let t ← Top.advice I dir b; pure (join I b t, t)
  let circuits := later "circuits" fun _ => Circuits.advice c m dir
  let ch := later "child" fun _ => Child.advice c m dir circuits.get
  let d : Thunk Cfg.AdTop := .mk fun _ => joinCircuits circuits.get
  let t : Thunk TL := .mk fun _ => I.t0 tp.get.1 (pinF I lf.get.f)
  let names : List String := ["okN", "okBack", "renOk", "checkL", "formats"] ++ (["V", "S"].flatMap fun (j : String) => ["c2", "c3", "c4", "c5"].map fun (k : String) => j ++ "." ++ k) ++ ["t2", "u3"] ++
    ((List.range I.nf).map fun i => s!"format{i}") ++ ["disj"]
  let nth : ℕ → Unit → Bool := fun i _ => let l : List (Unit → Bool) := I.partsB tp.get.1 t.get ++ I.parts tp.get.1 lf.get.aL tp.get.2.row t.get ++ [fun (_ : Unit) => I.disj]; (l[i]?.map fun (g : Unit → Bool) => g ()).getD false
  let leaf : ℕ → ℕ → Unit → Bool := fun j i _ => (((I.lf (pinF I lf.get.f) j).norm.parts (lf.get.aL j))[i]?.map fun (g : Unit → Bool) => g ()).getD false
  let rows : Thunk (Array RowChecker.Row × Idx) := .mk fun _ => let T := table (parse (sec m 7)) 8192; (T, index T)
  let single : List (String × (Unit → Bool)) :=
    [(part "digest" fun _ => decide (I.fd = pin)), (part "hdLanes" fun _ => hdLanes m I.R I.K I.V I.S I.fdBatch I.f0), (part "headTop" fun _ => c.headTop m)] ++
    (names.zipIdx.map fun x => part x.1 (if 5 ≤ x.2 ∧ x.2 < 13 then leaf ((x.2 - 5) / 4) ((x.2 - 5) % 4) else nth x.2)) ++
    [(part "checkS" fun _ => c.check .s (sec m 17) (sec m 18) d.get.p' d.get.L' d.get.gs d.get.x'), (part "checkP" fun _ => c.checkP (sec m 6) (sec m 7) d.get.p d.get.L d.get.gh d.get.x),
     (part "checkAsk" fun _ => HiddenChild.checkAsk c.child rows.get.1 (parse (sec m 7)).NB rows.get.2.find (d.get.p.port.map (·.2)) ch.get.μ ch.get.g.1 ch.get.g.2),
     (part "words" fun _ => (List.range 55).all fun j => decide (d.get.gh.2.var (193 + j) = vr (ch.get.μ.c (193 + j)))),
     (part "okAll" fun _ => HiddenChild.okAll c.child.chid), (part "omOk" fun _ => CompiledPolyTest.omOk c.child),
     (part "flag" fun _ => (List.range' I.ns (I.nf - I.ns)).all I.fp),
     (part "setB" fun _ => setB I), (part "tie" fun _ => tie m), (part "cids" fun _ => cids I), (part "margins" fun _ => margins I), (part "okZ" fun _ => I.okZ tp.get.1 tp.get.2.z)]
  let whole : List (String × (Unit → Bool)) :=
    [(part "okBase" fun _ => okBase I tp.get.1 lf.get.f lf.get.aL tp.get.2.row pin), (part "okGraded" fun _ => okGraded I tp.get.1 lf.get.f lf.get.aL tp.get.2.row pin),
     (part "imageBase" fun _ => c.imageBase m d.get ch.get.μ ch.get.g tp.get.1 lf.get.f lf.get.aL tp.get.2.row pin), (part "imageGraded" fun _ => c.imageGraded m d.get ch.get.μ ch.get.g tp.get.1 lf.get.f lf.get.aL tp.get.2.row pin)]
  let want := if want.isEmpty then (single.map (·.1)).erase "margins" ++ ["imageBase"] else want
  let mut ok := true
  for w in want do
    let some (p : Unit → Bool) := (single ++ whole).lookup w | throw (.userError s!"no part {w}")
    let r ← timed w p
    ok := r && ok
  IO.Process.exit (if ok then 0 else 1)
