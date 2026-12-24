import Advice.Common
import TowerBytes.LongLeafCheck
import TowerBytes.ResidentCheapFirst
/-! verify IMAGE : reads lines from standard input and prints the verdict of Lean's check on each.
leaf J PROOF          the wallet proof PROOF (item, then proof) of lane J, 0 for V and 1 for S
batch ITEMS PROOF     a batch in its transmitted form: the proof, then 66 bytes for each pair
long J PROOF          the same proof, expanded to lanes and checked in that long form
block STATEMENT PROOF a block proof; STATEMENT is two counts of 8 bytes, the items and the anchors, and the format is the least with room
frame FILE            a frame of at most 32 objects, for the resident form of the check (scoreCount)
cli ITEMS INPUT       a batch in its long form, as the block proof's program reads it
top I N LIST PROOF    a block proof in format I; LIST ends with N anchors, PROOF starts with the 32 bytes of context -/
open TowerProofs TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes TowerProofs.GSeal.ImagePinning Advice

/-- expands a wallet proof to lanes, as check does, and runs the check of the long form -/
def long (R : KeccakPrograms.ByteWires.Raw) (b : ByteArray) : Bool := open KeccakPrograms.ByteWires in
  b.size = R.rl && (ph1 b (fun ln _ => let s := ph2 R b ln; (KeccakPrograms.long R.P (s.1.getD · 0) (pub b)).run KeccakPerm.f)
    R.hop.toList (Array.replicate 102400 0) (Array.replicate R.P.ncall none)).run KeccakPerm.kL

def main (args : List String) : IO UInt32 := do
  let [file] := args | throw (.userError "verify IMAGE")
  let m ← IO.FS.readBinFile file
  unless rawTop m do throw (.userError "the file fails the test raw")
  let I := opn m
  let pre := (Array.range I.nf).map fun i => Thunk.mk fun _ => I.pre addr addr i
  let rd := fun (p : String) => IO.FS.readBinFile p
  let q := fun j => if h : j < pre.size then pre[j].get else I.pre addr addr j
  let resident : Thunk _ := .mk fun _ => I.memo addr addr (aw (W.pw I.R.P))
  let inp ← IO.getStdin
  repeat
    let line := (← inp.getLine).trimAscii.toString
    if line.isEmpty then break
    let t0 ← IO.monoMsNow
    let r ← match line.splitOn " " with
      | ["leaf", j, p] => do pure (KeccakPrograms.ByteWires.leafOk (I.kp j.toNat!) (← rd p))
      | ["batch", l, p] => do pure ((I.batch (items (← rd l)) (← rd p)).run Rows.E)
      | ["cli", l, p] => do pure ((I.cli (items (← rd l)) (← rd p)).run Rows.E)
      | ["frame", f] => do pure (I.scoreCount (I.look addr addr resident.get) 32 (← rd f))
      | ["long", j, p] => do pure (long (I.kp j.toNat!) (← rd p))
      | ["block", s, p] => do
        let s ← rd s; let n := hw s 0; let nt := hw s 1; let p ← rd p
        pure (16 + 32 * (n + nt) ≤ s.size && (I.fit 0 n).any fun i => (I.chk q (i, nt, items (s.extract 16 (16 + 32 * (n + nt))), p)).run gB)
      | ["top", i, n, l, p] => do pure ((I.chk q (i.toNat!, n.toNat!, items (← rd l), ← rd p)).run gB)
      | _ => throw (.userError line)
    IO.println s!"{line}: {r}"
    IO.eprintln s!"{(← IO.monoMsNow) - t0} ms"
    (← IO.getStdout).flush
  return 0
