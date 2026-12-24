import Advice.Leaf
import Advice.Top
import FreeLane.FixedLaneInterface
/-! check IMAGE ADVICE : runs the test okM on a circuit file with the signature lane, part by part and then whole. -/
open TowerProofs TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin TowerProofs.SliceQuantum SlotProgramsModel Advice

/-- the grinding bits of the draws, from the tags of their nonces -/
def draws (R : Raw) : List ℕ := R.op.toList.filterMap fun | .rd _ n k => if n < 16 then some (k.toNat >>> 64) else none | _ => none

def batch (I : Im) (G : List ℕ) : BatchAd :=
  let k : ReferenceVerifier.Vk := { I.v with f := TL.nF { fmtK (sec I.m 3) with ns := I.nb } }
  let lane := G.length - (k.ref.filter fun | .coin .. => true | _ => false).length
  let J := adL (sec I.m 14) G lane (k.f.gg + 3) k.f.X I.S.P.ncall I.V.P.ncall (r32 (sec I.m 16) 4)
  let (views, μ) := Views.ofProgram I.R.P.view
  let depth := fun l => TL.dpO k.f (l - 1)
  let d := decompile I.R (μ.getD · 0) I.nb depth (k.refI J)
  ⟨(d.ro.getD · []), fun l => .inl (depth l - 1), views.VT, d.body.toList, views.find, fun _ => d.V, μ, d.tape, d.stop⟩

def timed (name : String) (f : Unit → Bool) : IO Bool := do
  let t0 ← IO.monoMsNow
  let r ← IO.lazyPure f
  IO.println s!"{name}: {r}"
  IO.eprintln s!"{name}: {(← IO.monoMsNow) - t0} ms"
  pure r

def main (args : List String) : IO UInt32 := do
  let file :: dir :: rest := args | throw (.userError "check IMAGE ADVICE [parts]")
  let m ← IO.FS.readBinFile file
  let I := opn m
  let GC := (draws I.R, List.range' 2 128)
  let v := Leaf.lane I.V.P (shpLane I.m 0) (sec I.m 7) (← readAdv dir "V.leaf")
  let lf : LeafAd _ _ := ⟨fun _ => v.1, fun _ => v.2⟩
  let b := batch I GC.1
  let t ← Top.advice I dir b
  let a := join I b t
  if !rest.isEmpty then
    discard (timed "header" fun _ => hdW I.m I.R I.K I.V I.S (fdR I) I.f0)
    for (p, i) in (parts I a (lf.aL 0) t.row GC (t1 I a (pinF I lf.f))).zipIdx do discard (timed s!"part {i}" p)
    if rest.length > 1 then return 0
    discard (timed "draws" fun _ => (lane I a lf.f GC).any ((t1 I a (pinF I lf.f)).vk 0).lnOk)
    discard (timed "reference" fun _ => (lane I a lf.f GC).any (okI I a lf.f))
    discard (timed "set-up" fun _ => setW I)
    discard (timed "disjoint" fun _ => I.disj)
  let r ← timed "okM" fun _ => okM I a lf.f (lf.aL 0) t.row GC I.fd
  pure (if r then 0 else 1)
