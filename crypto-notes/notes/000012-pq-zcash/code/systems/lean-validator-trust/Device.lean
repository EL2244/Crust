import Oracle
import Acceptance.WalletRows.Payer
import Hiding.Code.BodyChecks
/-! device TRIALS: the theorem's device (press, mode 0) against the prototype's approvals.
A trial is hm 144 | ty, tn, z, k, m 32 each | aux 96 | g 4 | stub 180 | length 4 | wire. -/
open ByteValidator hiding IO
open Native
def luck : Luck := ⟨wdOf _ [], wdOf _ [], wdOf _ [], wdOf _ [], fun _ => wdOf _ [], fun _ => wdOf _ [], fun _ _ => wdOf _ []⟩
def trial (g : Log) (b : ByteArray) (o : Nat) : Bool := let s := fun i n => slice b (o + i) n
  let hm := s 0 144; let ty := s 144 32; let z := s 208 32; let k := s 240 32; let m := s 272 32; let i := natAt b (o + 400) 4
  let q : Req 1 := ⟨0, .ofNat _ i, wdOf 32 ty, wdOf 32 k, wdOf 32 m, wdOf 96 (s 304 96)⟩
  (press (devOf hm) 0 hm z (s 176 32) (vk z) luck q (wireQ ty m i (lk hm k (vk z)))).run g == some (s 404 180, s 588 (natAt b (o + 584) 4))
partial def starts (b : ByteArray) (o : Nat) : List Nat := if b.size ≤ o then [] else o :: starts b (o + 588 + natAt b (o + 584) 4)
def main (a : List String) : IO UInt32 := do
  let b ← IO.FS.readBinFile (a.headD ""); let g ← getOracle
  let (r, t) ← timed fun _ => ((starts b 0).map fun o => Task.spawn fun _ => trial g b o).map Task.get
  IO.println s!"trials {r.length}, stub and wire equal in {r.count true}"; IO.eprintln s!"{t} ms"
  return if r ≠ [] ∧ r.all id then 0 else 1
