import tools.Checks
import RecursiveGate.RegistryTestEnd
import LedgerRules.DefaultMemo
/-! Check DIR: runs mixAll, the test that rec_chainP assumes, on a table with one row, for the circuit files with Serve, Join and Derive. -/
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
open CompiledCircuits CompiledCircuits.Cfg LedgerRules.ChainCircuits TowerProofs Tools
/-! Advice for the proof tower, which this row does not read. -/
deriving instance Inhabited for Prog, Lay, CompiledCircuits.Adv, AdTop, HiddenVerifierText.Map, SliceQuantum.AdF
instance : Inhabited (SlotProgramsModel.Adv Unit) := ⟨⟨default, default, default⟩⟩
instance : Inhabited (SliceQuantum.AdL Unit Unit) := ⟨⟨default, default, default, default, default, default, default, default, default⟩⟩
instance : Inhabited (ByteImages.ListProofImage.Ad Unit) :=
  ⟨⟨⟨default, default, default, default, fun _ => (.inr ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, []), default, default, default, default, default, default, default⟩,
    default, default, default, default, default, default, default⟩⟩
def main (a : List String) : IO UInt32 := do
  let (c, S) ← setting a.head!; let x ← load (c := c) a.head!; let k := x.key
  let row : Ln3 Unit Unit Unit := (0, ⟨c, ⟨k.a.toBitVec, k.b.toBitVec, k.c.toBitVec, k.d.toBitVec⟩, 4095, .empty, default, default, default, default, id⟩, default, default)
  let K : PS W4 := ⟨0, 0, 0, 0, fun _ => [], fun _ => true, fun _ m => ([], m), fun k _ => k.1, fun x _ => x, fun _ => 0, fun _ _ => true⟩
  let g := RecursiveGate.RootCheck.rgy k x.z.k (DerivationTables.reg x.z.b) 65 11
  let r := mixAll row [] (fun _ => none) (fun _ => g) (fun _ => ⟨.recSig, 16, false, false, [(vsDf K, true)]⟩) (ps1 K) 8 8192 {} (fun _ => S) (fun _ => x.z) (fun _ => x.ct) (fun _ => x.sv) (fun _ => x.a)
  IO.println s!"mixAll {r}"
  pure (if r then 0 else 1)
