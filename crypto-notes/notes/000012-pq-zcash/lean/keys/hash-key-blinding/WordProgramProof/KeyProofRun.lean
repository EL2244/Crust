import WordProgramProof.KeyProofProgram
import WordProgramProof.VerifierText
import TowerProofs.LeafVerifierTranscript
import TowerProofs.KeccakMachineWords
import Std.Data.HashMap
/-! A TEST (run, not proved): the verifier of the theorems, on the hash calls that a real key proof causes. The file named has one proof a line, as tools/calls.py writes it:
the inputs of its steps, side call and opened columns, 21 lanes each, in hexadecimal. The answers are computed here. Paths from columns to roots are not read. -/
open TowerProofs TowerProofs.SlotPrograms TowerProofs.ReferenceVerifier TowerProofs.KeccakPrograms
abbrev Lanes := Array TowerField.K
def tagOf (z : Lanes) : Nat × Nat × Nat := let t := z[20]!.toNat; (t / 2 ^ 32 % 256, t / 2 ^ 40 % 2 ^ 16, t % 2 ^ 32)
def keccak (z : Lanes) : Lanes := (TowerProofs.KeccakPerm.kL z.toList).toArray
/-- den, with shared subterms evaluated once -/
unsafe def denM (ρ : Array Q) (t : Tm) : StateM (Std.HashMap USize Q) Q := do
  let k := ptrAddrUnsafe t
  if let some x := (← get)[k]? then return x
  let x ← match t with
    | .var n => pure (ρ.getD n 0) | .con c => pure c
    | .add a b => do pure ((← denM ρ a) + (← denM ρ b)) | .sc c a => do pure (c * (← denM ρ a)) | .frob j a => do pure (sq j (← denM ρ a))
    | .view m a => do pure (Q.apl (m.getD · 0) (← denM ρ a) 128) | .div a b => do pure ((← denM ρ a) * (← denM ρ b)⁻¹)
    | .pair a b r => do pure ((← denM ρ a) * (← denM ρ b) + (← denM ρ r)) | .dot a => denM ρ a
    | _ => pure 0
  modify (·.insert k x); return x
/-- the registers, as iop fills them; none if a step is missing, leaves the chain or breaks a fixed lane -/
def registers (evs : List HI) (calls : Array Lanes) : Option (Array Q) := do
  let find := fun kind j i => calls.find? fun z => let t := tagOf z; t.1 = kind ∧ t.2.1 = j ∧ (kind = 1 ∨ t.2.2 = i)
  let mut v : Array Q := #[]; let mut cap : List Q := []; let mut n := 0; let mut last : Lanes := #[]; let mut top : Lanes := #[]; let mut sj := 0
  for h in evs do
    let step := fun (a : List (Option Q)) => do
      let z ← find 1 n 0
      guard (n = 0 ∨ z.extract 0 4 = last.extract 0 4)
      guard (a.zipIdx.all fun (c, i) => c.all (· = e z[4 + i]!))
      pure (rdz (z.getD · 0) a 4, keccak z)
    match h with
    | .cap a => let (m, y) ← step a; cap := cap ++ m; last := y; top := y; n := n + 1
    | .stm k => v := v ++ cap.take k
    | .step a _ => let (m, y) ← step a; v := v ++ m ++ y.map e; last := y; n := n + 1
    | .seed _ => let z ← find 4 sj 0; guard (z.extract 0 4 = top.extract 0 4); v := v ++ (keccak z).map e; sj := sj + 1
    | .qry x r nw .. => let z ← find 2 0 (I x (lo (v.getD r 0)) 0); v := v ++ (z.extract 0 nw).map e
    | _ => none
  pure v
unsafe def main (args : List String) : IO Unit := do
  let evs := chainShape.evs chainProg; let cks := chainShape.cks chainProg
  for l in ← IO.FS.lines args.head! do
    let name :: other :: w := l.splitOn " " | continue
    let w := (w.map fun x => BitVec.ofNat 64 (x.foldl (fun n c => 16 * n + if c.isDigit then c.toNat - 48 else c.toNat - 87) 0)).toArray
    let ok := (registers evs ((Array.range (w.size / 21)).map fun i => w.extract (21 * i) (21 * i + 21) ++ #[0, 0, 0, 0])).any fun ρ =>
      ((cks.allM fun (i : Ins) => match i with | .chk t => (fun x => decide (x = 0)) <$> denM ρ t | .nz t => (fun x => decide (x ≠ 0)) <$> denM ρ t | _ => pure true).run {}).1
    IO.println s!"{name} {other} {if ok then "accepted" else "refused"}"
