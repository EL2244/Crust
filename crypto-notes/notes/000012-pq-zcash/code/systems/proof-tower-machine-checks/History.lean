import Advice.CircuitText
import LedgerRules.HiddenChildClosedTest
import TowerChecks.PlainFromModel
/-! history id : the chain id of the test parameters and the history proof's format constant, in hex.
history verify FILE.. : evaluates Lean's verifier of the history proof, with real BLAKE3, on the values of its variables (one word each, by number). -/
open CompiledCircuits TowerField Advice.CircuitText

def hex (l : List K) : String := String.join (l.flatMap fun x => (List.range 16).map fun i => (Nat.toDigits 16 (x.toNat >>> (8 * (i / 2) + 4 * (1 - i % 2)) % 16)).asString)

/-- the values of the registers of p -/
def evaluate (p : Prog) (ρ : Env) : Array (List K) := p.ops.foldl (init := #[]) fun R o => R.push (match o with
  | .app o a => sem ρ o (a.map (R[·]!.getD 0 0))
  | .out j r => [R[r]!.getD j 0])

def main (args : List String) : IO UInt32 := do
  let c := Kit.c4
  match args with
  | ["id"] => IO.println (hex (c.child.chid.map (.ofNat 64))); IO.println (hex (HiddenChild.fd c.child)); pure 0
  | "verify" :: files =>
    let p := (toProg c.H []).1; let names := (HiddenChild.run c.child true).z.toList.map (·.1)
    for f in files do
      let b ← IO.FS.readBinFile f
      let R := evaluate p ⟨fun i => (word b i).toBitVec, realC, fun _ _ => []⟩
      let bad := ((p.zs.zip names).filter fun x => R[x.1]!.getD 0 0 ≠ 0).map (·.2)
      IO.println s!"{(System.FilePath.mk f).fileName.getD f}: {if bad.isEmpty then "accepted" else s!"refused {bad.eraseDups}"}"
    pure 0
  | _ => throw (.userError "history id | verify FILE..")
