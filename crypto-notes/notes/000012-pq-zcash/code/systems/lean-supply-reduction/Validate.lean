import ChainFile
import Validator.ValidatorParts.Validator
import Validator.ValidatorParts.Load
/-! validate CHAIN [FILES]: theV on a chain file with one branch and one proof type, block by block (after_snoc).
Without FILES, only the tests that read no proof. The files are those of the validator in lean-validator-trust, read by its loaders.
TESTED: the files passed in another run, and their tests are skipped. -/
open ByteValidator hiding IO
open Native CodeLoaders
def filesOf (b : Branch) (l : List ByteArray) : Files Lib := let x := fun i => l.getD i .empty; let m := fun o n => slice (x 0) o n
  let it := items (x 1) 67; let full := pfile (x 2); let fo := (full.recl + 63) / 64 * 4
  ⟨⟨[(b.Ks.headD 0, m 208 32)]⟩, ⟨b.rules.toArray⟩, m 304 32, m 272 32, tables (it.getD 0 .empty),
    ⟨progOf (pfile (x 3)) full.W.size fo it 19, progOf full full.W.size fo it 3, apTab (it.getD 1 .empty) (m 32 144)⟩⟩
def main (a : List String) : IO UInt32 := do
  let f ← readChain (a.headD ""); let g ← getOracle
  let [b] := f.brs | IO.println "more than one branch"; return 2
  if f.start ≠ 0 ∨ b.stage ≠ "Q" ∨ b.Ks.length ≠ 1 then IO.println "not a chain of the first stage with one type, from an empty start"; return 2
  let r := (b.rules.getD · 0); let c : Cfg := ⟨f.pid, r 0, r 1, r 2, r 3, b.bd, r 6, r 8⟩
  match a.tail with
  | [d] =>
    let fl := filesOf b (← branchFiles d b.bd); let co := coins (← freshSeed); let tested := (← IO.getEnv "TESTED").isSome
    let (v, u) ← timed fun _ => if tested then (LS.init c g).map (⟨·, .init, ⟨[], []⟩, []⟩) else VS.init theM c fl g co
    IO.println s!"files {v.isSome} {u} ms"
    let some v := v | return 1
    replay f v (fun v x => (v.step theM c fl g x).map ({· with R := ⟨[], []⟩, last := []})) (·.m.hh) fun _ => false
  | _ =>
    let net : Net := ⟨b.Ks.map (·, zero 32)⟩
    let some s := LS.init c g | throw (.userError "no start")
    replay f (s, MS.init) (fun v x => do
      let z ← orE "ledger" (v.1.step c net g x)
      return (z.1, ← more c net ⟨b.rules.toArray⟩ g v.1 z.1 v.2 x z.2)) (·.2.hh) proofReason
