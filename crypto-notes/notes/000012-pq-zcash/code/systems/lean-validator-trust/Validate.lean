import ChainFile
import Acceptance.WalletRows.Payer
/-! validate CHAIN [FILES]: the validator of theM on a chain file, block by block (after_snoc). Without FILES, only the tests that read no proof.
READY: also the payer's test of the files. TESTED: the files passed in another run, and their tests are skipped. LEAVE: branches of the second stage are left out of the record. -/
open ByteValidator hiding IO
open Native
def cfgOf (f : ChainFile) : Cfg := let z := f.brs.map fun b => Br.mk b.t0 b.bd (b.rules.getD 6 0) (b.rules.getD 8 0); let r := fun i => (f.brs.head?.map (·.rules.getD i 0)).getD 0
  ⟨f.pid, r 0, r 1, r 2, r 3, z.headD ⟨0, [], 0, 0⟩, z.tail⟩
def ledgerOnly (f : ChainFile) (g : Log) : IO UInt32 := do
  let c := cfgOf f; let net : Net := ⟨f.brs.map (·.Ks.map (·, zero 32))⟩
  let some s := LS.init c g | throw (.userError "no start")
  replay f (s, MS.init) (fun v b => do
    let r ← orE "ledger" (v.1.step c net g b)
    return (r.1, ← more c net ⟨((f.brs.map (·.rules)).getD r.2.br []).toArray⟩ g v.1 r.1 v.2 b r.2)) (·.2.hh) proofReason
def whole (f : ChainFile) (d : String) (g : Log) : IO UInt32 := do
  let c := cfgOf f; let raws := Raws.of (← f.brs.flatMapM fun b => branchFiles d b.bd); let r := coins (← freshSeed); let nf := raws.load
  let tested := (← IO.getEnv "TESTED").isSome
  let (a, t) ← timed fun _ => (raws.check c g).isSome
  let (v, u) ← timed fun _ => if !a then none else if tested then (LS.init c g).map (⟨·, .init, ⟨[], [], []⟩, []⟩) else VS.init theM c nf g r
  IO.println s!"set-up {a} {t} ms, files {v.isSome} {u} ms"
  let some v := v | return 1
  if (← IO.getEnv "READY").isSome then IO.println s!"ready {theZ.ready c (← f.brs.flatMapM fun b => branchFiles d b.bd) r}"
  replay f v (fun v b => (v.step theM c nf g b).map ({· with R := ⟨[], [], []⟩, last := []})) (·.m.hh) fun _ => false
def main (a : List String) : IO UInt32 := do
  let f ← readChain (a.headD ""); let g ← getOracle
  let f := if (← IO.getEnv "LEAVE").isSome then {f with brs := f.brs.filter (·.stage = "Q")} else f
  if f.start ≠ 0 ∨ a.tail = [] ∧ f.brs.any (·.stage ≠ "Q") then IO.println "not a chain of the first stage from an empty start"; return 2
  match a.tail with
  | [d] => whole f d g
  | _ => ledgerOnly f g
