import tools.CappedAdvice
/-! CheckCapped DIR: runs capOk, the first hypothesis of cap_end, on the block data DIR/k, the circuits DIR/c.ID and their key DIR/key. With a further argument, it also prints the four tests of each circuit. -/
open Tools CompiledCircuits CompiledCircuits.Cfg
def main (args : List String) : IO Unit := do
  let dir := args.head!; let c := Tools.net; let file := fun (x : String) (i : Nat) => s!"{dir}/{x}.{i}"
  let mut B : Array ByteArray := .replicate 9 .empty; let mut F : Array Ad := .replicate 9 noAd; let mut A := Array.replicate 9 (({} : Std.HashMap String Ad), (⟨id, id⟩ : HiddenVerifierText.Map))
  for i in ids7 do
    B := B.set! i (← IO.FS.readBinFile (file "c" i)); A := A.set! i (← read partAdvice (file "a" i))
    let (w, b, a) ← read (do pure (← many word, ← many word, ← many word)) (file "t" i); F := F.set! i (frame (c.ndC i) w b a)
  let b := fun i => B[i]!; let get := fun i s => (A.getD i ({}, ⟨id, id⟩)).1.getD s noAd
  let row := fun (s : String) k => if k < 2 then get 2 s!"{s}{k}" else get 4 s!"{s}0"
  let d : AdC := ⟨(F.getD · noAd), fun i => get i (if i = 1 then "file" else "app"), row "row", row "sig", get 1 "whole", get 1 "pure", (A.getD 1 ({}, ⟨id, id⟩)).2, free⟩
  let E := (Array.range 9).map fun i => census (b i) (capPair b i) (F.getD i noAd :: (A.getD i ({}, ⟨id, id⟩)).1.values) (if i = 1 then paths (HiddenChild.text c.child) d.hm else []); let e := fun i => E.getD i ⟨fun _ => false, [], fun _ => 0⟩
  let k ← IO.FS.readBinFile s!"{dir}/k"; let y ← read (do pure [← word, ← word, ← word, ← word]) s!"{dir}/key"
  let key := LedgerRules.BackendDecider.of4 (y.toArray.map (·.toUInt64))
  if args.length > 1 then
    IO.println s!"block data {RecursiveVerifier.ProductDecider.kOk k && LedgerRules.BackendDecider.blkEq k}, key {c.keyTop k b == LedgerRules.BackendDecider.ws4 key}"
    for i in ids7 do
      let n := capPair b i
      IO.println s!"id {i}: ranges {RecursiveVerifier.ProductDecider.cOk (b i) (zb7 i) (nb7 i)}, recursion {RecursiveVerifier.NodeText.check (c.ndC i) (b i) n (d.f i).1 (d.f i).2}, application {c.app7 d (b i) n i}, counters {RecursiveVerifier.CounterCensus.cenN (c.ndC i) (d.f i).2 (b i) n (e i)}"
  IO.println s!"capOk {c.capOk k b d e key}"
