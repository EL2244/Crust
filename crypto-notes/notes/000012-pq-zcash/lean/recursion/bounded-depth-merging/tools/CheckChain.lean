import tools.CappedAdvice
import RecursiveVerifier.ClosedSealTest
/-! CheckChain DIR: tests the second and third hypotheses of cap_end on the blocks in DIR/chain (for each: two header words, length, bytes), with the files that CheckCapped reads.
    The transparent pool is a stand-in that allows every mint. Each block proof is also tried with one bit changed, and on the list without its first bundle. -/
open Tools CompiledCircuits CompiledCircuits.Cfg LedgerRules LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows
def pool : LaneB W4 := ⟨Unit, Unit, (), fun _ _ _ _ _ => pure (), id, fun _ _ => (), fun _ => .z⟩
instance {ch : List (Blk W4 × List (Mt W4))} : Decidable (Safe.Fresh ch) := by unfold Safe.Fresh OneUse; infer_instance
/-- blocks, newest first -/
def replay (o P Hs sch L Lb Ck) : (xs : List (((W4 × W4) × W4) × Bytes × Bytes)) → Option {r : _ × _ // AcceptedN o P Hs sch L Lb Ck xs r.1 r.2}
  | [] => some ⟨(_, _), .nil⟩
  | x :: l => (replay o P Hs sch L Lb Ck l).bind fun r => match e : checkNode (P.re (sch r.1.2.1.n).1) o (Hs.re (sch r.1.2.1.n).2) (L r.1.2.1.n) Lb (Ck r.1.2.1.n) r.1.2 x.1 x.2.1 x.2.2 with
    | .ok (_, _) => some ⟨(_, _), .cons r.2 e⟩ | .error _ => none
def main (args : List String) : IO Unit := do
  let dir := args.head!; let c := Tools.net; let w4 : Rd W4 := do pure (BackendDecider.of4 #[(← word).toUInt64, (← word).toUInt64, (← word).toUInt64, (← word).toUInt64])
  let B ← (Array.range 9).mapM fun i => if i ∈ ids7 then IO.FS.readBinFile s!"{dir}/c.{i}" else pure .empty
  let k ← IO.FS.readBinFile s!"{dir}/k"; let key ← read w4 s!"{dir}/key"; let y ← IO.FS.readBinFile s!"{dir}/chain"
  let mut xs := []; let mut i := 0
  while i < y.size do
    let (u, v, n) := (((do pure (← w4, ← w4, ← word) : Rd _).run (y.extract i (i + 72))).run 0).1
    xs := (((u, v), W4.z), [], (y.extract (i + 72) (i + 72 + n)).toList) :: xs; i := i + 72 + n
  if h : c.next c = true then
    let o := opsQuadK c.nt c.chid c.chid QuadByteHash.p12; let F := fam (cs := fun _ => c) (fun _ => h) QuadByteHash.p12
    match replay o c.P (c.dial.h c.P) F.sch (fun _ => {}) pool (fun _ _ _ => true) xs with
    | none => IO.println "refused"
    | some r =>
      IO.println s!"{xs.length} blocks accepted, ids fresh {decide (Safe.Fresh r.1.1)}"
      for q in (stamps F.at' (xs.map (·.2.2)) r.1.1).reverse do
        let t := c.sealC k (B[·]!) key o (F.at' q.1)
        IO.println s!"block {q.1}: {q.2.1.length} bundles, proof accepted {t q.2.1 q.2.2}; altered {t q.2.1 (q.2.2.modify 4000 (· ^^^ 1))}; for a shorter list {t q.2.1.tail q.2.2}"
