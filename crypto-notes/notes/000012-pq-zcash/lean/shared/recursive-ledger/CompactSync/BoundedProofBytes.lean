import CompactSync.SyncingNode
/-! Bounded proofs on bytes: a proof = (epoch, evidence); each body stands at the newest anchor of its epoch that its block holds; the count of anchors up to it is the cell's public bound. -/
namespace LedgerRules.ChainCircuits
abbrev StmA := List ((W4 × W4 × W4) × Nat) × List W4
variable (o : Ops W4) (P : Par) (Hs : Hist) (L : Lim) (Ln : Lane W4) (Ck : StmTop W4 × Bytes → Bool) (U : StmA → StmTop W4)
def cutsA (n : Nat) (G : GrpC) : GrpC := G.map fun g => (cutOf P 1 n g.1, [])
def entryA (G : GrpC) (r : OutC Hs Ln) (x : EntC) : Except Rej (OutC Hs Ln) := entry o P Hs L Ln Ck (cutsA P r.s.1.n G) r x
def gatherA (O : Owed) (j : Nat) : StmA := let l := (O.filter (·.1 == j)).map (·.2)
  (l.flatMap fun q => q.cells.map (·, q.table.length), (l.getLast?.map (·.table)).getD [])
def askedA (G : GrpC) (O : Owed) : List (StmTop W4 × Bytes) := G.zipIdx.map fun g => (U (gatherA O g.2), g.1.2)
/-- The sync rule for bounded proofs. stmU packs bounds behind the table. The tests on tables never bite (table_same, table_pre). -/
def fileA (G : GrpC) (s : NdC Hs Ln) (xs : List EntC) : Except Rej (OutC Hs Ln) := (xs.foldlM (entryA o P Hs L Ln Ck G) ⟨s, [], [], []⟩).bind fun r =>
  if r.owed.all (fun q => !q.2.table.isEmpty && q.2.table.isPrefixOf (gatherA r.owed q.1).2) && (askedA U G r.owed).all Ck then .ok { r with asked := askedA U G r.owed ++ r.asked } else .error .proof
/-- with depth, form, caps and lane, as fileN -/
def fileNA (Lb : LaneB W4) (deep cap : Nat) (G : GrpC) (s : St W4 (Hs.S W4) × Lb.S) (xs : List (EntC × W4 × Bytes)) : Option (OutC Hs lane_ × Lb.S) :=
  if xs.length ≤ P.E && xs.zipIdx.all fun x => !x.1.1.2.1 || (s.1.n + x.2 < deep && tightC o P L 1 (s.1.n + x.2) (cutsA P (s.1.n + x.2) G) x.1.1.2.2) then
    (fileA o P Hs L lane_ Ck U G (s.1, ()) (xs.map (·.1))).toOption.bind fun r =>
      if r.ch.length = xs.length && (r.asked.drop G.length).all (·.1.cells.length ≤ cap) then (lanes o P Lb s.2 s.1.n ((xs.map (·.2)).zip r.ch.reverse)).map (r, ·) else none
  else none
end LedgerRules.ChainCircuits
