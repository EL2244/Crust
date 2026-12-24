import LedgerRules.TwoLaneClaim
/-! Replaceable stamps: the node that syncs from compact evidence, on the same circuit, image and headers. -/
namespace LedgerRules.ChainCircuits
open LedgerRules.Codec
variable (o : Ops W4) (P : Par) (Hs : Hist) (L : Lim) (Ln : Lane W4) (Ck : StmTop W4 × Bytes → Bool)
/-- a block without its stamps: bodies in order, for each the number of its compact proof, the stamps' digests, mints -/
structure CBlk where
  txs : List (Body W4)
  ix : List Nat
  ds : List W4
  ms : List Mint
def cblkC : Codec CBlk := ((list 4 (bodyC P)).dep fun l => (rep l.length (le 2)).prod ((list 2 w4).prod (list 4 mintC))).map
  (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩) (fun y => (y.txs, y.ix, y.ds, y.ms)) fun _ _ => rfl
/-- the same two header words -/
def headC (s' : St W4 X) (y : CBlk) : W4 × W4 := ((s'.ancs.head?.map (·.2)).getD .z,
  blkRoot o (y.txs.map (wtxid o P · .z)) (y.ds ++ y.ms.map (mintCm o)) ((y.txs.flatMap (·.leaves)).length + y.ms.length))
/-- compact proofs of a file: (cut, evidence); the cut is a chain length -/
abbrev GrpC := List (Nat × Bytes)
abbrev Owed := List (Nat × StmTop W4)
abbrev NdC := St W4 (Hs.S W4) × Ln.S
/-- each body stands alone and names the cut of its proof, which block s.n must hold, in the body's own epoch -/
def stepC (G : GrpC) (s : NdC Hs Ln) (hd : W4 × W4) (x : Bytes) : Except Rej (NdC Hs Ln × (Blk W4 × List Mint) × Owed) :=
  match (cblkC P).parse x with
  | none => .error .parse
  | some y => match (y.ix.mapM (G[·]?.map (·.1))).bind (res s.1.ancs y.txs) with
    | none => .error .anchor
    | some k => if x.length ≤ 2 * L.body && k.all fun z => P.x z.2.1 == z.1.x.toNat then match applyL o P Hs Ln s (k.map ([·])) y.ms with
      | .error c => .error (.rule c)
      | .ok s' => if headC o P s'.1 y = hd then .ok (s', (k.map ([·]), y.ms), y.ix.zip (k.map (stmTop o P s.1 [·]))) else .error .header
      else .error .size
/-- the statement of proof j: all cells that name it, in chain order, and their table -/
def gather (O : Owed) (j : Nat) : StmTop W4 := let l := (O.filter (·.1 == j)).map (·.2); ⟨l.flatMap (·.cells), (l.head?.map (·.table)).getD []⟩
def askedC (G : GrpC) (O : Owed) : List (StmTop W4 × Bytes) := G.zipIdx.map fun g => (gather O g.2, g.1.2)
structure OutC where
  s : NdC Hs Ln
  ch : List (Blk W4 × List Mint) := []
  owed : Owed := []
  asked : List (StmTop W4 × Bytes) := []
/-- an entry: header words, compact or whole, bytes -/
abbrev EntC := (W4 × W4) × Bool × Bytes
def entry (G : GrpC) (r : OutC Hs Ln) (x : EntC) : Except Rej (OutC Hs Ln) :=
  if x.2.1 then (stepC o P Hs L Ln G r.s x.1 x.2.2).map fun z => { r with s := z.1, ch := z.2.1 :: r.ch, owed := r.owed ++ z.2.2 }
  else (checkTop o P Hs L Ln Ck r.s x.1 x.2.2).map fun z => { r with s := z.1, ch := z.2 :: r.ch, asked := askedTop o P r.s.1 z.2.1 x.2.2 ++ r.asked }
/-- The sync rule: a file is taken whole or not at all. The test on tables never bites (table_cut). -/
def file (G : GrpC) (s : NdC Hs Ln) (xs : List EntC) : Except Rej (OutC Hs Ln) := (xs.foldlM (entry o P Hs L Ln Ck G) ⟨s, [], [], []⟩).bind fun r =>
  if r.owed.all (fun q => q.2.table == (gather r.owed q.1).table) && (askedC G r.owed).all Ck then .ok { r with asked := askedC G r.owed ++ r.asked } else .error .proof
/-- The grid rule (policy of miners and relays): block n names no anchor above the grid -/
def gridOk (g n : Nat) (b : Blk W4) : Bool := b.flatten.all fun y => y.2.1 ≤ n / g * g
/-- the default cut of a body of epoch e in block n -/
def cutOf (g n e : Nat) : Nat := min (n / g * g) ((e + 1) * P.E + P.lag)
end LedgerRules.ChainCircuits
