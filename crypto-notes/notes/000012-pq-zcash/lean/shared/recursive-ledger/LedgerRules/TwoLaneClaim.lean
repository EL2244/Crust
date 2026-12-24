import LedgerRules.WireForms
/-! What a two-lane stamp claims, computed from the parent state; the node that checks it. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} (o : Ops W) (P : Par)
/-- (D, V item, S item) of each cell -/
def Pack.cells (k : Pack W) : List (W × W × W) := k.flatMap fun y => (List.range y.1.As.length).map fun j =>
  let x := y.1.vpub o P y.2.2 j; (x.D (val o), itemV (val o) x, itemS (val o) (y.1.spub o P j))
/-- The table rule: known anchors, oldest first, not above an anchor of k, one lift below all of them, not below the least index of a body;
    at most 2 E. The second test and the cut never bite on a reached state (table_full). -/
def Pack.table (as : List (Nat × W)) (k : Pack W) : List W :=
  let n := (k.map (·.2.1)).min?.getD 0; let m := P.x ((k.map (·.2.1)).max?.getD 0); let x := (k.map (·.1.x.toNat)).min?.getD 0
  (((as.filter fun y => y.1 ≤ n && m ≤ P.x y.1 + 1 && x ≤ P.x y.1).take (2 * P.E)).map (·.2)).reverse
structure StmTop (W : Type) where
  cells : List (W × W × W)
  table : List W
def stmTop (s : St W X) (k : Pack W) : StmTop W := ⟨k.cells o P, k.table P s.ancs⟩
/-- the list of a top (D, S item, ..; the table follows it), or of a seal and of bare leaves (V item, S item, ..) -/
def StmTop.list (q : StmTop W) (top : Bool) : List W := q.cells.flatMap fun c => [if top then c.1 else c.2.1, c.2.2]
/-- the statements of a block, with their evidence -/
def askedTop (o : Ops W4) (P : Par) (s : St W4 X) (b : Blk W4) (x : Bytes) : List (StmTop W4 × Bytes) := (b.zip (evs P x)).map fun p => (stmTop o P s p.1, p.2)
/-- the pool's part of the node -/
def checkTop (o : Ops W4) (P : Par) (Hs : Hist) (L : Lim) (Ln : Lane W4) (Ck : StmTop W4 × Bytes → Bool) (s : St W4 (Hs.S W4) × Ln.S) (hd : W4 × W4) (x : Bytes) :
    Except Rej ((St W4 (Hs.S W4) × Ln.S) × Blk W4 × List Mint) :=
  (checkBlock P o Hs L Ln (fun _ _ => true) s hd x).bind fun r => if (askedTop o P s.1 r.2.1 x).all Ck then .ok r else .error .proof
end LedgerRules.ChainCircuits
