import LedgerRules.TwoLaneClaim
/-! The node whose S word is any function sw of the cell (sOf in the row profile). -/
namespace LedgerRules.ChainCircuits
variable {W : Type} (o : Ops W) (P : Par) (sw : SPub W UInt64 → W)
/-- (D, V item, S word) of each cell -/
def Pack.cellsE (k : Pack W) : List (W × W × W) := k.flatMap fun y => (List.range y.1.As.length).map fun j =>
  let x := y.1.vpub o P y.2.2 j; (x.D (val o), itemV (val o) x, sw (y.1.spub o P j))
def stmE (s : St W X) (k : Pack W) : StmTop W := ⟨k.cellsE o P sw, k.table P s.ancs⟩
theorem stmE_K (s : St W X) (k) : stmE o P (itemS (val o)) s k = stmTop o P s k := rfl
variable (o : Ops W4) (P : Par) (sw : SPub W4 UInt64 → W4)
def askedE (s : St W4 X) (b : Blk W4) (x : Bytes) : List (StmTop W4 × Bytes) := (b.zip (evs P x)).map fun p => (stmE o P sw s p.1, p.2)
/-- checkTop with the word sw -/
def nodeE (Hs : Hist) (L : Lim) (Ln : Lane W4) (Ck : StmTop W4 × Bytes → Bool) (s : St W4 (Hs.S W4) × Ln.S) (hd : W4 × W4) (x : Bytes) :
    Except Rej ((St W4 (Hs.S W4) × Ln.S) × Blk W4 × List Mint) :=
  (checkBlock P o Hs L Ln (fun _ _ => true) s hd x).bind fun r => if (askedE o P sw s.1 r.2.1 x).all Ck then .ok r else .error .proof
end LedgerRules.ChainCircuits
