import LedgerRules.BranchRow
import LedgerRules.LanePort
namespace LedgerRules.ChainCircuits
def nodeTop (o : Ops W4) (P : Par) (Hs : Hist) (L : Lim) (Lb : LaneB W4) (Ck : StmTop W4 × Bytes → Bool) (s : St W4 (Hs.S W4) × Lb.S) (hd : (W4 × W4) × W4) (lb x : Bytes) :=
  withLane P o Lb s.2 s.1.n hd lb x fun _ => checkTop o P Hs L lane_ Ck (s.1, ()) hd.1 x
end LedgerRules.ChainCircuits
