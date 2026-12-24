import LedgerRules.TowerEndToEnd
import LedgerRules.StampNode
import LedgerRules.LaneScheduleNode
/-! The node under the tower back end: its chains are chains of ChainTop, and runs of the lane. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.ByteImages.FTwoLanes
variable {I : Inst} {P : Par} {Hs : Hist} {ch : List (Blk W4 × List (Mt W4))}
variable (I P Hs) in
/-- AccTop for the node; ls = lane bytes -/
inductive AccN (L : Lim) (Lb : LaneB W4) (Ck : StmTop W4 × LedgerRules.Bytes → Bool) : List LedgerRules.Bytes → List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) × Lb.S → List (StmTop W4 × LedgerRules.Bytes) → Prop
  | nil : AccN L Lb Ck [] [] (genesis I.o P Hs, Lb.init) []
  | cons {ls ch s A hd lb x b s'} : AccN L Lb Ck ls ch s A → nodeTop I.o P Hs L Lb Ck s hd lb x = .ok (s', b) → AccN L Lb Ck (lb :: ls) (b :: ch) s' (askedTop I.o P s.1 b.1 x ++ A)
theorem AccN.acc {L Lb Ck ls s A} (h : AccN I P Hs L Lb Ck ls ch s A) : AccTop I P Hs lane_ L Ck ch s.1 A := by
  induction h with
  | nil => exact .nil
  | cons _ a ih => exact .cons ih ((withLane_ok ..).1 a).1
theorem AccN.lane (hP : P.Ok) (N : Slot I.o P Hs) {L Lb Ck ls s A} (h : AccN I P Hs L Lb Ck ls ch s A) : LaneRun I.o P Lb ls ch s.2 := by
  induction h with
  | nil => exact .nil
  | @cons _ ch s _ _ _ _ _ _ k a ih =>
    have n : s.1.n = ch.length := by simpa using (NodeO.split (F := .const box N hP) k.acc.node.2.toO).1.n (const_ok hP N.toSound)
    exact .cons ih (n ▸ ((withLane_ok ..).1 a).2.2)
/-- closed stamps; bl = the blob behind the evidence slot -/
theorem AccN.closed {L Lb ls s A cap J p} {bl : LedgerRules.Bytes → LedgerRules.Bytes} (h : AccN I P Hs L Lb (fun q => closedTop cap (topClosed J p) (q.1, bl q.2)) ls ch s A) :
    AccTop I P Hs lane_ L (stamp J (fun q => cutT J (q.1, bl q.2)) p) ch s.1 A := h.acc.imp fun q => closed_stamp _ (q.1, bl q.2)
#print axioms AccN.closed
#print axioms AccN.lane
end CompiledCircuits
