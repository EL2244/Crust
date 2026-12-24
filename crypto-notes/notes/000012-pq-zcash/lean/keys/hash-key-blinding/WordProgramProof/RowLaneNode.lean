import WordProgramProof.RowProfileFloor
import LedgerRules.BuiltLaneEnd
/-! THE node of the row profile (shielded part and lane): its chains are chains of AccE; closed stamps; with the lane the duty Fresh is met, or the finder outputs a SHA-256 collision or preimage of zero. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.ByteImages.FTwoLanes LedgerRules.ChainCircuits.TransparentLane
variable {I : Inst} {P : Par} {Hs : Hist} {sw : SPub W4 UInt64 → W4} {ch : List (Blk W4 × List (Mt W4))}
variable (I P Hs sw) in
inductive AccF (L : Lim) (Lb : LaneB W4) (Ck : StmTop W4 × LedgerRules.Bytes → Bool) : List LedgerRules.Bytes → List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) × Lb.S → List (StmTop W4 × LedgerRules.Bytes) → Prop
  | nil : AccF L Lb Ck [] [] (genesis I.o P Hs, Lb.init) []
  | cons {ls ch s A hd lb x b s'} : AccF L Lb Ck ls ch s A → withLane P I.o Lb s.2 s.1.n hd lb x (fun _ => nodeE I.o P sw Hs L lane_ Ck (s.1, ()) hd.1 x) = .ok (s', b) → AccF L Lb Ck (lb :: ls) (b :: ch) s' (askedE I.o P sw s.1 b.1 x ++ A)
theorem AccF.acc {L Lb Ck ls s A} (h : AccF I P Hs sw L Lb Ck ls ch s A) : AccE I P Hs lane_ sw L Ck ch s.1 A := by
  induction h with
  | nil => exact .nil
  | cons _ a ih => exact .cons ih ((withLane_ok ..).1 a).1
theorem AccF.lane (hP : P.Ok) (N : Slot I.o P Hs) {L Lb Ck ls s A} (h : AccF I P Hs sw L Lb Ck ls ch s A) : LaneRun I.o P Lb ls ch s.2 := by
  induction h with
  | nil => exact .nil
  | @cons _ ch s _ _ _ _ _ _ k a ih =>
    have z := (NodeE.split (e := fun _ _ => True) (k.acc.node.2.mono fun _ _ _ _ => ⟨trivial, .inl trivial⟩)).1.toO
    have n : s.1.n = ch.length := by simpa using (NodeO.split (F := .const box N hP) z).1.n (const_ok hP N.toSound)
    exact .cons ih (n ▸ ((withLane_ok ..).1 a).2.2)
/-- closed stamps; bl = the blob behind the evidence slot -/
theorem AccF.closed {L Lb ls s A cap J p} {bl : LedgerRules.Bytes → LedgerRules.Bytes} (h : AccF I P Hs sw L Lb (fun q => closedTop cap (topClosed J p) (q.1, bl q.2)) ls ch s A) :
    AccE I P Hs lane_ sw L (stamp J (fun q => cutT J (q.1, bl q.2)) p) ch s.1 A := h.acc.imp fun q => closed_stamp _ (q.1, bl q.2)
/-- the lane pays EndN's premise -/
theorem AccF.pays_end (hP : P.Ok) (N : Slot I.o P Hs) {E ln L Ck ls A} {q : TransparentLane.Cf W4 E} {s} (g : LaneTies q (shaH ln)) (h : AccF I P Hs sw L (laneBuilt I.o q) Ck ls ch s A) (Sh Bx) (b : Sm Bx) :
    let BL := laneB I.o q Sh Bx (lblks I.o P ls ch)
    OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) (Fresh ch ∧ LaneSafe I.o P q (q.lim BL) Sh ls ch s.2) := lane_break g hP.on Sh b (h.lane hP N)
#print axioms AccF.closed
#print axioms AccF.pays_end
end CompiledCircuits
