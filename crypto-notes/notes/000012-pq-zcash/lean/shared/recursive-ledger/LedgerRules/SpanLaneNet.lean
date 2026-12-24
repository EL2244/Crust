import LedgerRules.BuiltLaneEnd
import LedgerRules.ToyLaneNet
/-! The lane of the runs, with a branch for each height: it meets LaneTies, and a chain of nodeTop gives end_lane. -/
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.ChainCircuits.TransparentLane
/-- Lean's own SHA-256 and SLH-DSA; v0 = least mint -/
def primL (ln v0 : Nat) : Prim := { id := ln, v0 }
/-- br: the branch of each height -/
def cfBr (net : Prim) (sub : Nat) (must : List (Lane.Out Nat)) (br : Nat → Nat) : TransparentLane.Cf W4 LedgerRules.Bytes := { cfNet net sub must with branch := br }
theorem br_ok {net a f br} : LaneTies (cfBr net a f br) net.H := ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩
variable {c : Cfg} (d : AdTop) (n : c.ts = 1) (s : c.ok = true)
/-- The node on the built lane (laneNet), with no premise on the lane -/
theorem end_net {ln v0 a f br L Ck ls ch A D W} (r : c.r ≠ 0) :
    let I := c.instQ n c.chid QuadByteHash.p12; let q := cfBr (primL ln v0) a f br; let lz := ls.map fun x => (cutG x).1
    ∀ z, AccN I c.P c.Hs L (laneNet (primL ln v0) I.o q) Ck ls ch z A → EndD d n s D ch W → ∀ Sh Bx, Sm Bx → let BL := laneB I.o q Sh Bx (lblks I.o c.P lz ch)
      OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe I.o c.P q (q.lim BL) Sh lz ch z.2.1 ∧ FinSeal d n s D ch W) :=
  fun _ u e => end_lane d n s r br_ok (net_run _ _ _ (u.lane (c.ok_P s) (slot (fitInst n s c.chid QuadByteHash.p12) s))) e
omit c in
/-- rules first, stamps after -/
theorem _root_.CompiledCircuits.AccN.up {I P Hs L Lb Ck ls ch z A} (h : AccN I P Hs L Lb (fun _ => true) ls ch z A) (k : ∀ q ∈ A, Ck q = true) : AccN I P Hs L Lb Ck ls ch z A := by
  induction h with
  | nil => exact .nil
  | cons _ a ih => have k := forall_mem_append.1 k; have a := (withLane_ok ..).1 a; exact .cons (ih k.2) ((withLane_ok ..).2 ⟨checkTop_ok.2 ⟨(checkTop_ok.1 a.1).1, k.1⟩, a.2⟩)
omit c in
/-- blocks (header, lane bytes, body), newest first -/
def _root_.CompiledCircuits.replayN (I P Hs L Lb) : List (((W4 × W4) × W4) × LedgerRules.Bytes × LedgerRules.Bytes) → Option {r : _ × _ × _ × _ // AccN I P Hs L Lb (fun _ => true) r.1 r.2.1 r.2.2.1 r.2.2.2}
  | [] => some ⟨(_, _, _, _), .nil⟩
  | x :: l => (replayN I P Hs L Lb l).bind fun r => match e : nodeTop I.o P Hs L Lb (fun _ => true) r.1.2.2.1 x.1 x.2.1 x.2.2 with | .ok (_, _) => some ⟨(_, _, _, _), .cons r.2 e⟩ | .error _ => none
#print axioms AccN.up
#print axioms br_ok
#print axioms end_net
end CompiledCircuits.Cfg
