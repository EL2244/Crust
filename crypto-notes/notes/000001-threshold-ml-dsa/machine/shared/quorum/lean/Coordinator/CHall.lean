import Coordinator.Bridge
import Coordinator.CIface
import Coordinator.DisputeCoordStmt
/-! The stage of a dispute on the specification, and its premises. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
noncomputable section

structure Hall where
  D : DisputeCoord := {}
  queue : Nat → List Bytes := fun _ => []
  good : List Nat
  told : Bytes := []
  lates : Nat := 0
variable (o : Ops) (c : Case) (ans : Nat → Bytes → Bytes) (w : Nat) (hon : Nat → Prop)
def Hall.dial (t : Hall) (k : Nat) : Hall :=
  { t with D := (t.D.dial c k).1, queue := upd t.queue k (t.queue k ++ [(t.D.dial c k).2].filter (· ≠ [])) }
def Hall.move (t : Hall) : Move → Hall
  | .xof _ => t
  | .hand k a => if k < w ∧ ¬ hon k then { t with D := t.D.take o c k a.nat } else t
  | .take k => match (t.queue k).head? with
    | some q => if hon k then { t with D := t.D.take o c k (ans k q.tail), queue := upd t.queue k (t.queue k).tail } else t
    | none => t
  | .skip k => if t.queue k ≠ [] then { t with D := t.D.take o c k [], queue := upd t.queue k (t.queue k).tail, good := t.good.filter (· ≠ k) } else t
  | .drop k => { t with good := t.good.filter (· ≠ k) }
  | .next h => let late := h.nat.headD 0 = 1; let D := t.D.next c late
    (List.range w).foldl (Hall.dial c) { t with D := D, told := D.report, lates := t.lates + if late then 1 else 0
                                                good := t.good.filter fun k => late → t.queue k = [] }
/-- The stored shares F of the name nm at the honest parties of the committee m with the number d give the answers, and have one key for each pair. -/
structure Filed (m : Com) (d : Nat) (nm : Y) (F : Nat → Option File) : Prop where
  fit : m.Fit
  ans : ∀ k b, ans k (bytesOf nm ++ b) = (F k).elim [] fun x => outOf (hear o m (d, Fin.ofNat 128 k) x (bytesOf nm ++ b))
  file : ∀ k x, F k = some x → k < m.N ∧ k ∉ m.bad ∧ x.name = nm ∧ ∀ l, l < m.N → l ≠ k → (x.pk (Fin.ofNat 256 l)).length = 64
  pair : ∀ k l x y, F k = some x → F l = some y → k ≠ l → x.pk (Fin.ofNat 256 l) = y.pk (Fin.ofNat 256 k)
end
end Threshold.Moulin.Out
