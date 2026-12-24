import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreInner
import MoulinHelped.Sealed.OnBytes.Proof.CoreCloseLoop
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {W : Wire G} {g : Fix G} {K : Keys G} {o : Origin G} {v : Dig} {S : Finset (Party G)}

theorem known_eq : known g K o v S = padFrom o.x.i S fun j =>
    if j ∈ G.corrupt then base g (.keyed (keyAt g K o.x.i j (o.ring j)) (.pad v (marks none ∅ (pairOf o.x.i j).1 (pairOf o.x.i j).2))) else 0 := by
  unfold known OnBytes.Core.known padFrom
  exact congrArg List.sum (List.map_congr_left fun j _ => by rw [keysOf_pair]; rfl)
theorem pad_cell (nw : o.ring.new = ∅) (k : Dig) (j a b : Party G) : (Tbl.cell g (.base (.keyed k (.pad v (marks (o.ring j) o.ring.new a b)))) : Lane) =
    base g (.keyed k (.pad v (marks none ∅ a b))) := by rw [nw, marks_empty (h' := none)]
/-- The pad of a round of four, where each pair of the party reads its first name. -/
theorem padAt_eq {s : Mid G} (nw : o.ring.new = ∅) (h : ∀ j ∈ others S o.x.i, s.lanes.lookup (v, pairOf o.x.i j) = some (o.ring j)) :
    s.padAt g true true o.x.i o.ring none v S = known g s.keys o v S := by
  rw [known_eq]; unfold Mid.padAt padFrom
  refine congrArg List.sum (List.map_congr_left fun j m => ?_)
  simp only [laneAt_eq, h j m, not_true, if_true, if_false, add_zero]
  rw [← keyAt_eq, pad_cell nw]
/-- The pad on the first context of a deposit. -/
theorem pad_named {s : Mid G} (nw : o.ring.new = ∅) (mi : o.x.i ∈ S) (n : s.named.lookup o.x.rid = some v)
    (h : ∀ j ∈ others S o.x.i, s.lanes.lookup (v, pairOf o.x.i j) = some (o.ring j)) :
    s.padAt g true true o.x.i o.ring (some o.x.rid) v S = padOver o.x.i S (lined g s.keys o) .online + known g s.keys o v S := by
  have sum (F : Party G → Vals) : ((others S o.x.i).map F).sum = ∑ j ∈ S.erase o.x.i, F j := by
    rw [others, ← List.sum_toFinset _ (sort_nodup _ _), sort_toFinset]
  have z : nth (0 : Lane) = 0 := funext fun k => by unfold nth; split_ifs <;> rfl
  rw [known_eq]; unfold Mid.padAt padFrom padOver
  rw [if_pos mi, sum, sum, ← sum_add_distrib]
  refine sum_congr rfl fun j mj => ?_
  have ne := (mem_erase.1 mj).1
  have lk := h j ((mem_sort _).2 mj)
  by_cases c : j ∈ G.corrupt
  · simp only [laneAt_eq, lined, OnBytes.Core.lined, c, if_true, update_self, z]
    rw [← keyAt_eq, pad_cell nw]
    split_ifs <;> simp
  · simp only [laneAt_eq, lined, OnBytes.Core.lined, c, lk, not_true, if_false, n, and_self, if_true, z, add_zero]
    by_cases l : o.x.i < j
    · simp only [l, if_true, update_self, add_zero]
      rw [show pairOf o.x.i j = (o.x.i, j) from Prod.ext (min_eq_left l.le) (max_eq_right l.le)]; rfl
    · have l' : j < o.x.i := lt_of_le_of_ne (not_lt.1 l) ne
      simp only [l, l', if_true, if_false, update_self, neg_zero, add_zero]
      rw [show pairOf o.x.i j = (j, o.x.i) from Prod.ext (min_eq_right l'.le) (max_eq_left l'.le)]; rfl
variable {b : Books W} (shown : ∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → (b.shown.lookup (pairOf i j)).getD 0 = K.1 (pairOf i j))
include shown
theorem rights_known (v S σ) : rights g (b.known o.x.i o.ring v S) σ = .pure (known g K o v S, σ) := by
  rw [known_eq]; unfold Books.known padOf padFrom
  refine rights_map _ (rights_mapM _ fun k _ => rights_map _ ?_)
  dsimp only; split_ifs with c
  · exact (rights_then _ (rights_keyAt shown c ..)).trans (rights_cell ..)
  · exact rights_pure ..
/-- The part of the term that the books add, for a shadow x whose load has the task and the masked key of a. -/
theorem rights_owed {x : Seat G} (f : Both.Follows o.x.i o x) {a : Phase G} {y p} (hy : pool x.proc.memory = some y) (hp : a.result.join = some p)
    (e : y.1.transcript.task = a.transcript.task) (e' : y.2.maskedKey = p.maskedKey) (σ) : rights g (b.owed o.x.i x) σ = .pure (owedAt g K o a, σ) := by
  have er : x.proc.rid = o.x.rid := by rw [← f.2.1]; rfl
  rw [Books.owed, hy, Option.elim_some, f.1, f.2.2, er]
  refine (rights_then _ (rights_cell ..)).trans ((rights_then _ (rights_known shown ..)).trans ((rights_pure ..).trans ?_))
  rw [owedAt, OnBytes.Core.owedAt, hp, Option.elim_some, e, e', OnBytes.Core.deposit_pad y.2 p]; rfl
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
