import Graupel.Flat.Proof.Agree.Host
/-! # Flat Graupel, from pads to sums: oracle calls, hashes and commitments in both games -/
noncomputable section
namespace Graupel.Flat.Agree.Ground
open Classical Finset Function Common Common.Hop
open Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Up (val_call avg_under host_on law_side yields_side val_route val_yields)
open scoped ENNReal
open Graupel.Proof.Commit (read_via test_via lot_new opens_sealed)
variable {E : Evaluator} {δ : Type} {G : Ground E} {w : World E}

theorem sim_ora (z) : G.Sim w (.ora z) := fun F F' le => by
  rw [left_op, right_op]
  rcases z with z | c
  · rw [sending, imitating, val_map, val_map, val_lot]
    refine le_of_le_of_eq ?_ ((G.sum_op (.ora z) ..).trans (val_yields ((G.yields_upH _ _ z).map _))).symm
    exact (avg_pure ..).trans_le (le _ w ⟨rfl, rfl⟩)
  · rw [sending, imitating, val_map, val_map, val_lot, Commit.lastHost, Commit.lateHost, fixed_map, Hyb.avg_map]
    unfold cell
    rw [← read_via, ← read_via, fixed_inr, val_own]
    exact avg_le_avg fun _ _ => le _ w rfl
theorem sim_hash (y) : G.Sim w (.hash y) := fun F F' le => by
  rw [left_op, right_op, sending, imitating, val_pure, val_pure]
  exact le _ (G.noted w (.hash y) _) ⟨rfl, rfl⟩
theorem sim_test (tid j c o) : G.Sim w (.test tid j c o) := fun F F' le => by
  rw [left_op, right_op, sending, imitating, val_map, val_map, val_lot, Commit.lastHost, Commit.lateHost, fixed_map, Hyb.avg_map]
  unfold cell
  rw [← test_via, ← test_via, fixed_inr, val_own]
  exact avg_le_avg fun r m => le _ _ ⟨r.2, m, rfl⟩
theorem sim_coin {n j t tid} (a : G.Ready w (.coin n j t tid)) : G.Sim w (.coin n j t tid) := fun F F' le => by
  obtain ⟨h, u, e⟩ := a
  rw [left_op, right_op, sending, imitating, u]
  simp only [Option.elim]
  rw [val_map, val_map, val_lot, Commit.lastHost, Commit.lateHost, Up.fixed_still, val_map, lot_new e rfl, lot_new e rfl]
  simp only [val_bind, val_sample, val_pure, Option.isSome, Bool.false_eq_true, if_false]
  refine avg_le_avg fun c _ => ?_
  refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
  simp only [Option.elim, Option.bind, update_eq_self]
  exact le _ _ ⟨h, c, u, rfl, rfl⟩
theorem yields_looks (P : Finset Party) (tid) (L : ByParty Digest) (fin : δ → _ → ℝ≥0∞) (s) : Yields (Hop.val G.PR fin · s)
    (each 128 fun k => if k ∈ P then w.look (tid, k) ((L k).getD 0) else pure 0)
    fun k => if k ∈ P then G.look w.lots (tid, k) ((L k).getD 0) else 0 := .each fun k => by
  split_ifs
  · unfold Late.look look; split_ifs; exacts [.pure _, yields_side G.own _ _ fin s]
  · exact .pure _
theorem val_more (x : Signer.Batch) (t : Box) (cap : t.blocks.length + x.extra < 2 ^ 64) (F l) :
    Hop.val G.PH F (G.code.serve E caps G.T G.C G.table (.more x) t) l =
      avg (unif Digest) fun u => F (some u, { t with blocks := t.blocks ++ G.made x u }) l := by
  rw [Sums.Code.serve]
  refine (congrArg (Hop.val _ _ · _) (if_pos cap)).trans ((val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun u => ?_))))
  exact val_yields ((G.yields_upH _ _ _).bind ((Yields.each fun b => (G.yields_upH _ _ _).bind ((G.yields_upH _ _ _).map _)).map _))
theorem sim_reveal {n j t tid L} (a : G.Ready w (.reveal n j t tid L)) : G.Sim w (.reveal n j t tid L) := fun F F' le => by
  obtain ⟨⟨h, st, c, u, e⟩, cap⟩ := a
  rw [left_op, right_op, sending, imitating, u]
  simp only [Option.elim]
  rw [val_map, val_lot, Commit.lastHost, Commit.lateHost, Up.fixed_still]
  simp only [Option.elim, opens_sealed e, val_map, val_sample, val_bind, Late.piece]
  have step (y o) := le _ _ ⟨h, st, c, y, o, u, e, rfl, rfl⟩
  unfold revealed at step
  split_ifs with last
  · refine le_of_le_of_eq ?_ (yields_looks _ _ _ _ _ _).symm
    refine le_of_le_of_eq ?_ ((val_bind ..).trans ((G.sum_op (.more _) ..).trans
      (val_more (G.batch w.lots j t tid L) w.t cap ..))).symm
    simp only [val_pure, val_map, opens_sealed e, val_sample]
    refine avg_le_avg fun y _ => avg_le_avg fun o _ => ?_
    have := step y o
    rw [if_pos (by exact last)] at this
    exact this
  · simp only [val_map, val_sample, opens_sealed e]
    refine avg_le_avg fun y _ => avg_le_avg fun o _ => ?_
    have := step y o
    rw [if_neg (by exact last)] at this
    exact this
end Graupel.Flat.Agree.Ground
