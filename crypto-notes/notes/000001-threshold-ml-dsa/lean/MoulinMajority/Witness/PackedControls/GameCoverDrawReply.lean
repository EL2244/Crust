import MoulinMajority.Witness.PackedControls.GameCoverCopyPays
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Packed.Ablation.Walk (hon num runC γC pC ridC afterW LW)
open MoulinMajority.Ablation.Game (stepC)

variable {T : Table Gc} {δ : Party Gc → ℕ → Pair}

theorem index_keptT (w : World Gc) (htab : w.tables = [(ridC tc (γT T δ), T)]) (j : Party Gc) :
    w.index (keptT T δ j).transcript = some 0 := by
  simp [World.index, keptT_rid, htab]

structure Ready (w : World Gc) (j : Party Gc) : Prop where
  run : w.runs[num tc j]? = some (runT T δ 17 j)
  tags : ∀ i ∈ hon tc, ∀ s k, afterW bareCopy Task.plan tc i (LW (γT T δ) 17) = .send s k → i ∈ s.echo →
    (i, (⟨tc, (LW (γT T δ) 17).reverse⟩ : Transcript Gc), (s.body (Witness.ownT T (runT T δ 17 i))).entry) ∈ w.tags
  tables : w.tables = [(ridC tc (γT T δ), T)]

theorem settle_keeper (hgo : Goes tc (γT T δ) 17) (μ : Mode Gc (Laws Uc)) {j : Party Gc} (hj : j ∈ three) (w : World Gc)
    (s : Uc.σ) (hr : Ready (T := T) (δ := δ) w j) :
    stepC bareCopy.mem true Task.plan μ (.reply (num tc j) (γT T δ 18) (pT T δ 18 j)) (w, s) =
      PMF.map (fun r => (r.1.1, r.1.2, r.2)) ((World.commit { w with runs := w.runs.set (num tc j) (keptT T δ j) } μ
        (keptT T δ j) (ended tc (γT T δ))).run s) := by
  have hj3 : j.val < 3 := (mem_filter.1 hj).2
  have hk : j ∈ tc.signers := by
    show j ∈ (((univ : Finset (Party Gc)).sort (· ≤ ·)).take 3).toFinset
    rw [List.mem_toFinset]; exact mem_take_finRange hj3
  rw [Walk.reply18 μ s tcPack hgo quiet_rc (hδ0 δ) (three_hon hj) hr.run hr.tags
    (by rw [hr.tables]; simp), if_pos hk]
  rfl
end MoulinMajority.Packed.Ablation.Game.Cover
