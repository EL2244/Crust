import Refine.FrazilRobust.Proof.Safe.Plans.Opened
import Refine.FrazilRobust.Proof.Batch
import Refine.SeedEngineFirm.Proof.Builder
import Refine.SeedEngineFirm.Proof.Rest
/-! # The engine takes the programs, and their plans hold these facts -/
noncomputable section
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Rust frazil_robust Refine.SeedEngine Refine.Frazil
open frazil_robust.batch (Layout Opening)
theorem engine : RobustPlans.Engine := open SeedEngineFirm SeedEngineFirm.Builder in
  ⟨starts_holds, firstCalls_holds, laterCalls_holds, firmCalls_holds, finishes_holds, closes_holds, grown_holds, SeedEngineFirm.Proof.getters⟩
variable [Ext] (W : Words64) {g t s} (hg : FirmGroup g) (ht : Valid t) (hs : Serves t g.profile) (h : IsSource g s)
include W hg ht hs h
theorem laid : ∃ L G, Layout.new g.profile t s = .ok (.Ok (L, G)) ∧ BatchPlan t s L G :=
  (programs_holds W g t s hg.row h).1 ▸ RobustPlans.laid_out engine SeedEngineFirm.Proof.named_holds W hg.row ht hs h
theorem opened (h0 : 0 < s.order.attempts.val) : ∃ O G, Opening.new t s = .ok (.Ok (O, G)) ∧ RunPlan t s O G :=
  (programs_holds W g t s hg.row h).2.1 ▸ RobustPlans.opened_out engine W hg.row ht hs h h0
/-- With no attempt the run has no line, and the engine refuses it. -/
theorem unopened (h0 : s.order.attempts.val = 0) : Opening.new t s = .ok (.Err .Order) :=
  (programs_holds W g t s hg.row h).2.1 ▸ RobustPlans.unopened_out engine W hg.row ht hs h h0
theorem batchPlan {L G} (e : Layout.new g.profile t s = .ok (.Ok (L, G))) : BatchPlan t s L G := by
  obtain ⟨L', G', e', p⟩ := laid W hg ht hs h
  obtain ⟨rfl, rfl⟩ : L = L' ∧ G = G' := by simpa using e.symm.trans e'
  exact p
theorem runPlan {O G} (e : Opening.new t s = .ok (.Ok (O, G))) : RunPlan t s O G := by
  rcases Nat.eq_zero_or_pos s.order.attempts.val with z | z
  · simpa using e.symm.trans (unopened W hg ht hs h z)
  · obtain ⟨L', G', e', p⟩ := opened W hg ht hs h z
    obtain ⟨rfl, rfl⟩ : O = L' ∧ G = G' := by simpa using e.symm.trans e'
    exact p

end Refine.FrazilRobust.Proof
