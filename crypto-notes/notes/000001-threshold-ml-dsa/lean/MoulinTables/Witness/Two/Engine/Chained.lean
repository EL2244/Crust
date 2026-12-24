import MoulinTables.Witness.Two.Engine.Counted
import MoulinTables.Witness.Sampled

/-! # The rows in two rounds at the widths of their chains, on the engine -/
noncomputable section
namespace MoulinTables.Two.Run.Witness
open Common Finset SeedEngine _root_.MoulinTables.Two.Run.Frame
open MoulinCores (bits)
open MoulinTables.Witness (chains_serve)
open MoulinTables.Two.Witness (large middle rows_ok)

/-- **All premises of `DeployedBound` on profile, chains, rings, frame and plans hold together,** with counted circuits, on nine slots among 25 holders and on four
among 10. -/
theorem chained_rows : ∀ x ∈ [(large, 9), (middle, 4)], ∃ d : Chains, ChainsFit d ∧ let p : Profile := { x.1 with dev := devs x.1.row.n d }
    p.dev = devs p.row.n d ∧ ∃ F : Frame p, Capped F ∧ Sized F x.2 ∧
      ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (2 ^ 256) (bits 256) ∧ ∀ o, Packs (plan o) o := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_⟩
  · obtain ⟨d, fit, ok⟩ := chains_serve.2 large rows_ok.1
    have h := site_large _ ok le_rfl
    obtain ⟨F, a, b, -, c⟩ := deployed_packed h _ (counted nofun) (spare_large h _)
    exact ⟨d, fit, trivial, F, capped a, b, fun read => (c read).imp fun _ z => ⟨z.1, fun o => (z.2 o).2⟩⟩
  · obtain ⟨d, fit, ok⟩ := chains_serve.2 middle rows_ok.2.1
    have h := site_middle _ ok (by norm_num : 3 ≤ 8)
    obtain ⟨F, a, b, -, c⟩ := deployed_packed h _ (counted nofun) (spare_all h _ (by decide : 2 * 3 + (3 + 1) ≤ 10) le_rfl)
    exact ⟨d, fit, trivial, F, capped a, b, fun read => (c read).imp fun _ z => ⟨z.1, fun o => (z.2 o).2⟩⟩

end MoulinTables.Two.Run.Witness
