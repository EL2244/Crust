import MoulinTables.Witness.Two.Engine.Deployed
import MoulinTables.Proof.Two.Engine.Circuits

/-! # The rows in two rounds, with counted circuits -/
noncomputable section
namespace MoulinTables.Two.Run.Witness
open Common Finset SeedEngine _root_.MoulinTables.Two.Run.Frame
open MoulinCores (bits)
open MoulinTables.Two.Witness (large middle rows_ok)

/-- The circuits of `CircuitsCounted`. -/
def counted {r : Row} (h : r ≠ .three) : Gates r :=
  have c := circuitsCounted r h
  ⟨c.1.choose, c.2.1.choose, c.2.2.choose, c.1.choose_spec.1, c.2.1.choose_spec.1, c.2.2.choose_spec.1⟩
/-- The circuits of a frame keep to the caps. -/
def Capped {p : Profile} (F : Frame p) : Prop := F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted
theorem capped {p : Profile} {F : Frame p} {h : p.row ≠ .three} (a : (counted h).On F) : Capped F := by
  rw [Capped, a.1, a.2.1, a.2.2]
  have c := circuitsCounted p.row h
  exact ⟨c.1.choose_spec.2, c.2.1.choose_spec.2, c.2.2.choose_spec.2⟩
/-- **All premises hold together,** with counted circuits, on the rows 17 of 25 beside 8 and 7 of 10 beside 3, on one slot and on nine or four, in one deployment for
all pairs of sets. -/
theorem joined_rows : ∀ x ∈ [(large, 1), (large, 9), (middle, 1), (middle, 4)], ∃ F : Frame x.1, Capped F ∧ Sized F x.2 ∧
    ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (2 ^ 256) (bits 256) ∧
      ∀ (C : Finset x.1.Party) (C' : Sets x.1.Party x.1.f), C ⊆ C'.1 → Joined (Deployment.rules C C' ⟨plan, read⟩) (2 ^ 256) (bits 256) := by
  have one (p) (hp : p ∈ [large, middle]) (h : p.row ≠ .three) := deployed_one p hp (counted h)
  have more (x) (hx : x ∈ [(large, 9), (middle, 4)]) (h : x.1.row ≠ .three) := deployed_slots x hx (counted h)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨F, a, b, -, d⟩ := one large (by simp) nofun
    exact ⟨F, capped a, b, fun read => (d read).imp fun _ ok => ⟨ok.1, (deploys _ _ _ _ _ ok.1).1⟩⟩
  · obtain ⟨F, a, b, d⟩ := more (large, 9) (by simp) nofun
    exact ⟨F, capped a, b, fun read => (d read).imp fun _ ok => ⟨ok.1, (deploys _ _ _ _ _ ok.1).1⟩⟩
  · obtain ⟨F, a, b, -, d⟩ := one middle (by simp) nofun
    exact ⟨F, capped a, b, fun read => (d read).imp fun _ ok => ⟨ok.1, (deploys _ _ _ _ _ ok.1).1⟩⟩
  · obtain ⟨F, a, b, d⟩ := more (middle, 4) (by simp) nofun
    exact ⟨F, capped a, b, fun read => (d read).imp fun _ ok => ⟨ok.1, (deploys _ _ _ _ _ ok.1).1⟩⟩

end MoulinTables.Two.Run.Witness
