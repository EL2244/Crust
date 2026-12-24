import Glaze.Game.Quantum.At228.Statement.Fixed
/-! # The verdict reads the same log with other draws -/
noncomputable section
namespace Glaze.Game.At228.Fixed.Logs
open Common hiding Vec
open Common.Threshold Function Classical
variable {Γ : Setting} (D : Draws Γ.ρ Γ.R) (Qa Qs Qr : ℕ) (w : Log (Draws.scheme D))

theorem started_eq : w.Started = ((Draws.log D) w).Started := by
  funext i n t
  simp only [Log.Started, Draws.log, List.mem_map, eq_iff_iff]
  refine ⟨fun ⟨o, m, h⟩ => ⟨o, m, _, h, rfl⟩, fun ⟨o, m, e, h, c⟩ => ?_⟩
  cases e <;> cases c
  exact ⟨_, _, h⟩
theorem corrupt_eq : w.Corrupt = ((Draws.log D) w).Corrupt := by
  funext i
  simp only [Log.Corrupt, Draws.log, List.mem_map, eq_iff_iff]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h⟩
theorem noted_eq : w.Noted = ((Draws.log D) w).Noted := by
  funext i n y
  simp only [Log.Noted, Draws.log, List.mem_map, eq_iff_iff]
  refine ⟨fun ⟨x, o, m, h, k⟩ => ⟨_, _, m, ⟨_, h, rfl⟩, k⟩, fun ⟨x, o, m, ⟨e, h, c⟩, k⟩ => ?_⟩
  cases e <;> cases c
  exact ⟨_, _, _, h, k⟩
theorem party_eq : w.Party = ((Draws.log D) w).Party := rfl
theorem honest_eq : ((Draws.model D) Qa Qs Qr).Honest w = (model₃ Γ Qa Qs Qr).Honest ((Draws.log D) w) := by
  funext h c; simp only [Model.Honest, party_eq, corrupt_eq, noted_eq]; rfl
theorem agreed_eq : ((Draws.model D) Qa Qs Qr).Agreed w = (model₃ Γ Qa Qs Qr).Agreed ((Draws.log D) w) := by
  funext s h n; simp only [Model.Agreed, Model.Enough, honest_eq, party_eq, started_eq]
theorem reach_eq : ((Draws.model D) Qa Qs Qr).Reach w = (model₃ Γ Qa Qs Qr).Reach ((Draws.log D) w) := by
  funext s h₀ h
  refine propext ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | first => exact .first
    | next _ a ih => exact .next ih (agreed_eq D Qa Qs Qr w ▸ a)
  · induction l with
    | first => exact .first
    | next _ a ih => exact .next ih ((agreed_eq D Qa Qs Qr w).symm ▸ a)
theorem line_eq : ((Draws.model D) Qa Qs Qr).Line w = (model₃ Γ Qa Qs Qr).Line ((Draws.log D) w) := by
  funext s h₀ h
  refine propext ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | first => exact .first
    | next _ a c b ih => exact .next ih (agreed_eq D Qa Qs Qr w ▸ a) c (started_eq D w ▸ noted_eq D w ▸ b)
  · induction l with
    | first => exact .first
    | next _ a c b ih => exact .next ih ((agreed_eq D Qa Qs Qr w).symm ▸ a) c ((started_eq D w).symm ▸ (noted_eq D w).symm ▸ b)
theorem protects_eq : ((Draws.model D) Qa Qs Qr).Protects w = (model₃ Γ Qa Qs Qr).Protects ((Draws.log D) w) := by
  funext s h; simp only [Model.Protects, Model.Fit, Log.Born, honest_eq, reach_eq, party_eq, started_eq, noted_eq]; rfl
theorem goal_eq (f) (g : Config (Draws.scheme D)) :
    ((Draws.model D) Qa Qs Qr).unapproved 0 f g = (model₃ Γ Qa Qs Qr).unapproved 0 f ⟨(Draws.log D) g.log, fun i => (g.state i).1, g.shared⟩ := by
  simp only [Model.unapproved, Model.forged, Model.valid, protects_eq, Model.New, Model.Trivial, line_eq, Matrix.cons_val_zero,
    Log.Approved, party_eq, started_eq]

end Glaze.Game.At228.Fixed.Logs
