import Glaze.Game.Statement.Spools
/-! # The verdict reads the same log on tapes -/
noncomputable section
namespace Glaze.Game.Spools
open Common hiding Vec
open Common.Threshold Function Classical
variable {Γ : Setting} {P : Routine Γ.ρ Γ.R} {N : Tapes P.draws} {W : Spool Γ} (n : Numbers) (Qr : ℕ) (w : Log (scheme N W))

def onStreams : Log (Streams.scheme N) := ⟨w.pub, w.events.map fun | .step i run x y n => .step i run x y n | .corrupt i => .corrupt i⟩
theorem started_eq : w.Started = (onStreams w).Started := by
  funext i n t
  simp only [Log.Started, onStreams, List.mem_map, eq_iff_iff]
  refine ⟨fun ⟨o, m, h⟩ => ⟨o, m, _, h, rfl⟩, fun ⟨o, m, e, h, c⟩ => ?_⟩
  cases e <;> cases c
  exact ⟨_, _, h⟩
theorem corrupt_eq : w.Corrupt = (onStreams w).Corrupt := by
  funext i
  simp only [Log.Corrupt, onStreams, List.mem_map, eq_iff_iff]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h⟩
theorem noted_eq : w.Noted = (onStreams w).Noted := by
  funext i n y
  simp only [Log.Noted, onStreams, List.mem_map, eq_iff_iff]
  refine ⟨fun ⟨x, o, m, h, k⟩ => ⟨_, _, m, ⟨_, h, rfl⟩, k⟩, fun ⟨x, o, m, ⟨e, h, c⟩, k⟩ => ?_⟩
  cases e <;> cases c
  exact ⟨_, _, _, h, k⟩
theorem party_eq : w.Party = (onStreams w).Party := rfl
theorem allows_eq : (model N W n Qr).allows w = (Streams.model N n Qr).allows (onStreams w) := by
  simp only [model, Streams.model, onStreams, List.map_map]
  congr 3; funext e; cases e <;> rfl
theorem honest_eq : (model N W n Qr).Honest w = (Streams.model N n Qr).Honest (onStreams w) := by
  funext h c; simp only [Model.Honest, party_eq, corrupt_eq, noted_eq]; rfl
theorem agreed_eq : (model N W n Qr).Agreed w = (Streams.model N n Qr).Agreed (onStreams w) := by
  funext s h n; simp only [Model.Agreed, Model.Enough, honest_eq, party_eq, started_eq]
theorem reach_eq : (model N W n Qr).Reach w = (Streams.model N n Qr).Reach (onStreams w) := by
  funext s h₀ h
  refine propext ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | first => exact .first
    | next _ a ih => exact .next ih (agreed_eq n Qr w ▸ a)
  · induction l with
    | first => exact .first
    | next _ a ih => exact .next ih ((agreed_eq n Qr w).symm ▸ a)
theorem line_eq : (model N W n Qr).Line w = (Streams.model N n Qr).Line (onStreams w) := by
  funext s h₀ h
  refine propext ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | first => exact .first
    | next _ a c b ih => exact .next ih (agreed_eq n Qr w ▸ a) c (started_eq w ▸ noted_eq w ▸ b)
  · induction l with
    | first => exact .first
    | next _ a c b ih => exact .next ih ((agreed_eq n Qr w).symm ▸ a) c ((started_eq w).symm ▸ (noted_eq w).symm ▸ b)
theorem protects_eq : (model N W n Qr).Protects w = (Streams.model N n Qr).Protects (onStreams w) := by
  funext s h; simp only [Model.Protects, Model.Fit, Log.Born, honest_eq, reach_eq, party_eq, started_eq, noted_eq]; rfl
theorem new_eq (f) : (model N W n Qr).New w w.Approved false 0 f = (Streams.model N n Qr).New (onStreams w) (onStreams w).Approved false 0 f := by
  simp only [Model.New, Model.Trivial, line_eq, Matrix.cons_val_zero, Log.Approved, party_eq, started_eq]

end Glaze.Game.Spools
