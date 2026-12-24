import MoulinTables.Witness.Engine.Counted
import MoulinTables.Witness.Sampled
import MoulinTables.Statement.Engine.Joined

/-! # The row 17 of 25 at the widths of its chains, on the engine -/
noncomputable section
namespace MoulinTables.Run.Witness
open Common Finset SeedEngine Frame
open MoulinCores (bits)
open MoulinTables.Witness (large chains_met rows_ok)

/-- The same rings and the same frame, for other deviations. -/
@[reducible] def ringsAt {p : Profile} (R : Wire.Rings p) (σ : ℝ × ℝ) : Wire.Rings { p with dev := σ } := { R with }
@[reducible] def frameAt {p : Profile} (F : Frame p) (σ : ℝ × ℝ) : Frame { p with dev := σ } := { F with R := ringsAt F.R σ }

/-- **All premises of `JoinedOnEngine` on profile, chains, rings, frame and layouts hold together,** with counted circuits. -/
theorem chained_row : ∃ d : Chains, ChainsFit d ∧ let p : Profile := { large with dev := devs 17 d }
    ∃ F : Frame p, (F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted) ∧ F.most = 128 ∧
      ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → ∀ read, ∃ layout,
        Joined (F := F) (C := C) (C' := C') ⟨layout, read⟩ (2 ^ 256) (bits 256) := by
  obtain ⟨d, fit, ok⟩ := chains_met large (by simp)
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize (frameAt (frame 0 counted) (devs 17 d)) t a) := ⟨_, _, roomy_resize _⟩
  refine ⟨d, fit, resize (frameAt (frame 0 counted) (devs 17 d)) t a,
    ⟨circuitsCounted.1.choose_spec.2, circuitsCounted.2.1.choose_spec.2, circuitsCounted.2.2.choose_spec.2⟩, rfl, fun C C' h read => ?_⟩
  have f := frame_ok 0 counted t a
  have r := rings_ok 0
  have F : (resize (frameAt (frame 0 counted) (devs 17 d)) t a).Ok := ⟨f.1, f.2, f.3, f.4, f.5, f.6, f.7⟩
  obtain ⟨layout, l⟩ := layouts_exist F.preparers room C C' read
  exact ⟨layout, ok, ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7, r.8⟩, F, l, ⟨(by decide : 1 ≤ 8), h⟩, Nat.one_le_two_pow, (sized 0 counted t a).fields.1.ge,
    (sized 0 counted t a).fields.2.1.ge, (sized 0 counted t a).fields.2.2.2.ge⟩

end MoulinTables.Run.Witness
