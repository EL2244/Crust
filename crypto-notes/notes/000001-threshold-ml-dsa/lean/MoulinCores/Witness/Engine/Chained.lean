import MoulinCores.Witness.Engine.Row
import MoulinCores.Witness.SampledRows
import MoulinCores.Statement.Engine.Joined

/-! # The premises of the bound with chains on the engine are met on the row 17 of 25 beside 8 -/
noncomputable section
namespace MoulinCores.Run.Witness
open Common Finset Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame MoulinCores.Witness

/-- The chains of the row. -/
abbrev chains : Chains := ⟨(10, 131015505), (2, 30)⟩
/-- The row at the widths of its chains. -/
abbrev chained : Profile := { seventeen with dev := chains.dev }
/-- A frame at other widths. -/
@[reducible] def widen {p : Profile} (F : Frame p) (v : ℝ × ℝ) : Frame { p with dev := v } := { F with }
theorem widen_ok {p : Profile} {F : Frame p} {t a v} (h : (resize F t a).Ok) : (resize (widen F v) t a).Ok :=
  ⟨h.engine, h.circuits, h.coins, h.lift, h.roles, h.holders, h.points, h.slots, h.sizes, h.tags⟩
theorem widen_rings {p : Profile} {F : Frame p} {t a v ε} (h : (resize F t a).rings.Ok ε) : (resize (widen F v) t a).rings.Ok ε :=
  ⟨h.majority, h.keepers, h.slots, h.split, h.back, h.large, h.one, h.top, h.low⟩
theorem widen_setting {p : Profile} {F : Frame p} {t a v} (h : ∀ C C', C ⊆ C'.1 → @Setting.Ok ((resize F t a).setting C C') ⟨C'⟩)
    (C C') (sub : C ⊆ C'.1) : @Setting.Ok ((resize (widen F v) t a).setting C C') ⟨C'⟩ :=
  letI : ((resize F t a).setting C C').Chosen := ⟨C'⟩
  letI : ((resize (widen F v) t a).setting C C').Chosen := ⟨C'⟩
  { h C C' sub with }
theorem widen_sized {p : Profile} {F : Frame p} {t a v l n}
    (h : ∀ C C', ((resize F t a).setting C C').Sized l ∧ ∀ b, residues (((resize F t a).setting C C').more b).Λ = n) (C C') :
    ((resize (widen F v) t a).setting C C').Sized l ∧ ∀ b, residues (((resize (widen F v) t a).setting C C').more b).Λ = n :=
  have h := h C C'
  ⟨⟨h.1.two, h.1.odd, h.1.star, h.1.digest, h.1.mac⟩, h.2⟩
/-- The frame of the row, at these widths. -/
abbrev wider : Frame chained := widen frame chains.dev

theorem late_widen {e : Engine} {p : Profile} {v} (h : (ontoLate e p).Ok) (w : Profile.Ok { p with dev := v }) :
    Profile.Ok { ontoLate e p with dev := v } := { h with widths := w.widths }
theorem met : chains.Fit ∧ chained.Ok :=
  have met := chains_met (inRuns, chains) (.tail _ (.head _))
  ⟨met.1, late_widen (e := eight) (p := inRuns) seventeen_ok met.2⟩
variable (t a : ℕ)
theorem wider_ok : (resize wider t a).Ok := widen_ok (frame_ok t a)
theorem wider_rings : (resize wider t a).rings.Ok (bits 252) := widen_rings (rings_ok t a)
instance (C : Finset chained.Party) (C' : Sets chained.Party chained.f) : ((resize wider t a).setting C C').Chosen := ⟨C'⟩
theorem wider_setting {C : Finset chained.Party} {C' : Sets chained.Party chained.f} (h : C ⊆ C'.1) : ((resize wider t a).setting C C').Ok :=
  widen_setting (fun _ _ => setting_ok t a) C C' h
theorem wider_sized (C C') : ((resize wider t a).setting C C').Sized 260 ∧ ∀ b, residues (((resize wider t a).setting C C').more b).Λ = 2 ^ 260 :=
  widen_sized (sized t a) C C'

/-- **The premises hold together** at the widths of the chains, with batches of up to 128 and the counts at their caps. -/
theorem chained_row : chains.Serve chained ⟨2 ^ 67, 2 ^ 65⟩ ∧ ∃ F : Frame chained, F.most = 128 ∧ F.rings.Ok (bits 252) ∧
    ∀ (C : Finset chained.Party) (C' : Sets chained.Party chained.f), C ⊆ C'.1 → (F.setting C C').Sized 260 ∧
      (∀ b, residues ((F.setting C C').more b).Λ = 2 ^ 260) ∧ ∀ read, ∃ layout, Joined (F := F) (C := C) (C' := C') ⟨layout, read⟩ (Common.q ^ 11) := by
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize wider t a) := ⟨_, _, roomy_resize wider (by norm_num : 128 * 272 * 23 + 9 * 66 ≤ 2 ^ 20)⟩
  have small : Common.q ^ 11 ≤ 2 ^ 260 := le_trans (by norm_num) (pow_le (m := 253) (by norm_num))
  refine ⟨⟨met.2, met.1, rfl, le_rfl, le_rfl⟩, resize wider t a, rfl, wider_rings _ _, fun C C' h =>
    ⟨(wider_sized _ _ C C').1, (wider_sized _ _ C C').2, fun read => ?_⟩⟩
  obtain ⟨layout, lay⟩ := layouts_exist (wider_ok _ _) room C C' read
  refine ⟨layout, met.2, wider_ok _ _, wider_setting _ _ h, lay, by norm_num, fun c => ?_⟩
  rcases c with _ | _ | b
  · exact le_of_le_of_eq small (wider_sized _ _ C C').1.two.symm
  · exact (residues_galoisField Common.q 11).ge
  · exact le_of_le_of_eq small ((wider_sized _ _ C C').2 b).symm

end MoulinCores.Run.Witness
