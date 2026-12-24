-- Written by vectors.py. Do not edit.
import NistP.GoSmall.Words.Vamd64Main
import NistP.GoSmall.Words.VectorSizes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NistP.GoSmall.Words.Vamd64
open Isa

theorem woven384_0_32_32_eval (F w) : Weaves (Trace.pairs false) 0 32 [24, 25, 29, 28, 26, 27, 31, 30, 14, 15, 11, 10, 12, 13, 9, 8, 16, 17, 21, 20, 18, 19, 23, 22, 6, 7, 3, 2, 4, 5, 1, 0] w (code.woven384_0_32_32.eval F w) := weaves_sound rfl (by kernel_decide) F w
/-- STATUS: woven copies the points of the space into the table in the given order. -/
theorem woven384_0_32_32 : Acts text job.woven384_0_32_32.sum (Weaves (Trace.pairs false) 0 32 [24, 25, 29, 28, 26, 27, 31, 30, 14, 15, 11, 10, 12, 13, 9, 8, 16, 17, 21, 20, 18, 19, 23, 22, 6, 7, 3, 2, 4, 5, 1, 0]) :=
  Acts.of checked job.woven384_0_32_32.mem fun F hF x => by rw [hF _ code.woven384_0_32_32 rfl]; exact woven384_0_32_32_eval F x

theorem woven384_2_34_32_eval (F w) : Weaves (Trace.pairs false) 2 34 [24, 25, 29, 28, 26, 27, 31, 30, 14, 15, 11, 10, 12, 13, 9, 8, 16, 17, 21, 20, 18, 19, 23, 22, 6, 7, 3, 2, 4, 5, 1, 0] w (code.woven384_2_34_32.eval F w) := weaves_sound rfl (by kernel_decide) F w
/-- STATUS: woven copies the points of the space into the table in the given order. -/
theorem woven384_2_34_32 : Acts text job.woven384_2_34_32.sum (Weaves (Trace.pairs false) 2 34 [24, 25, 29, 28, 26, 27, 31, 30, 14, 15, 11, 10, 12, 13, 9, 8, 16, 17, 21, 20, 18, 19, 23, 22, 6, 7, 3, 2, 4, 5, 1, 0]) :=
  Acts.of checked job.woven384_2_34_32.mem fun F hF x => by rw [hF _ code.woven384_2_34_32 rfl]; exact woven384_2_34_32_eval F x

theorem woven384_2_66_64_eval (F w) : Weaves (Trace.pairs false) 2 66 [48, 49, 53, 52, 50, 51, 55, 54, 22, 23, 19, 18, 20, 21, 17, 16, 56, 57, 61, 60, 58, 59, 63, 62, 30, 31, 27, 26, 28, 29, 25, 24, 40, 41, 45, 44, 42, 43, 47, 46, 14, 15, 11, 10, 12, 13, 9, 8, 32, 33, 37, 36, 34, 35, 39, 38, 6, 7, 3, 2, 4, 5, 1, 0] w (code.woven384_2_66_64.eval F w) := weaves_sound rfl (by kernel_decide) F w
/-- STATUS: woven copies the points of the space into the table in the given order. -/
theorem woven384_2_66_64 : Acts text job.woven384_2_66_64.sum (Weaves (Trace.pairs false) 2 66 [48, 49, 53, 52, 50, 51, 55, 54, 22, 23, 19, 18, 20, 21, 17, 16, 56, 57, 61, 60, 58, 59, 63, 62, 30, 31, 27, 26, 28, 29, 25, 24, 40, 41, 45, 44, 42, 43, 47, 46, 14, 15, 11, 10, 12, 13, 9, 8, 32, 33, 37, 36, 34, 35, 39, 38, 6, 7, 3, 2, 4, 5, 1, 0]) :=
  Acts.of checked job.woven384_2_66_64.mem fun F hF x => by rw [hF _ code.woven384_2_66_64 rfl]; exact woven384_2_66_64_eval F x

theorem woven384_80_120_32_eval (F w) : Weaves (Trace.pairs false) 80 120 [24, 25, 29, 28, 26, 27, 31, 30, 14, 15, 11, 10, 12, 13, 9, 8, 16, 17, 21, 20, 18, 19, 23, 22, 6, 7, 3, 2, 4, 5, 1, 0] w (code.woven384_80_120_32.eval F w) := weaves_sound rfl (by kernel_decide) F w
/-- STATUS: woven copies the points of the space into the table in the given order. -/
theorem woven384_80_120_32 : Acts text job.woven384_80_120_32.sum (Weaves (Trace.pairs false) 80 120 [24, 25, 29, 28, 26, 27, 31, 30, 14, 15, 11, 10, 12, 13, 9, 8, 16, 17, 21, 20, 18, 19, 23, 22, 6, 7, 3, 2, 4, 5, 1, 0]) :=
  Acts.of checked job.woven384_80_120_32.mem fun F hF x => by rw [hF _ code.woven384_80_120_32 rfl]; exact woven384_80_120_32_eval F x

theorem woven521_0_32_32_eval (F w) : Weaves (Trace.pairs true) 0 32 [24, 25, 29, 28, 26, 27, 31, 30, 14, 15, 11, 10, 12, 13, 9, 8, 16, 17, 21, 20, 18, 19, 23, 22, 6, 7, 3, 2, 4, 5, 1, 0] w (code.woven521_0_32_32.eval F w) := weaves_sound rfl (by kernel_decide) F w
/-- STATUS: woven copies the points of the space into the table in the given order. -/
theorem woven521_0_32_32 : Acts text job.woven521_0_32_32.sum (Weaves (Trace.pairs true) 0 32 [24, 25, 29, 28, 26, 27, 31, 30, 14, 15, 11, 10, 12, 13, 9, 8, 16, 17, 21, 20, 18, 19, 23, 22, 6, 7, 3, 2, 4, 5, 1, 0]) :=
  Acts.of checked job.woven521_0_32_32.mem fun F hF x => by rw [hF _ code.woven521_0_32_32 rfl]; exact woven521_0_32_32_eval F x

theorem woven521_2_34_32_eval (F w) : Weaves (Trace.pairs true) 2 34 [24, 25, 29, 28, 26, 27, 31, 30, 14, 15, 11, 10, 12, 13, 9, 8, 16, 17, 21, 20, 18, 19, 23, 22, 6, 7, 3, 2, 4, 5, 1, 0] w (code.woven521_2_34_32.eval F w) := weaves_sound rfl (by kernel_decide) F w
/-- STATUS: woven copies the points of the space into the table in the given order. -/
theorem woven521_2_34_32 : Acts text job.woven521_2_34_32.sum (Weaves (Trace.pairs true) 2 34 [24, 25, 29, 28, 26, 27, 31, 30, 14, 15, 11, 10, 12, 13, 9, 8, 16, 17, 21, 20, 18, 19, 23, 22, 6, 7, 3, 2, 4, 5, 1, 0]) :=
  Acts.of checked job.woven521_2_34_32.mem fun F hF x => by rw [hF _ code.woven521_2_34_32 rfl]; exact woven521_2_34_32_eval F x

theorem woven521_2_66_64_eval (F w) : Weaves (Trace.pairs true) 2 66 [48, 49, 53, 52, 50, 51, 55, 54, 22, 23, 19, 18, 20, 21, 17, 16, 56, 57, 61, 60, 58, 59, 63, 62, 30, 31, 27, 26, 28, 29, 25, 24, 40, 41, 45, 44, 42, 43, 47, 46, 14, 15, 11, 10, 12, 13, 9, 8, 32, 33, 37, 36, 34, 35, 39, 38, 6, 7, 3, 2, 4, 5, 1, 0] w (code.woven521_2_66_64.eval F w) := weaves_sound rfl (by kernel_decide) F w
/-- STATUS: woven copies the points of the space into the table in the given order. -/
theorem woven521_2_66_64 : Acts text job.woven521_2_66_64.sum (Weaves (Trace.pairs true) 2 66 [48, 49, 53, 52, 50, 51, 55, 54, 22, 23, 19, 18, 20, 21, 17, 16, 56, 57, 61, 60, 58, 59, 63, 62, 30, 31, 27, 26, 28, 29, 25, 24, 40, 41, 45, 44, 42, 43, 47, 46, 14, 15, 11, 10, 12, 13, 9, 8, 32, 33, 37, 36, 34, 35, 39, 38, 6, 7, 3, 2, 4, 5, 1, 0]) :=
  Acts.of checked job.woven521_2_66_64.mem fun F hF x => by rw [hF _ code.woven521_2_66_64 rfl]; exact woven521_2_66_64_eval F x

theorem woven521_80_120_32_eval (F w) : Weaves (Trace.pairs true) 80 120 [24, 25, 29, 28, 26, 27, 31, 30, 14, 15, 11, 10, 12, 13, 9, 8, 16, 17, 21, 20, 18, 19, 23, 22, 6, 7, 3, 2, 4, 5, 1, 0] w (code.woven521_80_120_32.eval F w) := weaves_sound rfl (by kernel_decide) F w
/-- STATUS: woven copies the points of the space into the table in the given order. -/
theorem woven521_80_120_32 : Acts text job.woven521_80_120_32.sum (Weaves (Trace.pairs true) 80 120 [24, 25, 29, 28, 26, 27, 31, 30, 14, 15, 11, 10, 12, 13, 9, 8, 16, 17, 21, 20, 18, 19, 23, 22, 6, 7, 3, 2, 4, 5, 1, 0]) :=
  Acts.of checked job.woven521_80_120_32.mem fun F hF x => by rw [hF _ code.woven521_80_120_32 rfl]; exact woven521_80_120_32_eval F x

theorem woven384 : ∀ e ∈ wovenCalls, e.1 = 8 → ∃ u, Acts text u (Weaves (Trace.pairs false) e.2.1 e.2.2.1 e.2.2.2) ∧ { u with id := 0, fault := none } = wovenSum "384" e := by
  simp only [wovenCalls, List.forall_mem_cons]
  exact ⟨fun _ => ⟨_, woven384_0_32_32, by decide +kernel⟩, fun _ => ⟨_, woven384_2_34_32, by decide +kernel⟩, fun _ => ⟨_, woven384_2_66_64, by decide +kernel⟩, fun _ => ⟨_, woven384_80_120_32, by decide +kernel⟩, nofun, nofun, nofun, nofun, nofun⟩
theorem weaves384 : ∀ e ∈ wovenCalls, e.1 = 8 → ∀ w, ∃ r, Weaves (Trace.pairs false) e.2.1 e.2.2.1 e.2.2.2 w r := by
  simp only [wovenCalls, List.forall_mem_cons]
  exact ⟨fun _ w => ⟨_, woven384_0_32_32_eval default w⟩, fun _ w => ⟨_, woven384_2_34_32_eval default w⟩, fun _ w => ⟨_, woven384_2_66_64_eval default w⟩, fun _ w => ⟨_, woven384_80_120_32_eval default w⟩, nofun, nofun, nofun, nofun, nofun⟩

theorem woven521 : ∀ e ∈ wovenCalls, e.1 = 10 → ∃ u, Acts text u (Weaves (Trace.pairs true) e.2.1 e.2.2.1 e.2.2.2) ∧ { u with id := 0, fault := none } = wovenSum "521" e := by
  simp only [wovenCalls, List.forall_mem_cons]
  exact ⟨nofun, nofun, nofun, nofun, fun _ => ⟨_, woven521_0_32_32, by decide +kernel⟩, fun _ => ⟨_, woven521_2_34_32, by decide +kernel⟩, fun _ => ⟨_, woven521_2_66_64, by decide +kernel⟩, fun _ => ⟨_, woven521_80_120_32, by decide +kernel⟩, nofun⟩
theorem weaves521 : ∀ e ∈ wovenCalls, e.1 = 10 → ∀ w, ∃ r, Weaves (Trace.pairs true) e.2.1 e.2.2.1 e.2.2.2 w r := by
  simp only [wovenCalls, List.forall_mem_cons]
  exact ⟨nofun, nofun, nofun, nofun, fun _ w => ⟨_, woven521_0_32_32_eval default w⟩, fun _ w => ⟨_, woven521_2_34_32_eval default w⟩, fun _ w => ⟨_, woven521_2_66_64_eval default w⟩, fun _ w => ⟨_, woven521_80_120_32_eval default w⟩, nofun⟩

end NistP.GoSmall.Words.Vamd64
