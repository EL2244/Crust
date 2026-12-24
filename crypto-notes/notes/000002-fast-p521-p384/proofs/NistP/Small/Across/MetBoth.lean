import NistP.Small.Across.Met
import NistP.Small.Across.Places
/-! # Foreign can hold on both machines -/
namespace NistP.Small.Across
open Isa Isa.Core Isa.X86 Aeneas.Join
set_option maxRecDepth 100000

theorem Foreign.mono {env p entry stack As As' symbol more control place Y} (h : Foreign env p entry stack As symbol more control place Y) (s : As ⊆ As') :
    Foreign env p entry stack As' symbol more control place Y := fun x m pr w t a b o i => (h x m pr w t a b o i).imp_left (s ·)

/-- STATUS: `Loaded` and `Foreign` are consistent on x86-64, at one place for all calls, which is `Blind`. -/
theorem met_x86 : ∃ env, Loaded env X86.machine ∧ ∀ entry symbol control, ∃ z Y, ∀ more, Foreign env X86.machine entry stack86 [sysV] symbol more control (fun _ => z) Y :=
  foreign_met (by kernel_decide) (by decide)

/-- STATUS: and on AArch64, for each convention. -/
theorem met_a64 : ∀ A ∈ abis, ∃ env, Loaded env A64.machine ∧ ∀ entry symbol control, ∃ z Y, ∀ more,
    Foreign env A64.machine entry stack64 [A] symbol more control (fun _ => z) Y ∧ Foreign env A64.machine entry stack64 abis symbol more control (fun _ => z) Y := fun A hA =>
  (foreign_met (both (Q := fun A => moderate A64.machine A stack64) machine64.2 A hA) (both (Q := fun A => free A) (fun _ _ => rfl) A hA)).imp fun _ h =>
    ⟨h.1, fun e s c => let ⟨pl, Y, x⟩ := h.2 e s c; ⟨pl, Y, fun m => ⟨x m, (x m).mono (by simpa using hA)⟩⟩⟩

end NistP.Small.Across
