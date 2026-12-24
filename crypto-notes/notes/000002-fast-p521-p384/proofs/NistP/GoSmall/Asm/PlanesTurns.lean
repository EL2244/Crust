import NistP.GoSmall.Asm.PlanesLoops
import NistP.GoSmall.Asm.PlanesLanes
import NistP.GoSmall.Asm.Loops.Fences
import NistP.GoSmall.Asm.Loops.Double3840
import NistP.GoSmall.Asm.Loops.Double3841
import NistP.GoSmall.Asm.Loops.Double3842
import NistP.GoSmall.Asm.Loops.Double384Ends
import NistP.GoSmall.Asm.Loops.Steps3840
import NistP.GoSmall.Asm.Loops.Steps3841
import NistP.GoSmall.Asm.Loops.Steps3842
import NistP.GoSmall.Asm.Loops.Steps3843
import NistP.GoSmall.Asm.Loops.Steps3844
import NistP.GoSmall.Asm.Loops.Steps3845
import NistP.GoSmall.Asm.Loops.Steps384Ends
import NistP.GoSmall.Asm.Loops.TurnDouble384
import NistP.GoSmall.Asm.Loops.TurnSteps384
import NistP.GoSmall.Asm.Loops.Double5210
import NistP.GoSmall.Asm.Loops.Double5211
import NistP.GoSmall.Asm.Loops.Double5212
import NistP.GoSmall.Asm.Loops.Double521Ends
import NistP.GoSmall.Asm.Loops.Steps5210
import NistP.GoSmall.Asm.Loops.Steps5211
import NistP.GoSmall.Asm.Loops.Steps5212
import NistP.GoSmall.Asm.Loops.Steps5213
import NistP.GoSmall.Asm.Loops.Steps5214
import NistP.GoSmall.Asm.Loops.Steps5215
import NistP.GoSmall.Asm.Loops.Steps521Ends
import NistP.GoSmall.Asm.Loops.TurnDouble521
import NistP.GoSmall.Asm.Loops.TurnSteps521
/-! # double and steps in ifma_amd64.s -/
namespace NistP.GoSmall.Asm.Planes
open Isa Isa.Core Isa.X86 Trace Turns
set_option maxRecDepth 100000

theorem spans {α p at'} {s : ℕ → List (ℕ × ℕ)} {f : α → ℕ × ℕ} {l : List α} (h : l.all fun c => within (s (f c).1) (s (f c).2)) :
    ∀ c ∈ l, ∀ x (v : ZMod p), Inside at' (s (f c).1) x v → Inside at' (s (f c).2) x v := fun c m _ _ k => k.mono (List.all_eq_true.1 h c m)

variable {env : Env} (hl : Loaded env ifma)
include hl

/-- STATUS: double384, as Go linked it, does its task in constant time. -/
theorem double384_ok : Performs env ifma "Lgo_double384" { a64 := false, guard := true, below := 24 } (planes false) params384.p "double" := by
  have u : ∀ u ∈ double384.uses, u.Valid env ifma given := List.forall_mem_singleton.2 (fence_valid hl fenced384)
  obtain ⟨T, h⟩ := turns_sound hl double384.fine u (gs := [double384.part0, double384.part1, double384.part2].map (Part given 2 double384.state.length)) double384.heads (relates plain double384.first) rfl
    (fun | 0, _, rfl => relates plain double384.ok0 | 1, _, rfl => relates plain double384.ok1 | 2, _, rfl => relates plain double384.ok2) double384.again double384.last fun _ => ends
  refine ⟨double384.entry, by kernel_decide, T, fun args t w s u e E => ?_⟩
  obtain ⟨k, s', a, b, c, d⟩ := h _ args t w s u (fits_double (by decide) e).1 (fits_double (nD := 0) (e := 0) (r := 0) (ps := []) (cs := []) (ms := []) (u := default) (sn := 0) (by decide : 8 ≤ 11) e).2 E
  exact ⟨k, s', a, b, does_double rfl rfl Cuts.holds384 (spans (f := (·, 18)) (by decide +kernel)) double384.enter double384.turn c, d⟩

/-- STATUS: steps384, as Go linked it, does its task in constant time. -/
theorem steps384_ok : Performs env ifma "Lgo_steps384" { a64 := false, guard := true, below := 24 } (planes false) params384.p "steps" := by
  have u : ∀ u ∈ steps384.uses, u.Valid env ifma given := List.forall_mem_singleton.2 (fence_valid hl fenced384)
  obtain ⟨T, h⟩ := turns_sound hl steps384.fine u (gs := [steps384.part0, steps384.part1, steps384.part2, steps384.part3, steps384.part4, steps384.part5].map (Part given 2 steps384.state.length)) steps384.heads (relates plain steps384.first) rfl
    (fun | 0, _, rfl => relates plain steps384.ok0 | 1, _, rfl => relates plain steps384.ok1 | 2, _, rfl => relates plain steps384.ok2 | 3, _, rfl => relates plain steps384.ok3 | 4, _, rfl => relates plain steps384.ok4 | 5, _, rfl => relates plain steps384.ok5) steps384.again steps384.last fun _ => ends
  refine ⟨steps384.entry, by kernel_decide, T, fun args t w s u e E => ?_⟩
  obtain ⟨k, s', a, b, c, d⟩ := h _ args t w s u (fits_steps (by decide) e).1 (fits_steps (nD := 0) (e := 0) (r := 0) (ps := []) (cs := []) (ms := []) (u := default) (sn := 0) (by decide : 8 ≤ 11) e).2 E
  exact ⟨k, s', a, b, does_steps rfl rfl Cuts.holds384 (spans (f := fun c => (17, c)) (by decide +kernel)) (spans (f := id) (by decide +kernel)) steps384.turn c, d⟩

/-- STATUS: double521, as Go linked it, does its task in constant time. -/
theorem double521_ok : Performs env ifma "Lgo_double521" { a64 := false, guard := true, below := 24 } (planes true) params521.p "double" := by
  have u : ∀ u ∈ double521.uses, u.Valid env ifma given := List.forall_mem_singleton.2 (fence_valid hl fenced521)
  obtain ⟨T, h⟩ := turns_sound hl double521.fine u (gs := [double521.part0, double521.part1, double521.part2].map (Part given 2 double521.state.length)) double521.heads (relates plain double521.first) rfl
    (fun | 0, _, rfl => relates plain double521.ok0 | 1, _, rfl => relates plain double521.ok1 | 2, _, rfl => relates plain double521.ok2) double521.again double521.last fun _ => ends
  refine ⟨double521.entry, by kernel_decide, T, fun args t w s u e E => ?_⟩
  obtain ⟨k, s', a, b, c, d⟩ := h _ args t w s u (fits_double (by decide) e).1 (fits_double (nD := 0) (e := 0) (r := 0) (ps := []) (cs := []) (ms := []) (u := default) (sn := 0) (by decide : 11 ≤ 11) e).2 E
  exact ⟨k, s', a, b, does_double rfl rfl Cuts.holds521 (spans (f := (·, 18)) (by decide +kernel)) double521.enter double521.turn c, d⟩

/-- STATUS: steps521, as Go linked it, does its task in constant time. -/
theorem steps521_ok : Performs env ifma "Lgo_steps521" { a64 := false, guard := true, below := 24 } (planes true) params521.p "steps" := by
  have u : ∀ u ∈ steps521.uses, u.Valid env ifma given := List.forall_mem_singleton.2 (fence_valid hl fenced521)
  obtain ⟨T, h⟩ := turns_sound hl steps521.fine u (gs := [steps521.part0, steps521.part1, steps521.part2, steps521.part3, steps521.part4, steps521.part5].map (Part given 2 steps521.state.length)) steps521.heads (relates plain steps521.first) rfl
    (fun | 0, _, rfl => relates plain steps521.ok0 | 1, _, rfl => relates plain steps521.ok1 | 2, _, rfl => relates plain steps521.ok2 | 3, _, rfl => relates plain steps521.ok3 | 4, _, rfl => relates plain steps521.ok4 | 5, _, rfl => relates plain steps521.ok5) steps521.again steps521.last fun _ => ends
  refine ⟨steps521.entry, by kernel_decide, T, fun args t w s u e E => ?_⟩
  obtain ⟨k, s', a, b, c, d⟩ := h _ args t w s u (fits_steps (by decide) e).1 (fits_steps (nD := 0) (e := 0) (r := 0) (ps := []) (cs := []) (ms := []) (u := default) (sn := 0) (by decide : 11 ≤ 11) e).2 E
  exact ⟨k, s', a, b, does_steps rfl rfl Cuts.holds521 (spans (f := fun c => (17, c)) (by decide +kernel)) (spans (f := id) (by decide +kernel)) steps521.turn c, d⟩

end NistP.GoSmall.Asm.Planes
