import Pingo.Game.Wire.SimActs

/-! # Pingo: with values minted once, the mirror is the outer layer over the true game -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold
variable {Γ : Family}

theorem minted : Minted := by
  intro Γ C h A fits
  refine (once_pr (mirror C A) fun r => r.2.1 ∧ format r.1.msg ∉ r.2.2.2.truth.msgs ∨ r.2.2.2.truth.bad).trans (le_of_eq ?_)
  rw [wins, ← World.rom_pr, ← World.rom_pr]
  refine Prog.Same.pr ?_ _
  simp only [mirror, play, via_bind, via_sample, via_pure, map_bind, bind_assoc, pure_bind, map_pure]
  refine .right _ fun a => .sample_right _ fun d hd => .right _ fun T => .right _ fun E => ?_
  have hp : (⟨(a, image a.2 d.1), h.more (h.seen d.2)⟩ : Public Γ.X) = ⟨(a, image a.2 d.1), d.2.1⟩ := by rw [(fits d hd).more]
  have ho (p : Public Γ.X) : (fun i => if i ∈ C then some (⟨p, h.part (h.seen d.2) i, ⟨fun _ => none, fun _ => none⟩,
      fun _ => ⟨fun _ _ => none, 0⟩⟩ : State Γ) else none) = opening C p d.2.2 := by
    funext i; unfold opening; split
    · rw [(fits d hd).part i ‹_›]
    · rfl
  simp only [wired, wire, hp, ho, serve_map, bind_map_left]
  refine ((Sim.serve (Sim.move (C := C) (part := d.2.2) (p := ⟨(a, image a.2 d.1), d.2.1⟩)) _ _).left _).trans (.of_eq ?_)
  simp only [down, bind_map_left, via_accepts', via_call]
  rfl
end Pingo.Game
