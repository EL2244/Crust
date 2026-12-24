import Refine.FrazilRobust.Proof.List.Step
/-! # The claims on a list -/
namespace Refine.FrazilRobust.Proof
open frazil_robust (Ext)
open Aeneas.Std.WP

theorem lists_holds [Ext] : Lists := by
  intro aes hX h hh
  refine ⟨fun l o hl => ⟨Lists.shut_spec hl, ?_, Lists.fit_shut, Lists.accepts_spec hl⟩, fun s μ coin positions born out => ?_⟩
  · rw [Lists.bodies_eq hl]; simp [frazil_robust.list.List.released]
  intro y hy h0 hj hc hp h16 ho
  obtain ⟨⟨l, r⟩, e, x, hx, post⟩ := spec_imp_exists (Lists.start_spec hX hh s μ coin positions born out hy h0 hj hc hp h16 ho)
  exact ⟨x, hx, by rw [e]; exact (spec_ok _).2 post⟩
theorem steps_holds [Ext] : Steps := Lists.steps
theorem keeps_holds [Ext] : Keeps := Lists.keeps

end Refine.FrazilRobust.Proof
