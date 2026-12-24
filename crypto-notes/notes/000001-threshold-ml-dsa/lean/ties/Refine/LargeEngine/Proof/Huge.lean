import Refine.LargeEngine.Proof.Huge.Duals
import Refine.LargeEngine.Proof.Huge.Lagrange
import Refine.LargeEngine.Proof.Laws.Wide
/-! # Elements and matrices modulo 2^128 -/
namespace Refine.LargeEngine.Proof
open Aeneas.Std.WP Refine.SeedEngine Huge

theorem onHuge_holds : OnHuge := fun h =>
  have : Laws large_engine.base.Wide.Insts.Large_engineBaseBaseU64 .Wide := (held_wide h).toLaws
  ⟨fun _ _ e => spec_mono (big_spec e) fun _ => big_iff.2,
    fun a b _ _ ha hb => spec_mono (mul_spec a b) fun _ e => big_iff.2 (by rw [e, big_iff.1 ha, big_iff.1 hb]),
    fun _ _ _ _ hx hy cap => lagrange_spec hx cap hy fun _ _ => Points.inverse_spec (ρ := .Wide) nofun,
    matrix_spec, expand_spec, invert_spec, duals_spec⟩

end Refine.LargeEngine.Proof
