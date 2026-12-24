import Refine.NunatakCores.Proof.Layout.Runs
/-! # The claim on the parts of a layout -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open Lay

theorem runsParts_holds : RunsParts := fun W p hp => ⟨slot_runs' W hp, fun _ _ _ _ _ _ hr hs hc e => fresh_runs' W hp hr (by simp) rfl hs hc e,
  fun «from» l known c x c' hN hc hj e => by
    obtain ⟨w0, _, e1, a1⟩ := run_bind_ok e
    obtain ⟨_, _, e2, a2⟩ := run_bind_ok a1
    obtain ⟨j, c1, e3, a3⟩ := run_bind_ok a2
    obtain ⟨core, c2, e4, a4⟩ := run_bind_ok a3
    obtain ⟨y, c3, e5, a5⟩ := run_bind_ok a4
    obtain ⟨columns, c4, e6, a6⟩ := run_bind_ok a5
    obtain ⟨w, c5, e7, a7⟩ := run_bind_ok a6
    obtain ⟨g1, rfl⟩ := item_ok e1
    obtain ⟨n, g2, rfl, rfl⟩ := look_ok e2
    obtain ⟨rfl, rfl⟩ := pure_ok a7
    simp only [Batch.Build.word_of_val] at e3
    obtain ⟨a, b, ab⟩ := List.length_eq_two.1 (show l.counts.val.length = 2 by simp)
    exact spec_mono (top_runs W hp hN rfl (a := a.val) (b := b.val) (by simp [nats, ab]) ⟨hc a (by simp [ab]), hc b (by simp [ab])⟩ hj g1 g2 e3 e4 e5 e6 e7)
      fun ⟨_, _⟩ h => ⟨h.1, h.2.1⟩⟩

end Refine.NunatakCores.Proof
