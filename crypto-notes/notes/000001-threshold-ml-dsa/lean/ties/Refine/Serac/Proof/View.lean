import Refine.Serac.Proof.View.Take
import Refine.Serac.Proof.View.Window
/-! # The claims on views -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile Kind)
open Common (Bytes)
variable {p : Profile} {L : view.Limits} {S : ℕ}

theorem onLimits_holds : OnLimits := fun W => ⟨fun _ => limits_spec W, of_spec, holds_spec, fun _ p S parts h hL _ hp =>
  ⟨fun x hx => top_bytes_spec W x h hL (by
      have := blocks_within (S := S) h (part x) (hp ▸ List.mem_map_of_mem hx); have := h.cores.block_eq; simp only [part] at *; omega),
    fun step => ⟨reply_bytes_spec W parts step h hL hp, fun j => sent_bytes_spec W parts step j h hL hp⟩⟩⟩
theorem onViews_holds : OnViews := fun W _ _ S h hL hS => ⟨fun d mu => newView_spec W d mu S h hL hS,
  fun v hv step reply => take_spec W v step reply h hL hv, fun _ _ => shown_inj⟩

end Refine.Serac.Proof
