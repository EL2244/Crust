import Refine.Pingo.Proof.Fold.Check
import Refine.Pingo.Proof.Fold.Turn
/-! # The folding -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Common.Threshold.Witness

theorem folds_spec : Laws → Folds := fun hx _ c t hc h fold μ hμ hl => by
  obtain ⟨s, a, e, hs⟩ := fixed_fold 9 0 t.X t.Y (fun l => (μ[2 * l]!, μ[2 * l + 1]!)) (dig h)
  simp only [Nat.zero_add] at e
  refine ⟨s, ?_, ?_⟩
  · rw [fixed_map]; exact (congrArg (PMF.map Prod.fst) e).trans (PMF.pure_map ..)
  · exact spec_mono (fold_down_spec hx hc h fold hμ hl) fun r hr => by rwa [listed, hs]
theorem checks : Laws → Checks := fun hx _ c t hc h sent fold v μ hv hμ hl => by
  refine ⟨_, _, ?_, check_spec hx hc h sent fold hv hμ hl⟩
  have := fixed_levels (dig h) (fun l => (v[2 * l]!, v[2 * l + 1]!)) 9 0
  simp only [Nat.zero_add] at this
  rw [fixed_bind]
  exact (congrArg (PMF.bind · _) this).trans (PMF.pure_bind ..)
theorem maps : Maps := fun _ =>
  ⟨fun k _ => whole_spec k, fun x c n _ _ => spin_spec x c n, fun k m _ _ => turn_spec k m⟩

end Refine.Pingo
