import Refine.GlazeLevers.Proof.Lanes.New
import Refine.GlazeLevers.Proof.Coin.Formulas
/-! # The lanes meet their laws -/
noncomputable section
namespace Refine.GlazeLevers.Lanes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_levers Classical
open Glaze (F Four Runs Flow Words64 cshake stream draws)
open Glaze.Argument (sample)
open Mldsa (Gives)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open GlazeLasting (TermsAre Terms nonzero Check.ClaimsAre Check.ClaimIs)
open GlazeLasting.Coin (Has word_zero word_one)
open GlazeLasting.Lanes (placeOf vec_at slice_at vec_get terms_push minus_one while_draws firstKept_lt draw_p_runs nonzero_eq unit claims_push mapM_eq)
open _root_.Glaze.Lasting (root)
open Finset

theorem new_runs [Ext] (w : Words64) {l L r ρ} (far : U64) (k group : Usize) (view : Std.Array U8 64#usize) (h : LayoutIs l L) (hf : far.val < 2 ^ 63) (hr : RecordIs r L ρ)
    (hk : k.val < L.coins) (hg : group.val < L.groups) :
    Runs (claims.Lanes.new l far r k group view) (Lanes.of cshake L far.val ρ k.val group.val (bytes view.val)) fun x y =>
      LanesIs x L y ∧ y.coin = k.val ∧ y.group = group.val := by
  unfold claims.Lanes.new Lanes.of
  refine Glaze.Runs.step (spec_mono (Coin.formulas_spec w h far hf hr k) fun forms hforms => ?_)
  refine Glaze.Runs.step (spec_mono (count_spec w h) fun _ _ => ?_)
  refine Glaze.Runs.step (spec_mono (Coin.squares_of_spec w h hr k) fun squares ⟨nq, hn, hq⟩ => ?_)
  refine Glaze.Runs.step (spec_mono (Coin.opened_of_spec w h hr k) fun opened ⟨nt, hn', ht⟩ => ?_)
  refine Glaze.Runs.map (lanes_runs w h (Coin.crosses_spec w h) k group view hk hg hforms hq hn ht hn' (with_capacity_val _) (with_capacity_val _)) ?_
  rintro ⟨v, d⟩ z - hz
  exact (spec_ok _).2 ⟨hz, rfl, rfl⟩
theorem claim : Lanes.Claim := fun w =>
  ⟨fun far k group view => new_runs w far k group view, count_spec w, shares_ok, fun lambda link _ _ => claims_ok w lambda link⟩
end Refine.GlazeLevers.Lanes
