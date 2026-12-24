import Refine.GlazeJoined.Statement.Calls
/-! # The second program for the nonce -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_joined Classical
open Mldsa (Gives)
open Glaze (Runs Words64)

/-- **nonce::build gives the integers of Glaze's program**, on each tested key, each latent in range and each stream. -/
def Nonces : Prop := ∀ [Ext] g A Φ K, Words64 → Made g A Φ → Tested g.row K → nonce.Rounder.new ⦃ r =>
  ∀ (g0 : Slice I128) x d f i, Glaze.ranges.latent x → ints g0.val = x.g.take 256 → Gives d f i →
    Runs (nonce.build d g.samplers r g.public g.follows.score.cell K.tested g0) ((keyOf g A K).nonce (ints g0.val) f i) fun x y =>
      Glaze.nonceOf x.1 = y.1 ∧ Gives x.2 f y.2 ∧ y.1.y.length = Glaze.Dealer.polys g.row.core ∧ (∀ v ∈ y.1.y, Glaze.Small 45 v) ∧
      y.1.cells.length = (setting g A Φ).cells ∧ ∀ c ∈ y.1.cells, c < 2 ^ 11 ⦄

end Refine.GlazeJoined
