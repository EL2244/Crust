import Refine.GlazeJoined.Proof.Nonce.Samplers
import Refine.GlazeJoined.Proof.Base.RowSizes
import Refine.GlazeJoined.Statement.Nonce
/-! # The second program for the nonce -/
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_joined
open Glaze.Nonce (restOf KeyIn)

theorem Fast.nonces : Nonces := by
  intro _ g A Φ K hw hm ht
  refine spec_mono Fast.new_spec fun r hr g0 x d f i hx e0 hd => ?_
  obtain ⟨s1, -, s2, -, -, -, -, -, s3, -⟩ := hm.follows.score.1
  have fm : g.public.format = g.row.core.format := hm.key.2.1
  have made := Fast.samplers_spec g.follows.score K.tested (by rw [s3]; exact ht.variances) (s1 ▸ ht.range)
  rw [hm.samplers, spec_ok, s1, ← fm] at made
  have range := ht.range
  rw [← fm] at range
  have sc : (restOf K.tested).scale ≤ 2520 := by
    have := (row_sizes hm.row.1).scale
    have := ht.rest.1
    show K.tested.rest.scale.val ≤ _
    rw [ht.rest.2.1]; omega
  have l0 : g0.length = 256 := by
    have := congrArg List.length e0
    rw [List.length_take, hx.1] at this
    simpa [ints] using this
  refine ((Fast.build_runs hw made r hr g.public A rfl rfl hm.key.1.matrix _ s2 K.tested rfl (fm ▸ ht.rest.2.2) range sc d hd g0 l0
    (e0 ▸ Glaze.Nonce.lifted_le hx)).also fun y e => Glaze.Nonce.yields _ _ _ A 4092 11 x f i range rfl hx y (e0 ▸ e)).mono ?_
  rintro a y - ⟨⟨h1, h2⟩, -, h3, h4, -, -, -, h5, h6⟩
  exact ⟨h1, h2, by rw [h3, Glaze.Dealer.polys, fm], h4, h5, h6⟩

end Refine.GlazeJoined
