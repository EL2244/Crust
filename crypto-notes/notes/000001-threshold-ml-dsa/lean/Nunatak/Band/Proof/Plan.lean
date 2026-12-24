import Nunatak.Band.Statement
/-! # The protocol's claim from its two layers -/
namespace Nunatak.Band.Protocol

theorem unforgeable_of (hr : Reduces) (hb : AttemptsBounded) (ho : Band.Unforgeable) : Unforgeable := by
  intro H expandA M c N n L B hB hL
  have h := ho H expandA N L (toOnline _ c B) (hb _ M c N n B hB) hL
  have h0 := hr H expandA M false c N n B hB
  have h1 := hr H expandA M true c N n B hB
  dsimp only at h h0 h1 ⊢
  exact ⟨by linarith [h.1], by linarith [h.2]⟩
end Nunatak.Band.Protocol
