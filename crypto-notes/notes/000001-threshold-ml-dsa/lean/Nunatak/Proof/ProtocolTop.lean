import Nunatak.Statement.Protocol
/-! # The protocol's claims from the reduction to the online game and the online claims -/
namespace Nunatak.Protocol

set_option exponentiation.threshold 300 in
theorem unforgeable_of (h1 : Reduces) (h2 : AttemptsBounded) (h3 : Nunatak.Unforgeable) : Unforgeable := by
  intro _ H E M c N L B hN hL
  have a := h1 H E M false c N B hN
  have b := h3 H E N L _ (h2 _ M c N B hN) hL
  dsimp only at a b ⊢
  exact a.trans (add_le_add_left b _)

theorem strongUnforgeable_of (h1 : Reduces) (h2 : AttemptsBounded) (h3 : Nunatak.StrongUnforgeable) :
    StrongUnforgeable := by
  intro _ H E M c N L B hN hL
  have a := h1 H E M true c N B hN
  have b := h3 H E N L _ (h2 _ M c N B hN) hL
  dsimp only at a b ⊢
  exact a.trans (add_le_add_left b _)
end Nunatak.Protocol
