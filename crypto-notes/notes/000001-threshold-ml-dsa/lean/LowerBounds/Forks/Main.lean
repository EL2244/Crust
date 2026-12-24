import LowerBounds.Forks.Proof.Price
import LowerBounds.Forks.Proof.Clone
/-! # Two bounds on a group key under a fork -/
namespace LowerBounds.Forks

/-- What safety needs and what suffices, for one nonce and two blocks. -/
theorem price : Price.Claim := Price.Proof.price

/-- What suffices for any number of nonces, blocks and splits. -/
theorem priceMany : Price.Many := Price.Proof.many

/-- Two sets of `N - k` parties meet in the corrupt set and one party if `N ≤ 2k + |C| + 1`. -/
theorem sides : Clone.Sides := Clone.Proof.twoSides

/-- A clone or a restore plays two ordinary runs in one. -/
theorem clone : Clone.Claim := Clone.Proof.clone

/-- Two ordinary runs that spend one nonce give the key to a clone. -/
theorem cloneKey : Clone.Key := Clone.Proof.key

/-- A party that can rejoin from its files can be cloned. -/
theorem rejoin : Clone.Rejoin := Clone.Proof.rejoin

end LowerBounds.Forks
