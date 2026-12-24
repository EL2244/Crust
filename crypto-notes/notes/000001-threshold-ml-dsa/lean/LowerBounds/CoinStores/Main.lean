import LowerBounds.CoinStores.Proof.Met
import LowerBounds.CoinStores.Proof.Pairs
import LowerBounds.CoinStores.Proof.Guess
/-! # Stores of secret coins for any signer set: the theorems -/
namespace LowerBounds.CoinStores.Main

/-- A private linear store for squares holds at least `(N + T - 2)/2` residues a party and slot, in the mean over each `N - T + 1` parties. -/
theorem squares_at_least : SquaresAtLeast := squaresAtLeast
/-- A private linear store for finished coins holds at least `C(N, T)/m` residues a party and slot, in the mean over each `m = N - T + 1` parties. -/
theorem coins_at_least : CoinsAtLeast := coinsAtLeast
/-- Stores of these sizes exist over a large prime field. -/
theorem stores_exist : StoresExist := storesExist
/-- A coin on sums of bits is a finished coin. -/
theorem bits_are_coins : BitsAreCoins := bitsAreCoins
/-- The counts at 17 of 25. -/
theorem counts : Counts := CoinStores.counts
/-- A store of pair products holds at least `T` residues of entropy. -/
theorem pairs : PairsClaim := pairsClaim
/-- What one column tests. -/
theorem column : ColumnClaim := columnClaim
/-- A test of all columns is a move in the game of verdicts. -/
theorem session : SessionClaim := sessionClaim
/-- With no mark a prover learns the digits. -/
theorem no_mark : NoMarkClaim := noMarkClaim
/-- The best chance under a stop. -/
theorem stop : StopClaim := stopClaim
/-- The figures for nine columns of 11 bits. -/
theorem mark_figures : MarkFigures := markFigures

end LowerBounds.CoinStores.Main
