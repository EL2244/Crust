import Common.Coins.Proof
/-! # Few bad coins: top theorems -/
namespace Common.Coins

theorem tables : Tables := tables_hold
theorem claim : Claim := claim_holds
theorem factor : Factor := fun _ _ _ _ _ _ _ _ _ _ bad choose _ _ h0 t0 t1 => claim2 bad choose h0 t0 t1
theorem use : Use := fun A C V Y _ _ _ _ _ _ bad choose => use230 A C V Y bad choose
theorem rowWins : RowWins := fun C V _ _ _ _ => row_wins C V
theorem seenWins : SeenWins := seen_wins
end Common.Coins
