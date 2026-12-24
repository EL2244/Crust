import MoulinUnaided.Statement.Joined
/-! # The written draw of the join is right

The claim is on the distribution alone. The conditional draw meets the same premise, and no claim shows that the written draw is feasible. By
code/calc/moulin/solver_draws.py it takes up to `2^34.86` bits for each final call, of which `2^34.83` are for the dithers of 129 ranks and 32 attempts. The
work on its dense forms is not counted. -/
namespace MoulinUnaided.Joined

/-- **The join meets the three premises of `Engine.ClaimDrawn`**, for the programs of key generation, batch and resharing of the standard key (not
with the narrower dithers) in four rounds and the later game `rest`. -/
def DrawsRight : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ), Z.Ok C →
  (Z.setup C R).Ok ∧ (rules n : Moulin.Engine.Rules (Z.setup C R)).Ok ∧ (draw Q Z C R).Right layout
end MoulinUnaided.Joined
