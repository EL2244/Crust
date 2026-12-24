import Block.Played.Proof.Joined
import Block.Played.Proof.Listed
/-! # Witnesses with corrupt parties, a resharing and a list of attempts on the engine -/
namespace Block.Played.Main
theorem plays [Block.Joined.Params] : Plays := Played.plays
theorem plays_lists [Block.Joined.Params] : Listed.Plays := Listed.plays
end Block.Played.Main
