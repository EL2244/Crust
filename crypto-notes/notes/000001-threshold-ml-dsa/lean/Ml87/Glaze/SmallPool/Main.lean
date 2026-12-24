import Ml87.Glaze.SmallPool.Statement
import Ml87.Glaze.SmallPool.Proof.Secure
import Ml87.Glaze.SmallPool.Proof.Shows
import Ml87.Glaze.SmallPool.Proof.Wire.HonestMain
import Ml87.Glaze.SmallPool.Proof.Wire.Secure
-- At the constants of ML-DSA-87.
/-! # Glaze on a pool of squares: the theorems

Lemmas S1, S2, a part of S3 and variants of Theorem S of proofs/glaze-small-pool.md, on the rows 201 to 207, 221, 222, 223 and 225 in the format of ML-DSA-87.
The tops on values, layouts, counts, witnesses and controls of the program read no row, but for `roundCounts` and `room`, which read rows, and `valuesNeed` and
`unitsNeed`, which stand at 14 bits. `Statement.lean` lists what is outside.

**Model.** The joined form, on the engine with ideal channels, or under `Wire` on its real messages: a trusted dealer, static corruption of fewer than `T`
parties, a classical adversary and random oracles on typed inputs. One approval,
for any set, excuses a message. One command to move the key makes it count as lost, but in `Wire.strictWithCode`, and `Ml87.Glaze.Joined.Refused.swaps` and
`Ml87.Glaze.Joined.swapsDrawn` lift this. The ends are SelfTargetMSIS of ML-DSA-87, MLWE at the
deviations 1 and 0.663 or on a grid near them or near 0.7 and 0.45, which are assumptions of their own, and five instances of ring-LWE and module-LWE with `32 N + 2 r (h + 3)` advantages. The rate `R` is free, work is not counted, and no security level is claimed:
the bounds do not reach category 5.
Openings have no pads, the adversary names the pad of the key step, and the step to real pads is in no claim. The cap on attempts counts requests for pools, refused ones too.
Under `Wire` the engine has `8,192 + 262 r` advantages, the ends also hold a PRF under many keys and collisions of a hash, and a pair has a key for each number of a task. The term for the hash reads whole replies of the model, as `Joined/Main` says.
The network picks family and shape of each pool. `Statement/Secure` and `Wired` give the counts of runs that small pools need, and the limits of the honest run. -/
namespace Ml87.Glaze.SmallPool

theorem values : _root_.Glaze.Game.Joined.OnEngine.Squares.Values := _root_.Glaze.Game.Joined.OnEngine.Squares.values
theorem caps : _root_.Glaze.Game.Joined.OnEngine.Squares.Caps := _root_.Glaze.Game.Joined.OnEngine.Squares.caps
theorem distinct : _root_.Glaze.Game.Joined.OnEngine.Squares.Distinct := _root_.Glaze.Game.Joined.OnEngine.Squares.distinct
theorem products : _root_.Glaze.Game.Joined.OnEngine.Squares.Products := _root_.Glaze.Game.Joined.OnEngine.Squares.products
theorem reading : _root_.Glaze.Game.Joined.OnEngine.Squares.Reading := _root_.Glaze.Game.Joined.OnEngine.Squares.reading
theorem oneMask : _root_.Glaze.Game.Joined.OnEngine.Squares.OneMask := _root_.Glaze.Game.Joined.OnEngine.Squares.oneMask
theorem linkMask : _root_.Glaze.Game.Joined.OnEngine.Squares.LinkMask := _root_.Glaze.Game.Joined.OnEngine.Squares.linkMask
theorem counts : _root_.Glaze.Game.Joined.OnEngine.Squares.Counts := _root_.Glaze.Game.Joined.OnEngine.Squares.counts
theorem roundCounts : _root_.Glaze.Game.Joined.OnEngine.Squares.RoundCounts := _root_.Glaze.Game.Joined.OnEngine.Squares.roundCounts
theorem room : _root_.Glaze.Game.Joined.OnEngine.Squares.Room := _root_.Glaze.Game.Joined.OnEngine.Squares.room
theorem chosen : _root_.Glaze.Game.Joined.OnEngine.Squares.Chosen := _root_.Glaze.Game.Joined.OnEngine.Squares.chosen
theorem kinds : _root_.Glaze.Game.Joined.OnEngine.Squares.Kinds := _root_.Glaze.Game.Joined.OnEngine.Squares.kinds
theorem fits : _root_.Glaze.Game.Joined.OnEngine.Squares.Fits := _root_.Glaze.Game.Joined.OnEngine.Squares.fits
theorem gives : _root_.Glaze.Game.Joined.OnEngine.Squares.Gives := _root_.Glaze.Game.Joined.OnEngine.Squares.gives
theorem toSession : _root_.Glaze.Game.Joined.OnEngine.Squares.ToSession := _root_.Glaze.Game.Joined.OnEngine.Squares.toSession
theorem ordered : _root_.Glaze.Game.Joined.OnEngine.Squares.Ordered := _root_.Glaze.Game.Joined.OnEngine.Squares.ordered
theorem secure : _root_.Glaze.Game.Joined.OnEngine.Squares.Secure := _root_.Glaze.Game.Joined.OnEngine.Squares.secure
theorem closed : _root_.Glaze.Game.Joined.OnEngine.Squares.Closed := _root_.Glaze.Game.Joined.OnEngine.Squares.closed
theorem inNumbers : _root_.Glaze.Game.Joined.OnEngine.Squares.InNumbers := _root_.Glaze.Game.Joined.OnEngine.Squares.inNumbers
theorem withSamplers : _root_.Glaze.Game.Joined.OnEngine.Squares.WithSamplers := _root_.Glaze.Game.Joined.OnEngine.Squares.withSamplers
theorem withCode : _root_.Glaze.Game.Joined.OnEngine.Squares.WithCode := _root_.Glaze.Game.Joined.OnEngine.Squares.withCode
theorem named : _root_.Glaze.Game.Joined.OnEngine.Squares.Named := _root_.Glaze.Game.Joined.OnEngine.Squares.named_tasks
theorem plays : _root_.Glaze.Game.Joined.OnEngine.Squares.Plays := _root_.Glaze.Game.Joined.OnEngine.Squares.plays
theorem signs : _root_.Glaze.Game.Joined.OnEngine.Squares.Signs := _root_.Glaze.Game.Joined.OnEngine.Squares.signs
theorem valuesMet : _root_.Glaze.Game.Joined.OnEngine.Squares.ValuesMet := _root_.Glaze.Game.Joined.OnEngine.Squares.valuesMet
theorem valuesNeed : _root_.Glaze.Game.Joined.OnEngine.Squares.ValuesNeed := _root_.Glaze.Game.Joined.OnEngine.Squares.valuesNeed
theorem falseForm : _root_.Glaze.Game.Joined.OnEngine.Squares.FalseForm := _root_.Glaze.Game.Joined.OnEngine.Squares.falseForm
theorem groups : _root_.Glaze.Game.Joined.OnEngine.Squares.Groups := _root_.Glaze.Game.Joined.OnEngine.Squares.groups
theorem unitsNeed : _root_.Glaze.Game.Joined.OnEngine.Squares.UnitsNeed := _root_.Glaze.Game.Joined.OnEngine.Squares.unitsNeed
theorem squareShows : _root_.Glaze.Game.Joined.OnEngine.Squares.SquareShows := _root_.Glaze.Game.Joined.OnEngine.Squares.squareShows
theorem twiceShows : _root_.Glaze.Game.Joined.OnEngine.Squares.TwiceShows := _root_.Glaze.Game.Joined.OnEngine.Squares.twiceShows
theorem Wire.toSession : _root_.Glaze.Game.Joined.OnEngine.Wire.Squares.ToSession := _root_.Glaze.Game.Joined.OnEngine.Wire.Squares.toSession
theorem Wire.ordered : _root_.Glaze.Game.Joined.OnEngine.Wire.Squares.Ordered := _root_.Glaze.Game.Joined.OnEngine.Wire.Squares.ordered
theorem Wire.secure : _root_.Glaze.Game.Joined.OnEngine.Wire.Squares.Secure := _root_.Glaze.Game.Joined.OnEngine.Wire.Squares.secure
theorem Wire.withCode : _root_.Glaze.Game.Joined.OnEngine.Wire.Squares.WithCode := _root_.Glaze.Game.Joined.OnEngine.Wire.Squares.withCode
theorem Wire.strictWithCode : _root_.Glaze.Game.Joined.OnEngine.Wire.Squares.StrictWithCode := _root_.Glaze.Game.Joined.OnEngine.Wire.Squares.strictWithCode
theorem Wire.playable : _root_.Glaze.Game.Joined.OnEngine.Wire.Squares.Playable := _root_.Glaze.Game.Joined.OnEngine.Wire.Squares.playable
theorem Wire.signs : _root_.Glaze.Game.Joined.OnEngine.Wire.Squares.Signs := _root_.Glaze.Game.Joined.OnEngine.Wire.Squares.signs

end Ml87.Glaze.SmallPool
