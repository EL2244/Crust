import Refine.Pingo.Statement.Field
import Refine.Pingo.Statement.Wire
import Refine.Pingo.Statement.Fold
import Refine.Pingo.Statement.Seeds
import Refine.Pingo.Statement.Score
import Refine.Pingo.Statement.Joined
import Refine.Pingo.Statement.Rules
import Refine.Pingo.Statement.EngineOwn
import Refine.Pingo.Statement.Steering
/-! # Pingo's parts in Rust

Parts of the crate pingo are translated to Lean by Charon and Aeneas (Rust.Pingo), down to Keccak. The claims say that these
parts compute functions of the model Pingo (the field, the rows and tables, the squares, trees, the folding, masks and points
from seeds, the score, the draws of an attempt, the rotation, steering, the relation and the engine), or of the tie's own text (the wire, the hashes and the steps of a
signer on bytes). Statement.Shape, Store, Keys, Reloads, Rounds and Glue cover the key check, the store and key generation (Rust.PingoKeys). Statement.Bound, BoundKeys, BoundWhole, Late and LateSteps cover the bound forms (Rust.PingoBound). Statement.Rules speaks of the steps alone, and Statement.Plays, Apart and Code join them to the model's party. No claim
bounds an adversary.

**Outside.** Two calls of the rotation that read floats, ML-KEM and ML-DSA-87 enter as premises, and no claim
says that the code meets them. No claim joins the engine's setting to the game's ideal coins. The coordinator, apart from
Combine, is not translated, and no claim joins the public key of a record to the pieces that a store holds. black_box and ct::open are read as the identity, wiping as no step, memory::Wiped as Box, and the allocator never refuses.

The crate's own draws meet the premises of the steps under Prompt (each queue of the rounding ends within 2^56 turns), which is
not shown. In the claims on the steps, seeds, shares and tr are any values of their form. Statement.Whole composes load, the key
and the code's own calls up to the premises of the steps.

**Departures from the model.** Streams of cSHAKE256 stand for oracles and tapes. Elements are 255 bits and masks 80 bits, reduced,
where the game has uniform values. Integer pieces stand at running places of one stream. Statement.Steps lists the departures of the steps. -/
