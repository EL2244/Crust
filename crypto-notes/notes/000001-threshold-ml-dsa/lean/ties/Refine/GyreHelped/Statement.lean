import Refine.GyreHelped.Statement.Runs
import Refine.GyreHelped.Statement.Hash
import Refine.GyreHelped.Statement.Game
import Refine.GyreHelped.Statement.Once
import Refine.GyreHelped.Statement.Hides
import Refine.GyreHelped.Statement.Oracle
/-! # The crate gyre-helped computes the signing layer, the locks and the hand-off of the model

The namespace `gyre_helped` holds the translation of the signer, the coordinator and the hand-off, on the translation of `mldsa`.
In `f x ⦃ r => P r ⦄` the call `f x` returns some `r` for which `P r` holds, so it neither panics nor overflows. Each claim fixes
the whole result: the reply, the new state and the kind of refusal. The claims hold for all oracles in place of `hash.rs` (those of
`Statement/Oracle` for a random one), on a machine with words of 64 bits, for incoming strings shorter than `2^32` bytes and for
fewer than `2^32` attempts and live nonces at a signer.

The games here take the helpers' batches, the circuit and key generation as ideal. `Refine.GyreHelpedBatch` holds the claims on them. No
theorem joins them to these games, and its own games (`Play`) carry the bound of the model's engine.

What the claims leave open:
- Public calls outside the claims, such as `challenge`, `weight_of`, `vector` and `poly_of`, are bound only as the claimed calls
  use them. Some panic on input of the wrong length.
- `IsPublic` is a premise. The fields of `Public` are private to the crate, and `Public.new` gives it (`MakesPublic`).
- Keys pin `kid`, `ρ`, `t` and the shape of the public value under which they were made (`Pins`). That a key comes from key generation or
  from its stored form alone rests on Rust's privacy and on the feature `testing` being off. `load` pins what its string holds
  (`Statement/Store`), so the host keeps the guard secret and never forms or seals a string itself. The caller also owes parts of a key from one
  key generation, and no claim shows this. The coordinator's calls and `collect` take no key, so their caller owes them the true public value.
- The games have no call of `nonce`, `take`, `accept`, `close` or `forget_nonce`, and no bound uses `Pins`, `Drops` or `Gone`.
- Wiping is no step of the translation, so nothing is shown on erasure.
- Labels, MACs and nonces meet a specification of this tie alone. No theorem on the model's `Layer` or `Handoff` speaks of them, and `Statement/Game`
  takes the hand-off as ideal.
- `RealPlays` rests on a premise that nobody can discharge: that no stream of cSHAKE256 runs out of values below `q`. -/
namespace Refine.GyreHelped

/-- One part for each group of calls, with the private `round1`. The public `round1_among` and the stored form have claims of their own (`Statement/Among`, `Statement/Store`). -/
def Claim : Prop := Wide → MakesPublic ∧ MakesKeys ∧ Getters ∧ Formats ∧ Tests ∧ Assembles ∧ Requests ∧ Sends ∧ Collects ∧ Accepts ∧
  Signs ∧ Pins ∧ Drops ∧ Leads ∧ Hashes ∧ RealPlays ∧ AnyPlays
/-- What follows for honest runs, and for the model's game on the code. -/
def Consequences : Prop := Wide → Columns ∧ HandsOff ∧ IsHandoff ∧ Hides ∧ Completes ∧ RunsOnCode ∧ Verifies ∧ Carries ∧ Unforgeable ∧
  Links ∧ Stores ∧ Once ∧ Gone ∧ SendsOnce ∧ Frames ∧ EachKey ∧ Lifts ∧ UnforgeableRO
end Refine.GyreHelped
