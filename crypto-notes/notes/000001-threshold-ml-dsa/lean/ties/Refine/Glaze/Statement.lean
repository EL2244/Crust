import Refine.Glaze.Statement.Past
import Refine.Glaze.Statement.Apart
import Refine.Glaze.Statement.Check
import Refine.Glaze.Statement.Proved
import Refine.Glaze.Statement.Honest
import Refine.Glaze.Statement.Joined
import Refine.Glaze.Statement.Listed
import Refine.Glaze.Statement.Parts.Centred
import Refine.Glaze.Statement.Parts.Comb
import Refine.Glaze.Statement.Parts.Errors
import Refine.Glaze.Statement.Parts.KeyCheck
import Refine.Glaze.Statement.Parts.Listed
import Refine.Glaze.Statement.Parts.Pins
import Refine.Glaze.Statement.Parts.Start
import Refine.Glaze.Statement.Parts.Tables
import Refine.Glaze.Statement.Parts.Wide
/-! # Glaze's signer and coordinator in Rust

The crate glaze is translated to Lean by Charon and Aeneas (Rust.Glaze), down to Keccak. These claims bound no adversary
of the code. Statement/InBytes carries the bound of Glaze.Game to the text of the steps on random tables, with the test of pair
keys left out. They say that the
code computes the programs of the specification, as Values, Steps and Parts write them, and that it keeps rules which the
lemmas of Glaze take as premises.

* **Calls.** Each call of a signer, on any bytes and in any order, never panics and gives the reply, the refusal and the
  next state of its step. It fails to end only where a function that it calls does. Premises names what these functions
  must meet. The coordinator's sums and Combine compute their functions.
* **Hedges** (Statement/Public). Five public calls hash the caller's bytes (zeros at Prove) with the own key, and then make the call of Calls. All
  other claims speak of the calls below this hash, and the public Pool1 has one more refusal, by tests of this key and of the share. Statement/Hedged
  prices the hash in the game on whole streams.
* **Rules.** Single use, what lies behind a ready pool and a response, and the checks, masks and totals of the model.
* **Play.Claim** (Statement/GamePrograms). At ML-DSA-65 with cells of 10 bits, all replies of a signer are replies of the
  game's party with the code's samplers. Statement/Game lists where code and game differ.
* **Play.OnStreams** (Statement/GameStreams). The code's streams have the laws of the game's typed streams.
* **Honest.** An honest run meets no refusal but three named ones, and its responses add up. No signature is claimed.
* **Steering, Rotations, Sampling, Scoring, Numbers, Tables, KeyCheck.Claim.** These parts compute their programs, and meet notions
  of the model.
* **Wide.Claim.** The 50 numbered rows of specs/glaze-centred.md, their numbers and their scales. The text of the nonce covers
  the third variance of a centred row.
* **Listed.Claim.** The key check in integers, the list, the seed of a deal and load compute their programs. A pass gives the
  model's whole check.
* **Taken.Claim** (Statement/Taken). from_dealer repeats this check and takes its kappa alone.
* **Start.Claim.** The starts of Newton's steps in key::shape compute their program and have 21 bits in stated ranges.
* **Centred.Claim.** The file of a centred row, Centre, Rate, the names and Install compute their programs. No claim says that a
  file which passes Rate makes signing more likely.
* **Play.Shapes, Tests, Loaded, LoadedParts, Printed, StartsServe, InGame, Centred, CentredAll** (Statement/GameShape). key::shape and the keys that test and load give.
* **Third** (Statement/GameThird) and **Gates** (Statement/Gates). The draw at a third variance, its law and its price, and the
  refusals (B5) and (B6).
* **Errors.Claim.** The errors of latent, score and centres against exact arithmetic, and the ranges of a checked key.
* **Joined, AtRows, JoinedListed, Tagged.** The crate's own parts and the verifier of glaze-proof meet Premises, and statements are at
  their row. The text of the steps covers the list, the steering name and the view of a centred row. No game covers such rows here.

What the claims leave open:
* **Distributions.** On uniform bytes the value of each draw of an attempt has the law of the game's routine in fixed point, with
  the code's direction (Play.Laws). No claim goes from seeds to such bytes, or prices the opened counts of tries (Play.Counts).
  At the game's 12 rows its table of precisions holds for the code's series (Play.Sharpened, Play.Printed, Play.StartsServe,
  Play.InGame).
* **The prover and the engine.** The prover is any three functions that do not panic, and coins are any values. That an
  accepted proof has a witness is the premise Extracts, on rows that no claim here fixes before the toss. The
  game's lemma P extracts on its own text of the argument. That the opened link is true also stays a premise of Totals.
* **The dealer** is translated apart (Refine.GlazeDealer). The choice of a row and of u_0 is outside these claims. The check implies the ranges KeyIn on scales below 2^23, and the centres meet their bound on scales up
  to 2^12, if the values of key::shape are near kappa^-1 and phi (Shapes, Close).
  On regular draws the bound follows at all 81 rows (Play.Centred).
* **The group.** dealer::group_plain and group_listed are translated apart, where Refine.Glaze.Dealer.Main.groups gives Made, and MadeListed if install gave the tables. No claim here gives these from bytes, and a signer
  ties the group's T to its key by the scale alone. group_listed compares t0 beside tr, which
  does not cover t0. Deal, the entries of the dealer, Make, the request to the engine, (B0), the task name and the size of a block
  are outside too. A signer reads no byte of the name to fit a key, and install takes a kept pass as it stands (Tagged).
* **Endless draws.** A sampler that rejects runs without end on a stream where it keeps no try.
* **The host.** It takes group and key from the dealer and keeps the key secret. It keeps a signer in memory, never copies
  it, passes fresh seeds, delivers each value of Coins once, and passes to Reveal only a message that it approved. It trusts
  a name in a refusal only over a channel that binds each reply. It loads keys unchanged, gives all parties one description
  of the group, bounds a pool and retires blocks with no pass.
* **Runs.** In Lean the code is shown to reply up to Pool2, up to Pool3 on a centred row, and the text of the steps up to a response. A compiled run of the
  translation (test/glaze-run.sh) goes on to signatures, and is a test.
* **Tools and machine.** The compiler, the translators, the models of Rust's library, allocation, the depth of the stack,
  timing and wiping (a drop is no step). Debug assertions are dropped, as in a release build. The crate is read under cfg(lean), where the wiped box of a signer's coins and pool is Box, so its code is not translated. -/
namespace Refine.Glaze

def Calls : Prop := Refines ∧ Sums ∧ Combines ∧ Accepted
def Rules : Prop := Once ∧ Spent ∧ Tossed ∧ Behind ∧ Apart ∧ Releases ∧ Labels ∧ Totals ∧ OwnPair ∧ MacCheck ∧ Offsets ∧ Cancels
def Honest : Prop := Completes ∧ CodeCompletes
def Steering : Prop := Steers ∧ Picks ∧ Admitted ∧ Weighs ∧ Publics ∧ Signs
def Rotations : Prop := Expands ∧ Applies ∧ Rounds ∧ Stretches
def Sampling : Prop := Normals ∧ Fixes ∧ Directs ∧ Shells ∧ DrawsLatent ∧
  Nonce.Makes ∧ Nonce.Builds ∧ Nonce.Yields ∧ Nonce.Near ∧ Nonce.AsModel ∧ Nonce.Weighted ∧ Nonce.Fills ∧ Nonce.Joins
def Scoring : Prop := Pads ∧ PadsAsModel ∧ Dithers ∧ InUnits
def Numbers : Prop := Tabled ∧ RowsHold ∧ Shelled ∧ Combs
def Tables : Prop := Masses ∧ Series ∧ Sharp ∧ Ends ∧ AsRime

end Refine.Glaze
