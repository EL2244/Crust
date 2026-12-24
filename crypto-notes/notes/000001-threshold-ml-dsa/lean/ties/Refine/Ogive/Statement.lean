import Refine.Ogive.Statement.Bodies
import Refine.Ogive.Statement.KeysRun
import Refine.Ogive.Statement.Making
import Refine.Ogive.Statement.Once
import Refine.Ogive.Statement.Rows
import Refine.Ogive.Statement.Session
/-! # The crate ogive computes its specification

The crate is translated to Lean by Charon and Aeneas (Rust.Ogive). The claims say that its public calls compute the steps of
specs/ogive.md on all incoming bytes, in the three forms and at the 16 rows, for all outside calls that meet the laws of
Computes. Under these laws F, ML-DSA-87, ML-KEM-1024 and the weights of a pool's check are any functions, and the hashes of
FIPS 204, Verify of ML-DSA-65 and the draw of a point are as the standard and that file say. The framed hash absorbs through the
finite state of a sponge and gives streams of Keccak-p, so no random oracle fits its laws. These claims carry no bound on forgery.
Refine.OgiveGame plays the text of the keeper in the games of Ogive, on tables in place of these hashes.

To read: Statement/World, Halves, Draws, State and Public write values, and Keys, Keygen, Circuit, Check, Making, Blocks, Lists,
Stage, Chain, Desk and Session write the steps, each with one claim for each call. Values holds the laws on outside calls and the
readings of rows, groups, signers and finished pools. Bodies says what the outside calls compute, Once what one keeper uses once,
frees and lists, and Agrees what parties on agreeing states give the coordinator. No claim shows that a run sets up these states.
The claims on stages and chains read the helpers of the steps and do not chain, and none covers the seals or the coin of three
signers, or shows that responses add to y + c s1. KeysRun, Runs, Calls and Signed hold witnesses at toy functions. All but KeysRun
have parts made by hand, and a signature is reached by the coordinator and one party of two pairs alone. No witness opens a second block on a pool or returns an attempt to the coordinator's stock.
The files take Steer, Rime's test and its key check from Rime.Model and AllLive, the sampler from
there and from Refine.Gauss, the levels of a pool's check from Nunatak.Engine.Check, and ExpandA, Combine and Verify from
Fips204, with the bounds on loops of Refine.Mldsa.

Where specs/ogive.md is silent or leaves a choice the functions follow the code. This holds for the kinds and the order of refusals, the
freedoms that section 13 names, and a few small steps that the files mark. The claims see an order of tests only where the kinds
of refusal differ. A field of a private state that no call
reads again is not bound.

States are values here. That a state is used once, that fresh bytes are fresh, that a party has one keeper and that the record of a pool has one coordinator
rest on Rust's moves and on the caller. One gid has one set of terms and one pid
one form, which runs of the crate meet but for a collision of the hash. A List request and a message have at most 2^30 bytes, and a coordinator holds at most 2^30 free attempts. The
check of a pool of three signers asks that each of the 4 or 10 streams from which a step draws a point holds a draw that is no node
(Making.Ends), which no proof shows of SHAKE256. The constants of the grids and of the score are those that specs/ogive.md prints, and the integers behind the table of a kit
meet its formula (Massed). No claim says how near the samplers, the score or the kits are to their
exact laws. No claim says that honest parties agree on views, keys, pools or coins, that a second block on a pool opens, that the link strings and the free attempts of the coordinator are those of the parties, that a signature needs approvals across parties,
that two names of attempts mean two nonces, that a kit holds the verdict bits of an arc, that a false gate fails the check, that pads, seals and chains hide or bind, or how often a key check passes or a list signs.
Outside stay derived equality and printing, the compiler, the translators, the models of Rust's library, of num-bigint and of the
marks for timing tests, ML-KEM-1024, allocation, timing and wiping. -/
namespace Refine.Ogive
/-- Rows, descriptions, Check and Recover. -/
def Recovers : Prop := ∀ [ogive.Ext] φ, Computes φ → RowClaims ∧ KeyClaims φ
/-- Key generation, at a party and at the relay. -/
def Generates : Prop := ∀ [ogive.Ext] φ, Computes φ → ∃ run relay, KeygenClaims φ run relay
/-- The making of pools, at a party and at the relay. -/
def Makes : Prop := ∀ [ogive.Ext] φ, Computes φ → Pools φ
/-- All calls of a keeper, under one relation. -/
def Keeps : Prop := ∀ [ogive.Ext] φ, Computes φ →
  ∃ keeper, BlockClaims φ keeper ∧ ListClaims φ keeper ∧ StageClaims φ keeper ∧ ChainClaims φ keeper
/-- All calls of the coordinator on blocks and lists, under one relation. -/
def Coordinates : Prop := ∀ [ogive.Ext] φ, Computes φ →
  ∃ desk block run, DeskClaims φ desk block ∧ SessionClaims φ desk run
end Refine.Ogive
