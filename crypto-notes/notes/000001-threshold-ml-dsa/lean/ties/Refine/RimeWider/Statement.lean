import Refine.RimeWider.Statement.Runs
import Refine.RimeWider.Statement.Sums
/-! # The crate rime-wider computes its specification

The crate is translated to Lean by Charon and Aeneas (Rust.RimeWider). The claims say that its calls compute the steps of
specs/rime-wider.md on all incoming bytes at the nine rows, whatever functions answer the calls of the hashes and of ext.rs with values of the standard lengths. No
game and no bound on forgery is stated in Lean for these designs, so the claims carry none, and no bound of RimeWider is
carried to the code. At the eight rows with all holder sets the shares, rests and estimates are those of that model (Modelled), and
the five rows that draw no family meet its premises on widths (Widths). The ramp row with 30,000 drawn holder sets has Rests alone.

A row may carry the mark of bound sessions, whose own calls Refine.RimeWiderBound covers. The searches find rows with no mark, and
the law on posterior.rs asks that its weights read none.

To read: Statement/World, Shares, Session, Coordinator and Keys write the specification, Statement/Measured adds the Load for
measurements, Statement/Named the heads of messages, and Statement/Calls holds one claim for each call. Statement/Bodies says what the hashes compute and that a signature
verifies, Statement/Sums what shares, rests and masks add up to, and Statement/Runs holds the witnesses. They take steerAt from
Refine.AllLive.Statement, assembleOn and the bounds used on loops from Refine.Mldsa.Abs, and accept, keyCheck and the sampler from
Rime.Model.

States are values here. That a state is used once and that fresh bytes are fresh rests on Rust's moves and on the caller, and no
claim shows it. One name of a key must have one row, and the lists of sets that the Load for measurements and checked_in take have under
2^31 entries. At the four rows with a drawn family, that the stream fills its sets is a premise (Fills), which SHAKE256 meets (Laws) and which carries no privacy. That
cover says Theorem or Groups reads back a constant, and no claim shows the other conditions of a row's theorem: a certified table,
the counts over a drawn family, and a holder set for each pair of honest parties. The weights of section 10 are any numbers that
posterior.rs gives, the means are read mod 2^64 as the code keeps them (Exact says when that is whole), and no claim bounds the
weights or says that they are near the posterior mean. At the four rows on Rime's own test no claim says what keyCheck gives, or
that the exponent, of which accept reads the 64 low bits, stays under 2^64. No claim says that honest runs of key generation agree
on their views, seeds and pair keys, that an entry of round 5 or the seal of a parcel binds or hides, that the seeds of pads and the hedges of signatures
differ across views and messages, how near the sampler and the tests are to their exact distributions, or how often a key check passes
or a session signs. No claim says that an honest party or coordinator is never named, or that names of sessions differ: at Commit a head holds only the name of 16 bytes that the caller picks, and that it serves one session alone rests on the caller. Rows that a caller makes (Row::groups) have one claim, that two Loads refuse them. No claim covers Signer::stored or the module big. Outside stay the
compiler, the translators, the models of Rust's library and of num-bigint, ML-KEM-1024, allocation, timing and wiping. -/
namespace Refine.RimeWider
/-- Relations exist under which all calls of a party, the dealer, the relay and the coordinator compute the specification. -/
def Refines : Prop := ∀ [rime_wider.Ext] φ, Computes φ → ∃ R : Links, KeyClaims φ R ∧ RunClaims φ R ∧
  (∀ x a, R.signer x a → PartyClaims φ R x a) ∧ (∀ y g, R.group y g → DeskClaims φ R y g) ∧ MeasuredClaims φ R ∧
  NamedClaims φ R
end Refine.RimeWider
