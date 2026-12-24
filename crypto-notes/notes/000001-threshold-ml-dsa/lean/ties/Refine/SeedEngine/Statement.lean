import Refine.SeedEngine.Statement.Family
import Refine.SeedEngine.Statement.Guards
import Refine.SeedEngine.Statement.Long
import Refine.SeedEngine.Statement.Name
import Refine.SeedEngine.Statement.Roots
import Refine.SeedEngine.Statement.SealedSetup
import Refine.SeedEngine.Statement.Tags
import Refine.SeedEngine.Statement.Tree
import Refine.SeedEngine.Statement.Wide
/-! # The crate seed-engine computes its specification

The namespaces clmul and seed_engine hold the translations of these crates. The engine is translated with its features firm and sealed on,
as in its default build, and all claims speak of this build alone. The files of this folder write specs/seed-engine.md and
section 1 of specs/moulin-on-coverings.md as functions on numbers, bytes and the rings K, F and F_q, and each claim says that calls of the code return and give the values of
these functions. Joined to the model SeedEngine are its points and weights, the triples and levels of the check, the tree,
leaves and slack of the link, the encoding of residues, and the polynomials of slots and covers. Its engine, programs, rules and set-up
are not joined, so Join, pads, the chain, Verdict and the set-up are held against the specification by reading alone.

This file gathers the claims below the batch, Statement/Batch.lean those on batches, Statement/Further.lean those on further rings,
Statement/Later.lean those on sections 10 and 11 (single calls, the builder and runs) and Statement/Guarding.lean those on guards. Statement/Labels.lean
lists labels of F and H' and says that they differ. Families of sets, parts of replies and checks
that fold on slots follow section 1 of specs/moulin-on-coverings.md, and only their points and covers are joined to the model.

*No game is claimed.* The model speaks of abstract programs and of uniform streams, and no theorem carries its bound to the code. No
claim says that masks hide a value, that a false reply in a round makes Verdict fail, or who can compute a reply that passes a test.
*Families.* Keys with no seal lie on all sets (Fit) or on a family of the shape that the calls give (FitOn). Claims that ask for Fit say nothing on families.
Plain plans are not firm and may have guards. They lie on all sets, with no parts of replies and no claims by slot, and under CheckOk a check that folds has one slot. On batches with
no link and no guards the calls of a party are also claimed with parts, claims by slot and coverings (Statement/OnSlots). Plans with parts and a
link have no claim on parties, the two machines are not shown equal, of a target's calls in a batch only start reads the kind of family and none
compares one family with another, and no honest batch on such plans is shown to pass. Not claimed either: that names of set-ups differ, also between versions of the specification, and that second keys, which report a run, are hidden from a dealer of the first.
*Sealed keys.* They lie on all sets, and Either holds of keys with a seal or without. Keys, process, salts, tags and the set-up follow section 12.
The plans of the builder keep the rule on guards, which the rules for parties omit. Plans with guards whose checks fold on two or more slots, which
finish gives, have no claim on parties, and with claims by slot none on round. No claim says what a seal hides, who can compute a tag, that a sealed place stays sealed when a run grows,
or that a count, a salt or a name serves once, in one process or across processes.
*Firm plans.* start and open pass on none, and round refuses them. The calls that the feature firm adds have no claim here, but for the start
of its set-up, on the digest of section 1 of specs/exact-robust.md, and the test that a plan extends another.
*Premises.* Words have 64 bits where Words64 stands. AES-256 and ML-KEM-1024 are outside calls that return and compute some fixed
functions (Aes, Kem.Serves), and the call on the alignment of a buffer returns (Aligns). A draw below a modulus returns if its stream
holds enough such strings (for pads of rounds, covers and weights of ties within a cap of 2^56 bytes). Counts lie under the stated caps. Pours, Keeps and Mends
are laws on the sinks that callers give, and the
claims on draws and on the link meet them.
*Outside.* Each other build of the engine: with firm or sealed off (with sealed off, stop keeps the own lists), or with lab or
whitened on. No claim compares two builds. Outside are also the crate's loop of counter mode in ext.rs, which the law Aes.pour stands for, the forms of clmul on the processor's
instruction, which the default build and all benchmarks take on x86-64, Keccak on eight lanes, the single use of salts, states and
names, the depth of the recursion in hash::absorb, time, wiping and the success of allocation. The compiler, the translators and the models of Rust's library
are trusted. -/
namespace Refine.SeedEngine

/-- The rings, and the calls on them. -/
def Rings : Prop := Fields ∧ Joined ∧ Faithful ∧ Clmul ∧ InK ∧ ListsK ∧ InE ∧ InQ ∧ InF
/-- Byte forms, hashes, long streams and pads. -/
def Tapes : Prop := Takes ∧ Puts ∧ Copies ∧ Wides ∧ Hashes ∧ Lanes ∧ Kappas ∧ PoursLong ∧ StartsPads ∧ AddsPads ∧ AddsPrimes ∧ EndsStrings
/-- Terms, stored keys, the dealer, and the names of batches. -/
def KeysAndNames : Prop := OnTerms ∧ Misses ∧ Stores ∧ Origins ∧ Streams ∧ Pairs ∧ Guards ∧ Deals ∧ Hands ∧ Salts ∧ Names ∧ Requests ∧ Admission ∧ Kinds ∧ Tags ∧
  NamesOrigin ∧ Receipts
/-- The set-up, at holders and coordinator. -/
def SetUp : Prop := Makers ∧ Starts ∧ StartsBeside ∧ Steps ∧ Finishes ∧ Relays ∧ Honest ∧ HonestBeside
/-- Sealed keys, the process and sealed salts. -/
def SealedKeys : Prop := Seal.Forms ∧ Seal.Starts ∧ Seal.Loads ∧ Seal.Attaches ∧ Seal.Derives ∧ Seal.Salts
/-- The start and the end of a sealed set-up, the start on firm terms, and honest runs from both. -/
def SealedSetUp : Prop := Seal.Begins ∧ Seal.Ends ∧ Seal.BeginsFirm ∧ Seal.Honest
/-- Sealed keys exist and serve, and the premises on ML-KEM and on terms can be met. -/
def SealedKeysMet : Prop := Seal.Met ∧ Seal.SetupMet
/-- Families of sets, and keys on them. -/
def Families : Prop := Kin.Coverings ∧ Kin.ForSigners ∧ Kin.OnFamily ∧ Kin.MissesOn ∧ StoresOn ∧ DealsOn ∧ Kin.Met
/-- Bits and trits from residues. -/
def Digits : Prop := Roots ∧ BitsAndTrits
/-- The tree of the link, at dealer and checker. -/
def Trees : Prop := GammaCalls ∧ Coins ∧ Follows ∧ Proves ∧ HonestParts ∧ Eqs ∧ Ladders ∧ Tables
/-- The premises can be met: outside calls that keep the laws on AES and on ML-KEM at once, and keys that fit on all valid terms. -/
def CanHold : Prop := Met ∧ (∀ aes, ∃ (X : seed_engine.Ext) (κ : Kem), Aes X aes ∧ @Kem.Serves κ X) ∧
  ∀ t, Valid t → ∀ me : Aeneas.Std.Usize, me.val < t.n.val → ∃ k, Fit k ∧ k.terms = t ∧ k.me = me
/-- All claims. -/
def Claim : Prop := Rings ∧ Tapes ∧ KeysAndNames ∧ SetUp ∧ SealedKeys ∧ SealedSetUp ∧ SealedKeysMet ∧ Families ∧ Digits ∧ Trees ∧ CanHold

end Refine.SeedEngine
