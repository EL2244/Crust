import Refine.MoulinCore.Statement.Readings.Held
import Refine.MoulinMajority.Hashes.Statement.Calls
import Refine.MoulinHelped.Statement.Coordinator
import Refine.MoulinHelped.Statement.Party
import Rust.MoulinMajority.Funs.Suite
/-! # What a table covers, and what a clash of digests means

The claims of Refine.MoulinHelped.refines run the code on a *table* (Statement/Tables.lean), which holds one value of each
random function of the game, a KEM, and the bytes that the game does not draw. This unit says which outside calls are those
of a table, what the model reads from them, and which collisions stand behind the event Clash. The two premises on the calls
stand in Refine/MoulinMajority/Hashes/Statement/Calls.lean, and no theorem shows them for the real calls.

*What it serves.* With 64-bit words and a setup that is Laid, PartyClaim and CoordinatorClaim hold at each table with a Sized KEM,
so they hold at all calls that Covered admits (Serves). The calls fix the oracles of a table but not its KEM, and KemLaws asks no
correctness of ML-KEM.

*What it does not serve.* Transfer, Bounded, Unforgeable, FromKeyOnly and Refine.MoulinHelped.same draw the game's functions beside a
fixed value of Rest and a fixed KEM, and no claim here gives the distribution of a table. So no bound is carried to a game that
draws SHAKE128, SHAKE256 past byte 256, or G and Prf past byte 2^25 at random, or to the standard functions. The real ML-KEM
calls SHA3-512, SHAKE256 and SHAKE128 with no label, and its SampleNTT reads inputs of the form that ExpandA reads, at a seed
that an attacker can choose. No claim covers this overlap.

*Price.* No claim bounds the chance of Clash. A cheater chooses both strings, so collision resistance is needed. For random
functions and n classical calls, the estimate is n^2 / 2^513 each for Hash and for 64 bytes of SHAKE256, and n^2 / 2^1537
for 192 bytes of G, which is about 2^-256 in all at n = 2^128 and reaches 1 at n = 2^256. For n quantum calls the known
order is n^3 / 2^512, up to a constant, which is 2^-128 at n = 2^128 and passes 1 by n = 2^171. The bounds of refines admit
2^258 calls, and their own hash terms pass 1 from about 2^252 classical calls on. The count n takes in the replays that Clash names and the code
skips. The standards rate SHA3-512, and SHAKE256 and cSHAKE256 with 64 bytes or more, at 256 bits against classical
collisions, so the real G gains nothing from its longer output.

*Code.* DigestIsCode names hash_long of moulin-core and a label of moulin-majority, on the hand-written models of the calls lanes and
hash. Serves takes its premises from refines, so a change in Rust would leave it true and void, and it does not guard against
a new outside call. The other claims are about tables and readings, so no change inside a Rust function can break them. -/
noncomputable section
namespace Refine.Helped
open _root_.MoulinHelped Common Common.ExpandA Moulin.Proof Aeneas.Std moulin_core Coordinator Refine.MoulinMajority.Calls
open Moulin.Engine (nth)

/-! ## Tables -/
/-- Five functions are those of a table, beside any KEM of the model, exactly if their streams are full. -/
def Tabled : Prop := ∀ (Y : moulin_core.Ext) (K : Kem), (∃ X : Tables, X.core = Y ∧ X.K = K) ↔ FullStreams Y
/-- The eight outside calls are those of a table with the lengths of ML-KEM-1024 exactly if the streams are full and the laws
hold. -/
def Covered : Prop := ∀ E : moulin_majority.Ext, (∃ X : Tables, X.ext = E ∧ Sized X.K) ↔ FullStreams E.toExt ∧ KemLaws E
/-- The claims on calls of parties and of the coordinator hold at a table with the given calls. -/
def Serves : Prop := PartyClaim → CoordinatorClaim → System.Platform.numBits = 64 → ∀ (G : Setup) (E : moulin_majority.Ext), Laid G →
  FullStreams E.toExt → KemLaws E → ∃ X : Tables, X.ext = E ∧ Sized X.K ∧
    KeyGenClaim X G ∧ ReshareClaim X G ∧ BatchClaim X G ∧ Storage X G ∧ KeyGenRefuses X ∧ ReshareRefuses X ∧ BatchRefuses X ∧
    PreparingClaim X G ∧ KeyingClaim X G ∧ KeyingRefuses X ∧ TaskRefuses X
/-- The five functions fix the oracles of a table: Hash, the first 2^25 bytes of G and Prf, H as 256 bytes of SHAKE256, each
matrix as ExpandA on SHAKE128, and each of the 21 rows of weights as 1,280 bytes of G at the label tie. -/
structure OraclesRead (X : Tables) : Prop where
  hash : ∀ y, X.call (.hash y) = X.core.hash y
  g : ∀ s y, X.call (.g s y) = fun i => X.core.g s y i.val
  prf : ∀ k s y, X.call (.prf k s y) = fun i => X.core.prf k s y i.val
  h : ∀ y, X.ora (.h y) = fun i => X.core.shake256 y i.val
  matrix : ∀ rho r c, X.ora (.a rho) r c = intt (rej (streamAt X.core (rho, r, c)))
  weights : ∀ d ω r n, X.ora (.tie d ω) r n =
    X.core.g (label "tie") (encode [List.ofFn d, pack [(false, 12)] (MoulinMajority.ofP (nth ω)), le 2 r.val]) n.val

/-! ## Digests -/
/-- The input of Hash in the digest of y: the label, 64 bytes of SHAKE256 on each lane, and the rest of y. -/
def outer (Y : moulin_core.Ext) (y : Bytes) : Bytes := encode (label "message" :: Y.longParts y)
/-- Hash collides on the inputs that a and b give it, or SHAKE256 collides in 64 bytes on their inputs of one lane. -/
def Collide (Y : moulin_core.Ext) (a b : Bytes) : Prop := outer Y a ≠ outer Y b ∧ Y.hash (outer Y a) = Y.hash (outer Y b) ∨
  ∃ l < 4, lane a l ≠ lane b l ∧ ∀ k < 64, Y.shake256 (lane a l) k = Y.shake256 (lane b l) k
/-- At any five functions, the translated hash_long at the coordinator's label returns Hash of this input. At a table this is
the digest that Clash compares. -/
def DigestIsCode : Prop := (∀ (Y : moulin_core.Ext) (y : Slice U8),
    hash.hash_long (X := Y) moulin_majority.suite.MESSAGE y = .ok (Rust.arr 64#usize (Y.hash (outer Y (Rust.bytes y.val))))) ∧
  ∀ (X : Tables) y, digestOf X y = X.core.hash (outer X.core y)
/-- At any five functions, two strings of any lengths with one digest are equal or collide. -/
def DigestBinds : Prop := ∀ (Y : moulin_core.Ext) (a b : Bytes), Y.hash (outer Y a) = Y.hash (outer Y b) → a = b ∨ Collide Y a b
/-- Clash gives one of three collisions, on inputs that its arguments fix. A message and its replay collide, or G at the label
seed agrees in 192 bytes on the different inputs of an audited seed and the disclosed one. -/
def ClashCollides : Prop := ∀ (G : Setup) (X : Tables) (l : Link G) (h : ByteBlame.RoundLog G) (w : Words G), Clash X l h w →
  ∃ i ∈ l.task.partyList, ∃ x ∈ ((dueFrom l h i).zip h).tail,
    Collide X.core (again X l h w i x.2.1 (x.1.body (heldBy X l h w i))) (untagged (x.2.2.1 i)) ∨
    ∃ y ∈ (x.2.1.audited.sort (· ≤ ·)).zip (x.2.2.1 i).octets,
      let u (seed : Bytes) := encode [seed, nonceOf h i, le 2 (l.task.number i), le 2 y.1]; let shown := (seedsOf l w i).getD y.1 []
      u y.2 ≠ u shown ∧ ∀ k < 192, X.core.g (label "seed") (u y.2) k = X.core.g (label "seed") (u shown) k

/-! ## Readings -/
/-- The statements of refines, same and solvers_named import one file of the folder Core, with two readings. These are the
readings of Refine.MoulinCore. -/
def SameReadings : Prop := @HoldsP = @Refine.Moulin.HoldsP ∧ @HoldsQ = @Refine.Moulin.HoldsQ

structure Hashes.Claim : Prop where
  tabled : Tabled
  covered : Covered
  serves : Serves
  premises : Premises
  oracles : ∀ X, OraclesRead X
  code : DigestIsCode
  binds : DigestBinds
  clash : ClashCollides
  readings : SameReadings
end Refine.Helped
