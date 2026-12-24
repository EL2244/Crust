import Consensus.Statement.Game
import Fips204.Statement.Algorithms
/-! # Lists of votes on the standards' own functions

The suite of cSHAKE256 and ML-DSA-65, as FIPS 204 and SP 800-185 define them, and the bound on safety in terms of the
unforgeability of ML-DSA-65 used through FIPS 204's external functions under any context strings. -/
noncomputable section
namespace Consensus
open Common Classical Finset Fips204

variable (b : Bound) (rnd : PMF Bytes)

/-- The deterministic variant signs with 32 zero bytes. -/
def deterministic : PMF Bytes := pure (List.replicate 32 0)

/-- The context string and the message M inside a message formatted as FIPS 204 formats it (Algorithm 2, line 10): the
byte 0, the length of the context string in one byte, the context string, then M. -/
def unformat : Bytes → Option (Bytes × Bytes)
  | x :: n :: rest => if x = 0 ∧ n.val ≤ rest.length then some (rest.take n.val, rest.drop n.val) else none
  | _ => none
/-- The suite: cSHAKE256 under the label, cut at 48 bytes, and ML-DSA-65 by its external functions (Algorithms 1 to 3)
with the bounds b on its loops and the randomness rnd of the signer. A message carries its context string as FIPS 204
formats it, and a string that is not so formatted is neither signed nor accepted. A key generation that passes a bound
gives empty keys, under which nothing verifies. -/
def standard : Suite where
  hash label data := .ofFn fun i => Keccak.cshake256 label data i
  keyLen := 1952
  keygen := (fun xi => (keyGen ml65 real b (List.ofFn xi)).getD ([], [])) <$> unif (Fin 32 → Fin 256)
  sign sk m := (fun r => (unformat m).bind fun x => (sign ml65 real b sk x.2 x.1 r).join) <$> rnd
  verify pk m sig := ∃ ctx M, unformat m = some (ctx, M) ∧ verify ml65 real b pk M sig ctx = some (some true)

/-- The suite after a test on public keys: no signature counts under a key that fails it. The specifications test for
blank keys (specs/definitions.md), and under the test that passes every key the suite is unchanged. -/
def Suite.afterTest (S : Suite) (test : Bytes → Bool) : Suite :=
  { S with verify pk m sig := test pk && S.verify pk m sig }

/-- What member j signs for a body: the prefix, the domain, its index and the body. -/
def plain (domain : Digest) (j : ℕ) (body : Bytes) : Bytes := ascii "simplex-lists" ++ domain.1 ++ be 4 j ++ body
/-- A signature counts for member j exactly if the member's key passes the test and ML-DSA.Verify, with the bounds b on its loops, accepts it on that message under the empty context. -/
def StockVerifier : Prop := ∀ b rnd test (T : Term) j s sig, Signs ((standard b rnd).afterTest test) T j s sig ↔
  ∃ m, T.seats[j]? = some m ∧ test m.key ∧
    verify ml65 real b m.key (plain (T.domain (standard b rnd)) j s.body) sig [] = some (some true)
/-- A body whose kind is above 3 (an item, a posted key, an approved change, a mark of readiness) gives no message of a
vote or an attestation. -/
def OtherUses : Prop := ∀ (S : Suite) (domain : Digest) (j : ℕ) (kind : Fin 256) (rest : Bytes), 3 < kind →
  ∀ T j' s, 0 :: 0 :: plain domain j (kind :: rest) ≠ message S T j' s
/-- **Safety on the standards.** After any test on public keys, a fork or a false accusation needs a forgery of stock ML-DSA-65, used through FIPS
204's external functions under any context strings, under one of the n honest keys, or a collision of cSHAKE256 at 48
bytes. Votes are signed under the empty context string, and honest keys may also sign under any other. The reductions run the test at no counted price. -/
def StandardSafety : Prop := ∀ b rnd test (G : Setting) (n : ℕ) (A : Adversary) (_ : S G = (standard b rnd).afterTest test),
  2 ≤ G.length →
  chance ((fun log => Forked G log ∨ Framed log) <$> play G n A) ≤
    ∑ i ∈ range n, (standard b rnd).euf (forger (S G) n i (run G A)) + (standard b rnd).coll (finder G n A)

end Consensus
