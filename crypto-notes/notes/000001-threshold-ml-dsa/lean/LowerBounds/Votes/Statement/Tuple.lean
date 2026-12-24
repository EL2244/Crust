import Common.Prog
/-!
# Few bits give few new signatures

A node that reads peers only through new signatures on uniform nonces, and accepts in one hop, must receive nearly the bytes of
these signatures. `LowerBounds.Votes.Network` counts the peers, this file counts the bits,
and `Statement/Bits.lean` joins the two.

**The model.** Fix all of a view but the nonces that the peers' signing calls draw after the proposal: keys,
messages, earlier states, public data and the hash function. In one hop no peer's call depends on another peer's call,
so the peers draw their nonce material independently: `each N ρ`. Peer `i` holds `ν i`, and its call `k` returns
`sig i k (ν i)`, a signature or nothing. One call returns any one signature with chance at most `p`. For the stock
signer with `L` attempts on uniform nonces, `p = L 2^(-25600)`, since a signature fixes the nonce that made it
(`LowerBounds.Reductions.freshSignature`; `Witness/Tuple.lean` ties the two). FIPS 204 derives its nonces from a hash of a
stored seed. With keys and hash fixed, a hedged call then draws 256 fresh bits, and the bound says nothing above about 450
bytes for 15 peers at 25 validators. A deterministic call draws none, and the bound is void. That the hash's values can join the nonce material is shown in
`proofs/lower-bounds/votes-stock.md`, with SHAKE256 as a random oracle.

The node `P` reads from peer `i` one string of bits, `msg ν i`, which may depend on all nonces. From that string and
what it knew before, `P` computes the set `found i b` of that peer's new signatures. It *recovers new signatures of
peer `i`* if this set is not empty and holds only signatures that one of `i`'s calls returned.
-/
noncomputable section
namespace LowerBounds.Votes.Tuple
open Classical Finset Common
open scoped ENNReal

/-- The signing calls of `N` parties, each with `s` calls, and what the node reads of them. -/
structure Calls (N s : ℕ) (X Sig : Type) where
  /-- the law of each party's nonce material; the parties draw theirs independently -/
  ρ : Fin N → PMF X
  /-- what call `k` of party `i` returns, from that party's nonce material -/
  sig : Fin N → Fin s → X → Option Sig
  /-- the string that the node reads from each party -/
  msg : (Fin N → X) → Fin N → List Bool
  /-- the signatures that the node computes from one party's string -/
  found : Fin N → List Bool → Finset Sig

variable {N s : ℕ} {X Sig : Type} (C : Calls N s X Sig)

/-- The node recovers new signatures of party `i`: what it computes from `i`'s string is not empty, and each of these
signatures is the answer of one of `i`'s calls. -/
def Calls.Reads (ν : Fin N → X) (i : Fin N) : Prop :=
  (C.found i (C.msg ν i)).Nonempty ∧ ∀ σ ∈ C.found i (C.msg ν i), ∃ k, C.sig i k (ν i) = some σ

/-- The node recovers new signatures of `r` parties among `peers` from at most `B` bits in all. -/
def Calls.ReadsFrom (peers : Finset (Fin N)) (r B : ℕ) (ν : Fin N → X) : Prop :=
  ∃ R ⊆ peers, R.card = r ∧ ∑ i ∈ R, (C.msg ν i).length ≤ B ∧ ∀ i ∈ R, C.Reads ν i

/-- The bound: which `r` of `n` parties, which of their `s` calls, which `r` strings of at most `B` bits in all (at
most `2^(B+1) C(B + r, r)` of them), and then `p` for each party. -/
def bound (n s r B : ℕ) (p : ℝ≥0∞) : ℝ≥0∞ := n.choose r * s ^ r * (2 ^ (B + 1) * (B + r).choose r) * p ^ r

/-- **Theorem 2 of the note.** If each call returns any one signature with chance at most `p`, the node recovers new
signatures of `r` peers from at most `B` bits with chance at most `bound (card peers) s r B p`. -/
def Claim : Prop :=
  ∀ (N s r B : ℕ) (X Sig : Type) (C : Calls N s X Sig) (peers : Finset (Fin N)) (p : ℝ≥0∞),
    (∀ i k σ, (C.ρ i).toOuterMeasure {x | C.sig i k x = some σ} ≤ p) →
    (each N C.ρ).toOuterMeasure {ν | C.ReadsFrom peers r B ν} ≤ bound peers.card s r B p

end LowerBounds.Votes.Tuple
