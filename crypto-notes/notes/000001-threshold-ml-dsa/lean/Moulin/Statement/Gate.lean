import Mathlib
/-! # The gate of round 1 in the three-round form

In round 1 of the three-round form each party sends the seeds that fix its part of `w`, under a gate key. The gate key of
party `i` is the XOR of one part for each of its *guards*, from the key that `i` shares with that guard and from the digest of `i`. A guard sends the part on its own digest. Number
the places of the signer set `S` from 0 to `N - 1`. Place `p` guards the places `p + 1, …, p + ⌊(N - 1)/2⌋` modulo `N`, and
for even `N` the lower place of each opposite pair guards the other.

Two facts make the gate work. Each pair of places has exactly one guard. So if the seeds of every honest party show, which
needs each honest guard to have sent round 1 on the digest of the party it guards, then every pair of honest parties
agrees on the digest, and all honest parties answered one request.

Only this counting is proved here. *Left out:* that a seed shows in no other way, which rests on secret pairwise keys, on the
pseudorandom function that gives the parts and on the random oracle `G` under the label gate, at `Q_h 2^-256` in Lemma 3R of `proofs/moulin-unaided-three-rounds.md`; and the
check of the listed seeds against their commitments. -/
namespace Moulin.Gate

/-- Place `p` guards place `q` among `N` places. -/
def Guards (N p q : ℕ) : Prop :=
  (1 ≤ (q + N - p) % N ∧ (q + N - p) % N ≤ (N - 1) / 2) ∨ (N % 2 = 0 ∧ (q + N - p) % N = N / 2 ∧ p < q)
/-- **Each pair has one guard.** Of two distinct places, exactly one guards the other. -/
def OneGuard : Prop := ∀ N p q : ℕ, p < N → q < N → p ≠ q → (Guards N p q ↔ ¬ Guards N q p)
/-- **Shown seeds pin the request.** Let each party of a set `H` send round 1 on one digest at most, its own `d i`. If the
seeds of every party in `H` show, so that each party and each of its guards in `H` sent round 1 on its digest, then all of
`H` hold one digest. -/
def Pinned : Prop := ∀ (N : ℕ) (H : Finset (Fin N)) (D : Type) (d : Fin N → D) (sent : Fin N → D → Prop),
  (∀ j ∈ H, ∀ x, sent j x → x = d j) → (∀ i ∈ H, sent i (d i) ∧ ∀ j ∈ H, Guards N j i → sent j (d i)) →
  ∀ i ∈ H, ∀ j ∈ H, d i = d j
end Moulin.Gate
