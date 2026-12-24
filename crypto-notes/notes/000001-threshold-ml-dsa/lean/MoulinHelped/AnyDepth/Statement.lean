import MoulinMajority.AnyDepth.Terms
import MoulinHelped.Model.Bytes.Combined
import MoulinHelped.Model.CleanBound
/-! # Helped Moulin: the combined claim on bytes at each depth, with its terms in the counts

The game, its levels and its solvers are those of `Model/Bytes/Combined`, and all that its header lists as ideal, restricted or left
out holds here. That claim caps the depth of a quantum adversary at 2^32 and rounds its small terms up to 2^-82. Here the depth is
free, runs, ciphertexts and hosts have no cap, and each term stands in its counts (`MoulinMajority/AnyDepth/Terms`). Caps stay on keys (2^23),
batches and attempts (2^64), messages (2^90) and calls (2^258).

Among the hash terms, the search for a secret of 32 bytes leads for deep adversaries: about 16 d q / 2^256. The terms for ML-DSA-65
itself are larger by the estimate in `MoulinMajority/AnyDepth/Terms`. The last test of names and pair keys repeats calls, so the proof counts
calls in the square of the messages. This gives a floor of about 2^-100.7 at 2^64 messages and 2^-48.7 at 2^90, which comes from
the proof and matches no known attack. The terms for equal ciphertexts pass 1 once ciphertexts times hosts reach 2^128, and at
level 2 one batch adds 2^-22.88.

The solvers cost more than the adversary, and depth does not cap them. The folder `Algorithms` names their circuits and counts their
calls: four for each quantum call of the adversary, and at 2^64 and 2^90 messages 2^116 and 2^142 of their own for the lattice solvers, and 2^143 and 2^195 for ML-KEM as
written (2^111 and 2^137 without repeats, with 2^102 and 2^128 calls of Encaps and Decaps). Work is not counted, private oracles have no term for a PRF, and the step from the multi-user game to IND-CCA for one key
loses a factor of ciphertexts times hosts, which has no cap here. -/
noncomputable section
namespace MoulinHelped.AnyDepth
open MoulinMajority.AnyDepth
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.OnBytes
variable {G : Setup} (k : Kit G)

/-- The terms that name a problem: for each key MLWE and SelfTargetMSIS at the power 511/512, and the multi-user game of ML-KEM. -/
def hard (level n : ℕ) (A : CombinedAdversary G) : ℝ := let B := front k n A
  ∑ κ ∈ range G.maxKeys, 1.07 * Clean.advantage G κ (reduced (k := k) fun i => (·.2.1.2) <$> B i) ^ (511 / 512 : ℝ) +
    ManyKeys.advantage k ((safe k false).run ((probed k level).run B))
/-- The terms for keys, for the checks of runs, and for failed decapsulations and equal ciphertexts. -/
def fixedTerms : ℝ := G.maxKeys / 2 ^ 133 + 6 * checkError G + 3 * G.maxKeys / 2 ^ 146 +
  k.m * #{h | k.host h = h} * (k.K.fail + k.m * (#{h | k.host h = h} + 1) * k.K.clash)
/-- All terms apart from the hash functions. Level 2 adds the honest failures of n batches. -/
def further (level n : ℕ) (A : CombinedAdversary G) : ℝ :=
  hard k level n A + fixedTerms k + if level < 2 then 0 else (n : ℝ) / 2 ^ (22.88 : ℝ)
/-- The claim at one level, for quantum adversaries of each depth and for classical adversaries. -/
def Combined (level : ℕ) : Prop := ∀ (G : Setup) (k : Kit G) (n M : ℕ), k.Ok → Clean.Sizes G M →
  (∀ (A : Quantum.Attacker (Party G → Bytes) (Play G) Play.Reply Aim) (q d h : ℕ), A.Caps Play.isOra 1 q d h → q + h ≤ 2 ^ 258 →
    Sends Play.isOra A.shadow M → (whole k level).chance (met k n A.shadow) ≤ MoulinMajority.AnyDepth.bound q d h (own M) (further k level n A.shadow)) ∧
  ∀ (A : CombinedAdversary G) (h : ℕ), (∀ i, Law.Calls Play.isOra (A i) h) → h ≤ 2 ^ 258 → Sends Play.isOra A M →
    (whole k level).chance (met k n A) ≤ further k level n A + guessed 0 0 h (own M)
/-- Within the caps of the first combined claim the fixed terms are at most 2^-102. -/
def FixedAtCaps : Prop := ∀ (G : Setup) (k : Kit G) M, Caps k M → fixedTerms k ≤ 1 / 2 ^ 102
end MoulinHelped.AnyDepth
