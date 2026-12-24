# Lean for the collapsing bound for sponges

This folder proves parts (a), (b) and (c) of Theorem M in [the collapsing bound for sponges](../../../notes/quantum-proofs/sponge-collapsing-bound.md), with their constants, and evaluates them for the sponge of FIPS 202 at capacity 512. The statements are collected in `SpongeBoundStatements.lean`. The proofs are in `QuantumEngine/`, and import modules from the folders listed for this one in [builds.txt](../../builds.txt).

## The model

An attacker is a sequence of unitaries on finite registers, starting in a pure state. Between them it queries a uniform permutation of $b$-bit strings, forward or backward, one query at a time and in superposition. A query leaves its address as it is, so a query in place, $|x\rangle\mapsto|\pi^{\pm 1}(x)\rangle$, counts as the two that make it. A measurement is a sum over its outcomes. The only cost is the number of queries.

In the collapsing game, `gap`, stage 1 leaves $k$ inputs in its registers. The challenger measures a test `ok` of the registers and of the inputs' digests, and the attacker loses if the test fails. The challenger then measures either the digests or the inputs, and stage 2 outputs a bit. The test may be anything. If it compares the digests with digests that stage 1 names, this is Unruh's game, extended to attackers whose registers do not always hold preimages. If it always passes, this is the form of the game in which the challenger does the hashing. Stage 2 is not given the digests. An attacker that wants them computes them, with $k\ell$ more queries in each stage.

The theorems assume an injective padding into 1 to $\ell$ blocks that leave the inner part of the state alone, one start value, $t\ge 1$ and $4096t\le 2^b$. Those on the gap also assume $k\ge 1$ and finite sets of inputs and digests. The counts include the hashing of the inputs: a collision finder makes $t-2\ell$ queries, the stages make $t_1-k\ell$ and $t_2-k\ell$, and $t=t_1+t_2$. A padding lists its blocks last first.

The variable `pc'` is $p_c$. It may also be 0 when $\ell\le 1$ and $p_c\le p$, which is part (c).

## The theorem

| Name | Statement |
| --- | --- |
| `sponge_collision` | Part (a): a collision is found with probability at most $(a+\nu)^2$ |
| `sponge_gap` | The first bound of (b): the gap is at most $a_1^2+6a_1u+3u^2+7\nu$ |
| `sponge_gap_two` | The second bound of (b), $2Y+16.1(t+2)^3p_c+7\nu$, and the bound on $Y$ |

## Instances

| Name | Statement |
| --- | --- |
| `mode_bits` | A sponge on bit strings, with $c$ inner bits and a digest of any $s$ bits, fits the model with $p=2^{-s}$ and $p_c=2^{-c}$ |
| `mode_fips` | So does the sponge of FIPS 202 with the padding pad10\*1, at any width and rate $r$, for digests of at most $r$ bits and all inputs that pad to at most $\ell$ blocks |
| `mode_xor` | An attacker that adds $\pi(x)$ or $\pi^{-1}(x)$ to a register, under a control, fits the model with as many queries |
| `mode_unruh` | For a stage 1 that names digests and holds preimages of them with certainty, the gap in Unruh's game equals `gap` |
| `keccak_collision` | At width 1600 and rate 1088, with 256-bit digests and $t\le 2^{80}$, a collision is found with probability at most $2^{-15}$ |
| `keccak_gap` | At the same width and rate, with $t_1,t_2\le 2^{150}$, the gap is at most $2^{-56}$ for digests of 512 to 1088 bits, and $2^{-57}$ from 1024 bits |

In `Fips202.lean`, `sponge` and `pad101` are Algorithms 8 and 9 of FIPS 202 as [note 000014](../../../../000014-standards/) defines them, on lists over the field of two elements. Algorithm 8 needs $r<b$. At $r=b$, `sponge` runs it on a state with one more bit, which stays zero. The proofs use a loop over lists, and `sponge_eq_fast` shows that it computes the same. The domain-separation bits of SHA-3 and SHAKE are part of the input.

## Variants that fail

| Name | Statement |
| --- | --- |
| `padding_needed` | If two inputs have the same padding and the test always passes, an attacker reaches gap 1/2 with no query |
| `capacity_needed` | With no inner bits, one block and $s<b$, an attacker reaches gap 1/2 with one query in each stage. It asks $\pi^{-1}$ at a superposition of two states with one digest, so it meets the hypothesis of `mode_unruh`. Part (c) therefore needs a condition on $c$ |

## The lemmas

These are the steps of the proof. The last two are about the query on records, $O'$, which Lemma 3(a) relates to the true query.

| Name | Statement |
| --- | --- |
| `record_levels` | Lemma 1. Harmonic vectors are called `Nul` |
| `record_null_near` | In place of Lemma 2: a vector on records of one size is near a harmonic one if its row and column sums are small |
| `record_call_capped` | Lemma 3(a), for a forward query |
| `record_lacking_pair` | Lemma 3(b), for a whole list $\Lambda$ of pairs |
| `mode_call_bad` | Lemmas 4 and 5(a) together: query $j$ moves at most $\sqrt{3.003j(p+p_c)}$ into Bad |
| `mode_call_type` | Lemmas 4 and 5(b) together: the bounds (1) on leaving $I$ and on changing type |
