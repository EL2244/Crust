# Serac for outside signers

In [Serac](serac.md) the same parties prepare the nonces and sign, and the preparation requires an honest majority. Out of 25 parties at most 12 may be corrupt. To tolerate corruption of all signers but one, $`T - 1 \le 12`$ must hold, so at most 13 parties can sign. The variant on this page, Serac for outside signers, lifts that limit by giving preparation and signing to different parties. It involves two kinds of participant.

- **Helpers.** A committee of $`M`$ helpers holds an ML-DSA-65 key for unmodified FIPS 204. At most $`h`$ of them are corrupt, where $`h`$ is less than half of $`M`$. They prepare signing material in batches before any message is known, after which they go offline.
- **Holders.** There are $`N`$ outside parties. The holders that will use a batch are named before that batch is prepared. Any $`T`$ holders can sign, and corruption may extend to the coordinator and to all but one of those $`T`$.

The helpers carry out all secret computation up front. The signers are limited to releasing a response the helpers prepared, and they may release it only when the rejection test passes.

## Construction

**Contributing helpers.** In Serac each signer adds noise to the nonce. Here the noise comes from $`h + 1`$ helpers, the *makers* of that nonce. At least one maker is honest, because at most $`h`$ helpers are corrupt. For the noise, the security argument needs only this honest maker.

**Shares from pseudorandom streams.** Each helper has a pairwise key in common with each holder, and the two sides expand it into the same pseudorandom values. A holder's share of a secret is a sum of such values and never appears in any message. The coordinator stores a public value, the *correction*, equal to the secret minus the sum of all shares. Without the pairwise keys the shares are pseudorandom, so the correction is uniform and carries no information. Holding the key, the helpers give any set of signers its key shares in the same way, under streams that name the key and the set. They do so only for a set of exactly $`T`$ distinct holders of the key, since a shorter list, one that repeats a member or one that names a non-holder could be all corrupt and take the key. Repeating a request brings back the same answer, which frees holders from keeping state for key shares. A holder stores no share, only pairwise keys, its ML-KEM and link keys, and public values.

**High bits of the commitment.** An ML-DSA commitment divides into high bits, which go into the hash, and a low part, which goes into the rejection test. Each maker masks its contribution to the high bits under a short seed, which the signers hold in parts. The sum of the masked contributions and a commitment to each seed reach a signer before it opens its parts of the seeds. This order fixes a cheater's shift of the high bits before the high bits are known. The proof programs the hash at the value the signers will compute, whichever value that is, and the challenge is still fresh. Shifted high bits make the signature fail unless the shift is small enough for the hints to absorb. A signature whose shift the hints absorb is valid for the approved message. Neither outcome leaks anything, so incorrect high bits need not be checked. This step is out of reach for a proof that does not program the hash, and [outside helpers on cores](../test-opened/stored-value-cores.md) therefore need a second mechanism at this point.

**The response.** The signers never send the response $`\mathbf{z}`$. Here $`\mathbf{x}'`$ denotes the hidden low part of the commitment before the key term $`c\mathbf{s}_2`$ is subtracted, scaled by 16 as in [Gyre's second test](../../tour.md#the-wrapped-response). The signers open $`\psi' = \mathbf{x}' - 16c\mathbf{s}_2`$, and the makers prepare the *stored value* $`\mathbf{V} = \mathbf{x}' - 16\mathbf{Ay}`$. With $`\mathbf{t} = \mathbf{As}_1 + \mathbf{s}_2`$, the response follows from these two values:

```math
16\mathbf{Az} = \psi' + 16c\mathbf{t} - \mathbf{V} \pmod q .
```

By this equation, opening $`\mathbf{V}`$ releases $`\mathbf{z}`$, and $`\mathbf{V}`$ must not be opened before the test has passed.

**Conditional release of the stored value.** Each maker deposits its part of $`\mathbf{V}`$ with the coordinator. A pad covers the part, and these pads cancel among the makers so that only the sum shows. On top of the pad, the part is masked under three secret *tokens*, which the maker knows and the signers hold in shares. The tokens are paired with three claims, one token to a claim:

1. the reported low part is correct;
2. the reported masked number is correct (the hidden test in Serac operates on one masked number);
3. the verdict is a pass.

Each claim has a shared *check value*, which is zero if the claim holds and, short of a correct guess of the check's long-lived key, nonzero if it does not. The signers open the check values under one-time masks, so that the next step is linear. They go on to open each token plus a secret multiple of its check value. For a true claim the opened value is the token, and for a false one it is noise. This is the [conditional release](../../tour.md#7-preprocessing-with-an-honest-majority-or-helpers) that the helper designs use. As the tokens belong to the makers, a signer's messages in these rounds do not grow with $`T`$.

**Hiding the verdict.** A cheating maker knows its tokens. Seeing whether its third token appears would tell it the verdict on an incorrectly reported masked number, something Serac is designed to prevent. To counter this, each maker also provides a *wrap* ahead of time. The wrap is a pad over the openings of all third tokens, and only that maker's first two tokens can remove it. With one maker honest, the verdict is hidden unless claims 1 and 2 hold. On a passing test the wraps come off, the tokens appear and $`\mathbf{V}`$ is opened.

## Security

The argument has the same structure as Serac's. Uniform corrections, and the fact that only sums of honest messages matter, make it possible for four ideal steps to open the high bits, the low part, the masked number and the response. From there the game hops are Serac's, with the honest makers taking the role of Serac's honest signers. The target is key-only forgery of ML-DSA-65 under the standards alone, with $`\mathbf{t}`$ given, a programmed hash, static corruption and classical queries, authentic ML-KEM keys and streams from KMAC; strong unforgeability is not proved. [A further proof](../../proofs/outside-adaptive.md) treats adaptive corruption and quantum queries. Alongside the count of key generations, the bound includes about $`2^{-99}`$ for each key ([Theorem 4](../../proofs/outside-serac.md)).

## Comparison with other designs

This design leads on two counts and on no others. Its helpers are offline while signing is under way, and the message never reaches them. Signers have two schedules to choose between. The first has them open the top bits of the low part and then the rest of it, sending fewer bytes over more rounds. The second has them open the low part without splitting it. The comparisons in this section are all made with the first schedule.

- The same committee could stay online and run Serac directly. Doing so tolerates the same corruptions in three fifths of the rounds of the first schedule and is much lighter on the signers ([counts](../../code/calc/variants/outside_serac_costs.py)).
- [Frazil for outside signers](outside-tables.md) opens the commitment; this design hides it. Frazil costs a signer less in every setting, and it runs in fewer than half the rounds of the first schedule (counts for [Frazil](../../code/calc/variants/outside_tables_costs.py) and for [this design](../../code/calc/variants/outside_serac_costs.py)). It costs a helper less once cheaters become numerous: in all committees up to 25 and against each schedule of this design, with seven or more cheaters on slots and with nine or more on all seeds ([the crossing](../../code/calc/variants/outside_tables_crossing.py)).
- Like this design, [helped Moulin on outside helpers](moulin-helped.md#helpers-from-outside-the-group) keeps helpers offline under the standards alone, and this design needs much less from a helper. Signers nonetheless do better with [helped Moulin's form on sealed attempts](sealed-scalar.md#outside-helpers-that-hold-no-key-between-batches).

## Limitations

- **The key is held by any $`h + 1`$ helpers**, and by the stored data of any $`T`$ holders, at any later time. Anyone who deals the key, the seeds or the pairwise keys is trusted with the key. The threshold $`T`$ is a rule that honest helpers follow; the list of holders never changes, and shares are not refreshed.
- **$`T - 1`$ cheaters learn the key from a cloned or reset signer**, and $`h`$ can learn it from a cloned helper. Helpers keep seeds and shares, and hold their parts of cores and nonces in memory between batches; their hosts must accordingly limit attempts, kits and nonces under each key, in total across all restarts. Several signatures can come out of one approval.
- **A pool is tied to one set of signers.** The pool is lost when one of its signers restarts, each further batch needs all helpers online again, and one cheater can consume or spoil the pool without detection.
- A helper keeps a seed for each set of $`h`$ other helpers, [2.7 million](../across/seed-engine.md#limits) for 12 of the other 24 at 25 helpers, so the design stops at 25 helpers. Honest implementations must all round in exactly the same way. A correct guess of a check's key, with chance under $`2^{-125}`$ over $`2^{67}`$ kits, turns that check off for the life of the key.

The design combines Serac with the conditional release of the tour and the stored value of outside helpers on cores.
