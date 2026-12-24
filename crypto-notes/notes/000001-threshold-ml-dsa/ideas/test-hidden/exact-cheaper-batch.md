# A cheaper batch for Yedoma

[Yedoma](yedoma.md) runs the standard's tests in MPC. Before the message, the parties preprocess, in batches of attempts, the values on which the circuit operates. Coefficients of the nonce and of the commitment are sums of values dealt by several parties, so that none of the parties knows them. A value modulo $`q`$ can be written in 23 bits, as $`q`$ lies just below $`2^{23}`$. Accordingly, binary adders on 23 bits form these sums, and at every carry each party sends one bit. Most of Yedoma's traffic before the message goes to these adders.

The batch described on this page rounds exactly with shorter adders. The standard rounds each commitment coefficient $`w`$ to its high bits, which index one of sixteen intervals of consecutive values. Unless its value lies next to an interval boundary, the middle bits of a shared sum make no difference. The nonce behaves similarly near the ends of its allowed range. The batch's adders discard the middle bits, and the few sums for which those bits do matter are located and corrected in secret. A second change makes more of each nonce reusable after a rejection.

Everything after the message is unchanged. The rounds are identical, and the hash is left unprogrammed. By [a count](../../code/calc/variants/exact_coarse_costs.out), signatures from honest runs are $`2^{-70}`$-close to the standard's distribution if the standard signer passes with chance no lower than 0.17, and the argument picks up a statistical term tied to the matrix. The trade-off is that a batch has more rounds and that attempts are supplied in pools of between four and eight. The sketch below works in the setting of static corruption and classical queries — Yedoma's theorems on adaptive corruption, quantum queries, second committees, imported keys, cloning and outside servers say nothing about this batch. Yedoma's limits all apply to it.

## Rounding with truncated adders

The sum that is shared for the rounding does not hold $`w`$. It holds $`x = (q - 1)/2 - 16w \bmod q`$, which moves every interval boundary to one and the same point.

A small example has $`q = 17`$, four intervals and $`x = 8 - 4w`$. Interval 1 holds the values 3 to 6, and they map to 13, 9, 5 and 1. Interval 2 holds 7 to 10, which map to 14, 10, 6 and 2. Inside one interval $`x`$ goes down in steps of 4, leaving its residue modulo 4 unchanged. From one interval to the next, $`x`$ wraps past 0 and gains $`q = 17`$. That is a multiple of 4 plus one, and the residue shifts by one. The interval can be read off from the residue, and each interval has both ends adjacent to the point where $`x`$ passes from $`q - 1`$ to 0.

ML-DSA's sixteen intervals follow the same pattern, because $`q \equiv 1 \pmod{16}`$. With the factor 16, each interval goes once round the residues modulo $`q`$. The [tour](../../tour.md#6-testing-in-public) explains where this factor comes from. The high bits of $`w`$ now equal the four lowest bits of $`x`$, and all interval boundaries coincide at one point, the wrap point between $`q - 1`$ and 0.

Working over the integers, the adders produce a sum equal to $`x`$ plus some multiple of $`q`$. The bits above the 23rd almost determine that multiple, and the multiple so determined is subtracted. This leaves one $`q`$ in doubt. The doubt matters, because adding $`q`$ shifts the four lowest bits by one.

The sum also carries a public offset of about $`q/2`$, which settles the question by placing the wrap point in the middle of the 23-bit range. A value above the wrap point equals $`x`$ plus the offset. Below it, a value equals $`x`$ plus the offset minus $`q`$. The four lowest bits and the side of the wrap point where the value lies are enough to determine the high bits.

The top bits tell which side that is, except in the neighbourhood of the wrap point. Of each sum, the adders keep the four lowest bits and about the twelve top ones. The value estimated from the top bits has a bounded error. Around the wrap point a window is set, wide enough to take in this error and every value that really is close. Any sum with an estimated value inside the window is marked with a secret flag. Only a handful of the 1,536 commitment coefficients in an attempt end up flagged.

A secret sort moves the flagged sums into wide slots. A wide slot fetches the bits that its sum dropped and adds them back, ending up with the exact value. The exact value has two uses:

- The bit giving the true side of the wrap point goes back to the sum and corrects its high bits.
- Whether the value really is close follows from its exact distance to the wrap point. The close values go on, through a second and smaller sort, to the slots in which Yedoma runs the standard's test after the message.

Near the ends of its range, the nonce gets the same treatment. There the bit corrects the three top bits of the sum, the bits that are opened.

The approach is Ziv's strategy for correct rounding (ACM Transactions on Mathematical Software, 1991). Computation is cheap and its error is bounded, and exact computation is done only next to a boundary. Ziv's setting picks out the rare cases with a branch. Here a secret sort picks them out.

### Splitting each dealt value

One more small saving comes from the form in which the dealt values are written. A carry out of the top bit has weight $`2^{23} = q + 8191`$. With such a carry, the rounding would add back 8,191, an amount that reaches into the top bits.

The factorisation $`q - 1 = 1023 \cdot 2^{13}`$ allows a different form: a dealing party may write its value as $`1023\phi + \rho`$, with 13 bits for $`\phi`$ and 10 for $`\rho`$. [Preprocessed digit values](../../proofs/cores.md#3-the-batch-on-seeds) use the same split. Under this form a carry out of $`\phi`$ has weight $`q - 1`$, congruent to $`-1`$ modulo $`q`$. The low bits and the window already budget for an error this small, so nothing needs adding back: the top part wraps at a power of two.

Nonces stay in binary form: 1023 does not divide $`2^{20}`$.

## Sharing wide slots between attempts

Slots are of two kinds. Test slots have their values opened after the message; wide slots are never opened.

Attempts cannot share test slots. Close values from the sharing attempts would fill them successively, and what opened after one message would then show how many close values the other attempts held, even attempts not yet released.

Wide slots show nothing, so nothing stops several attempts from sharing them. Sharing matters for a reason: there must be enough wide slots for an improbable flag count, many times the mean, and several attempts can split that margin between them. Sums that share wide slots form a pool. Roundings are pooled apart from nonces.

## Pool overflow

Suppose that any set $`S`$ of the $`n`$ sums in a pool is flagged with chance bounded by $`\chi^{\lvert S\rvert}`$. Under this assumption, the chance of more than $`m`$ flags is no greater than $`\min_j\binom{n}{j}\chi^j/\binom{m + 1}{j}`$. Once this bound is added up over all caps of this kind, for the slot counts that [a script](../../code/calc/variants/exact_coarse_costs.py) lists, the chance that flags in a pool outnumber its slots is pushed below $`2^{-76.9}`$. Such an overflow would leave some sums without correction, and a close value might slip past its test. The overflow is caught by a bit, opened for every pool, that records whether the pool is full. A full pool releases nothing: its attempts are discarded, as is every part of a nonce that it read. In a pool of nonces this bit opens first, and the three top bits of each sum open only multiplied by the bit that says the pool is not full, so a full pool drops all its sums. Without this, a response that the standard refuses can be released.

The bit depends on secret values from several attempts, yet the argument must simulate it. The event is too probable to neglect: across $`2^{64}`$ signatures, the $`2^{65}`$ or so pools of honest runs each add a probability of $`2^{-76.9}`$, about $`2^{-12}`$ all told. In the reduction the loss is therefore a multiplicative factor on probabilities, not an additive error.

The argument is a sketch. It follows Yedoma's with one further step. For each pool the reduction starts with a trial draw of all that the pool reads.

- If the trial fills the pool, the reduction keeps that draw, and no later step reads it. For roundings the trial does not yet settle whether the pool is full: cheaters may write some numbers of a rounding after it, and where a residue has two forms, the form they choose moves flags. The trial for roundings counts instead the sums whose exact value lies in an interval longer than the window, and every sum able to receive a flag is among them. If more such sums turn up than a cap allows, the reduction keeps the draw, and the game ends with no win unless the pool turns out full.
- Otherwise the trial is dropped, and the reduction draws again without limiting the wide slots. Yedoma's proof needs exactly this from a batch.

The real game and the simulation then give outcomes with a full pool the same probability. Any other outcome is more probable in the real game, by a factor of at most $`1/(1 - 2^{-76.9})`$ per pool, and across the pools of honest runs the product of these factors exceeds one only barely. A batch may hold pools of nonces and no attempt, so the number of pools needs a cap of its own, beside that on attempts.

The full-pool bound for roundings treats the commitment as uniform. One more statistical term, on the matrix, bridges the gap to $`\mathbf{Ay}`$. It comes from expanding the indicators of the intervals in characters, as in [Lemma 6 on exact tests](../../proofs/exact-tests.md#4-one-view).

## Reusing more of the nonce

The second change saves nonce material. Sometimes an attempt fails the test on the low part of its commitment after its high bits have been revealed. In that case Yedoma reuses part of the nonce. It keeps three of the nonce's five polynomials of 256 coefficients and redraws the other two, 512 coefficients.

The fresh part must hide what the high bits revealed, namely four bits on each of 1,536 coefficients, or 6,144 bits. Three half-polynomials are enough for that: 384 coefficients of 20 bits, 7,680 bits. Accordingly this batch redraws only 384 coefficients and keeps the remaining 896.

It also matters which coefficients are fresh. [The bound on the distance from a wholly fresh draw](exact-tests.md#simulation-of-rejected-and-accepted-attempts) consists of a sum over frequencies plus the probabilities of rare events. Each polynomial of the nonce touches one column of $`\mathbf{A}`$. In this bound, a frequency that lies on few NTT coordinates is damped once per column that the fresh part touches. One and a half polynomials would touch two columns. The even coefficients of three polynomials touch three, so such a frequency is damped three times and not twice, which is why they make up the fresh part.

## Comparison

Some signers that program the hash, such as [Frazil](frazil.md), remain cheaper. Within the class of designs that do not program the hash, this batch is also not the winner for small groups. For up to nine parties, [Nunatak with leaders](../test-opened/nunatak-wider.md) sends less or roughly as much, by [its count](../../code/calc/variants/seed_leaders_costs.py) and [that of this batch](../../code/calc/variants/exact_coarse_costs.py). Its signature distribution differs, however, and it sits on rung 2 of our ranking of assumptions.
