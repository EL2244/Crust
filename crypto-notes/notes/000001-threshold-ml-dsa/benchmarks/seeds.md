# Seeds and timelocks: costs

Below are the measured costs of [Varve](designs/varve.md), which prepares the seed of each view, and the sizes of the [own-key timelock](../ideas/seeds/timelocks.md) and its late-release form. [The page on seed forms](../ideas/seeds/seed-forms.md) compares the forms of seeds.

## Varve and Varve keys

The numbers are read from [the rows](rows) and counted under [the common rules](README.md). Varve's rows are all listed. Times are processor time on one thread, from a run on eight cores of an Intel Xeon Platinum 8488C.

Of the counting rules, two affect how the table should be read. A post on the log is counted as sent only once. A party reads only the parts addressed to it and the posts it checks. A session's fixed costs (keys, ciphertexts, signatures) are a larger fraction of the totals in the short runs at large $`N`$.

Cells show two values: all parties present first, then $`f`$ parties late.

| Per view | $`N = 10`$ | $`N = 25`$ | $`N = 37`$ | $`N = 100`$ |
|-|-|-|-|-|
| longest field in a vote, B | 32 / 144 | 32 / 304 | 32 / 432 | 32 / 1,104 |
| fields in a certificate, B | 224 / 560 | 544 / 2,720 | 800 / 5,600 | 2,144 / 37,520 |
| check of a vote, with the head hashed once, µs | 0.89 / 4.2 | 0.91 / 9.6 | 0.91 / 14 | 0.92 / 40 |
| opening a certificate, µs | 10 / 20 | 21 / 91 | 30 / 189 | 93 / 1,513 |
| row of the table | 410 B / 1.5 kB | 1.0 kB / 9.1 kB | 1.5 kB / 20 kB | 4.2 kB / 141 kB |
| session: sent by a party | 1.5 kB / 917 B | 4.0 kB / 2.3 kB | 6.0 kB / 3.5 kB | 17 kB / 11 kB |
| session: read by a party | 2.5 kB / 3.0 kB | 6.9 kB / 16 kB | 11 kB / 33 kB | 32 kB / 278 kB |
| session: processor, ms | 0.039 / 0.044 | 0.10 / 0.19 | 0.15 / 0.37 | 0.55 / 3.3 |
| session: processor of the log's operator, ms | 0.042 / 0.016 | 0.31 / 0.22 | 0.72 / 0.48 | 5.3 / 11 |
| views in the run | 16,384 / 16,384 | 16,384 / 8,192 | 8,192 / 2,048 | 2,048 / 128 |

**Table 1.** Varve, all parties present / $`f`$ parties late. The rows follow from the format, and in each epoch the head adds up to $`f(2f + 1)`$ ciphertexts.

*Varve keys* prepares, for each view, a timelock key next to Varve's seed. [Its page](../ideas/seeds/varve-keys.md) explains it, and Table 2 has its bytes.

## Timelocks

Each form occupies a *rung*, the level of the assumption scale on which its security is built, as laid down in [the map's ladder](../map.md). Rung 1 is the standards themselves, rung 3 MLWE with other distributions or sizes, and rung 4b a problem for which no reduction is known.

| Form | Ciphertext, B | Preparation for one view | Rung | Limitation | Evidence |
|-|-|-|-|-|-|
| own keys | 40,896 | 1.7 kB announced, with signatures | 1 | late parties lower the release point | [measured](designs/lock-own-keys.md) |
| own keys, late release | 27,840 | the same | 1 | opens one round of votes or one view after the certificate; no votes ahead | [measured](designs/lock-late-release.md) |
| Varve keys | 1,632 | the busiest party sends 60 kB and reads 119 kB in the phase of keys, in batches of 64, and sends 12 kB more in the session | 1 | $`f + 1`$ parties open a key before its erasure | [measured](../code/varve-keys/benches/rows.out); ciphertext [computed](../code/calc/seeds/numbers.out) |

**Table 2.** Timelocks for a 32-byte message, at $`N = 25`$. The [short arguments](../proofs/seed-forms.md#timelocks) describe the forms.

Late release shrinks the ciphertext by about a third; the trade-off is a later opening (at the view's finalization, or at the certificate of the next view) and no votes ahead.

The rest of the forms, BLS and ideas, are described in [the timelocks note](../ideas/seeds/timelocks.md). BLS is the classical form, the one [Commonware's chain](../ideas/chain/commonware.md) uses. Deriving keys from points of the seed's polynomial costs $`2f + 1`$ slots. Shared coins are fatal to multi-recipient ciphertexts. [Three chosen keys reveal the coins](../proofs/seed-forms.md#shared-coins).<sup>[measured](../code/calc/security/attacks-timelock-shared-coins.py)</sup> A summed key with proofs moves to a different modulus (rungs 3 and 4b), and each of its parts must come with a proof. A key assembled from dealt bits has a wider distribution (rung 3), and its failure probability is $`2^{-87.7}`$.<sup>[computed](../code/calc/seeds/numbers.py)</sup> Put inside MPC, key generation as standardised stays on rung 1. The catch is that it aborts and that all parties have to be present. A Varve key drawn from an encrypted seed ends up on rung 4b. In lattice IBE with the trapdoor at degree $`f`$, $`f + 1`$ shares can open all views and never lose that power. Lifting the degree to the quorum calls for noise flooding, capped at $`2^{48}`$ and with all dealers answering, or else for FHE and the assumptions that come with it.

The table has no row for two [building blocks](../proofs/seed-forms.md#boxed-shares-and-squares-by-fit). *Boxed shares* raise a degree-<i>f</i> key to the quorum by encrypting each share under a key shared at degree $`N - f - 1`$. Release then takes one more message, but the pad of Varve keys needs none. *Squares by fit* open squares on one path: each party commits to its masked squares and proves one random combination, and whenever the values of any $`2f + 1`$ parties fit, those parties give true values.
