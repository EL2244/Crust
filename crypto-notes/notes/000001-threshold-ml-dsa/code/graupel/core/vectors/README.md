# Test vectors

The tests in tests/vectors.rs and tests/table.rs recompute every value and check it against the files in this folder. To regenerate the files, run `WRITE_VECTORS=1 cargo test -p graupel --test vectors --test table`. The scripts that run the vectors under other features and compilers leave tests/table.rs out. Every key in these files is a test value.

| File | Contents |
|-|-|
| parts.txt | Encodings, each oracle, pads, the sampler, the dealer's draws, the key test, the pick, the window, the test on bounds, the lock, the table's form and the hash of a block |
| run.txt | One run at 2 of 3: a batch of two blocks, and sessions on one, two and eight attempts |
| table.txt | The whole table of one deal: its seed, a digest of the bytes of all rows of each kind, and its hash |

## Line format

Every line holds a name, an equals sign and a value. Values are hex byte strings, decimal numbers or digests. A digest here means the first 32 bytes of SHAKE256 over a long byte string.

Within a digest, integer lists are encoded in little-endian two's complement with 8 bytes per value. Entries of the Gaussian table and shares of the lock get 16 bytes per value instead, and residues from the generator's streams get 2. Vectors modulo Q follow the packing of a share, with 28 bits per residue, limb after limb, by coefficient.

## Inputs

- The *seed* for a label and an index is SHAKE256 over "harness/seed", the index in 8 little-endian bytes, and the label. An index that is not given defaults to 0.
- The *values* of a label below a modulus come from SHAKE256 over the label only, read as little-endian 8-byte words and with each word reduced by the modulus.
- The digests a, b and c are the seeds "digest a", "digest b" and "digest c", each 64 bytes long and used in full. The seeds "opener", "block id", "coin key", "fresh", "pair key", "unlock key", "batch", "c tilde" and "table seed" go into the like-named fields. In each of the two hashed tables, byte k is 7 k modulo 251.
- The 2,048 fractions for noisy rounding are 0, 1, 2^127 and 2^128 - 1, followed by the 16-byte seeds "fraction" at indices 4 to 2,047. Value k draws on the 320 bytes of the seed at index k whose label is the line's name up to the colon.
- table.txt and the dealer's lines use the seed "dealer" at index 92. That seed's first signing key fails the key test.
- Pick k is computed from the key that the dealer keeps for that seed (the first that passes the key test), the seed "mu" at index k and the values "rounded w k" below 2^14. The filters run on the challenges of the seeds "challenge" at indices 0 to 4,095.
- For the lock's lines the attempt is 9 and v' = 123,456,789,012. The share's limb i consists of the values "share i" below prime i. In a half of a ciphertext, limb i consists of the values "NAME c0 i" or "NAME c1 i", where NAME is "statistic" or one of "product 0" to "product 4".
- Table rows are given by label, number, degree and primes, as in zero 1 15360 [p0, p1, p2, p3, p4, p5].
- For the hash of a block, 137 stand-ins are read. They are numbered from 0 in BlockHash order, and each appears in the form in which its 12 limbs are hashed (six of c0 followed by six of c1). Stand-in n has as limb i the 15,360 values "block limb i" below prime i modulo 6, each increased by n modulo that prime. The bounds are the 98 values "block bounds" below 2^62, read as bit patterns.
- The run draws on the seed "run dealer", signers 1 and 3, the seed "run fresh" at the party's number, the context "ctx" and the message "a message of the vectors". No committee is attached to its dealer. A stored share is digested in full, mark included.

## Conventions

- The lines "all pads" and "gate key" use the signers 1, 2 and 4. For parties lo < hi, the pair key is the seed "pair" taken at index 16 lo + hi.
- "Over the energy alone" is the number of challenges that fail the energy test but pass the test on the largest value, ignoring their peak. The reverse outcome is counted by "the largest value alone", and "the peak alone" counts the challenges that pass both tests and fail on the peak.
- Hiding values take the inputs of the line before them. The "lock matrix" lines give values below 769, taken before 384 is subtracted. The generator's streams appear ordered by output, then by step, then by row. Each prime of a uniform half gets a new stream. The sign of zero is 0.
- In a pick, w1 is listed as integers and the shift of z as 1,280 signed integers. If a line names just one bound, the other 13 are zero. Positions start at 0, and an encoded key is an integer. In the list of rows, a newline follows each row.
- The lock's share and ciphertexts are written by coefficient, and the five products match ct[0] to ct[4] of LockShare.
- The lock's matrices for two rows are centred on [-384, 384] and written out one row after another, with 20 columns on a line.
- Lock row 3 takes the first and the last prime of Q as its two primes.
- The lock share belongs to party 2 among the signers 1, 2 and 3, and forms its fractions by the row "fractions" of [graupel-fhe's vectors](../../fhe/vectors/README.md).
- No prefix is put on the engine's labels. The challenge c and the 128 weights are joined into one part. The exponential's offset is left out of the packed constants. First in the table comes its seed, and after it the rows on the signing key, the three encryptions of zero and the lock. Seed values in the engine's table are written by coefficient as signed 2-byte numbers. A block's digest is Hash(graupel/ciphertexts; the two ciphertext hashes joined, the bounds).
- In the specification, the gate key appears as vkey, the evaluation key as sk and the commitment hash as c~; the key's weighted autocorrelation G appears as a, the exponential's offset as E0 and the mask's offset as E0'. The dealer's streams are the ones in Appendix B of the specification.

## The engine in the clear

This engine is a substitute for the homomorphic evaluation and offers no protection. It returns a block's plaintexts as ciphertexts under the opening key, and the lock rows it uses are the table's true ones. Past those rows, its table contains a 32-byte key (the table's seed), followed by s, Gamma and the opening key with each value in 8 bytes, and finally the three seed values with each value in 2 bytes.

- *Streams* are KMACXOF256 under that key, over a label and encoded parts. The name of a block is the first 48 bytes of SHAKE256 on its public vectors, with each residue in 2 bytes.
- *Noise* of b bits is a signed 16-byte number shifted right by 127 - b. To *encrypt* a phase with noise of b bits, the stream first supplies 15,360 noises, one per coefficient, and after them c1 by coefficient, prime after prime, from 4-byte words cut to 28 bits, with any word at or above the prime rejected. Finally, c0 is set to the phase plus the noise, minus c1 times the opening key.
- For the nonces, each of the 19,712 values of the seven attempts is multiplied by 32,876, and those of y by 6 besides; the result m, taken modulo p^4, is scaled to round(Q m/p^4). The first 15,360 go into one ciphertext, and the rest into a second that is padded with zeros. Both are encrypted in sequence from the stream "test/clear-x" on the name, with 30 bits of noise.
- Bounds and digest: the bounds each attempt reports are 2.4e-32, 1.3e-37, 6.6e-38 and, eleven times, 5.8e-38. The digest of the block is taken over the two ciphertexts and the bounds.
- Packed constants: in a polynomial of degree below 256, the coefficient at X^(32 k), for k below 7, is E + r minus the mask's offset of attempt k. At X^(32 k + 16), for k below 8, the same polynomial has an 8-byte word modulo p^4, drawn from the stream "test/clear-heads" on the name. A second polynomial has a 1 at X^(32 k + cell), cell being the cell of attempt k.
- The statistic and the reject bit have 16 values, placed at the powers X^(16 n), one to a power. They are coefficients of products a(X) b(1/X) modulo X^256 + 1.
  - For the statistic, the values are obtained from the constants by X^(32 k), minus 40 times u by c, minus Gamma by the weights, plus the exponential's offset at n = 0, where u denotes the weighted product of the nonce by the key.
  - For the reject bit, they are obtained from the cells by the rejected cells at X^(32 k + i).
  - Each value gets one noise, of 50 or 34 bits, from the stream "test/clear-dot" on the name, k in 2 bytes and the inputs (c and the weights with each value in 8 bytes, or the 32 rejected cells at one byte each). Scaled by Q/p^4 or Q/p, the value is placed with its noise in each of the 60 rows, and the phase is encrypted using the remainder of that stream, with noise of 22 bits.
  - As a last step, the mask's offset over p^4 is added to the statistic as a constant.
