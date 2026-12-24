# Helped Gyre on binary adders

We give a method for preparing the nonces of [helped Gyre](gyre-helped.md) from dealers and a binary adder rather than from its secret bits modulo $`q`$. The method joins helped Gyre to the adder of [Nunatak beyond three parties](nunatak-wider.md), and takes both as given.

In helped Gyre, every nonce is ready before the message arrives. The parties end up holding a uniform sum. They open its top bits and retain the remainder modulo $`q`$ as the secret nonce. That sum is built from secret bits modulo $`q`$, at two 23-bit field elements per bit.

Nunatak produces no such bits. Instead it sums uniform *pieces*, each known to one set of parties and to no one else, and rounds the total with a binary adder working on the pieces' top bits. Those pieces are derived from keys held by sets of parties, and the number of sets grows prohibitive once there are more than 15 parties.

Our construction retains Nunatak's adder but substitutes *dealers* for the keys held by sets. The group is $`T`$ of $`N \ge 2T - 1`$, and as many as $`f = T - 1`$ parties may be corrupt. Every party joins in the preprocessing, and $`T`$ of them sign. Each sum is dealt by $`f + 1`$ parties. A dealer draws a private piece and shares its bits over a small binary field. Since at least one of the dealers is honest, the sum stays hidden from the corrupt parties.

The adder is made of ANDs of shared bits. For each AND, a party spends roughly one bit plus its mask. Summing $`f + 1`$ pieces requires $`f`$ additions per coefficient, a count that the extraction in the following section lowers.

## Extracting several outputs from one dealing

If all $`2f + 1`$ parties deal, then $`f + 1`$ of the pieces are honest. Since a single honest piece suffices for one sum, one dealing can provide several outputs. The standard extraction of [Damgård and Nielsen, 2007](https://www.iacr.org/archive/crypto2007/46220565/46220565.pdf) applies a Vandermonde matrix to the pieces, and the large coefficients of that matrix are too costly for an adder.

Instead we take a matrix whose entries lie in $`\lbrace 0, \pm1, \pm2 \rbrace`$. It has a column per dealer and a row per output, and its rank modulo $`q`$ stays full when any $`f`$ columns are deleted. With seven dealers, $`f = 4`$ and two outputs, one such matrix is

```math
\begin{pmatrix} 0 & 0 & 1 & 1 & 1 & 1 & 1 \\
1 & 1 & 0 & 0 & -1 & -1 & 1 \end{pmatrix} .
```

With four dealers corrupt, three honest columns remain, and every three columns of the matrix have rank two. Hence both outputs are uniform and independent in the corrupt parties' view.

Pieces whose columns coincide are added a single time, and that sum is reused in every row. Merging the three pairs of equal columns needs three additions. Each output is then finished with two more, giving seven additions in total from seven dealings. Two separately computed sums would need eight additions and ten dealings.

In binary, small entries are inexpensive. An entry of 2 becomes a shift. A negative entry is taken as a complement, which is one less than the negative. Each output makes up the difference with public carries into the lowest positions of its additions, and these carries need no extra AND. In the matrix above, the second output complements one merged pair, and one carry makes up for both of that pair's dealers.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/gyre-helped-extraction-dark.svg">
  <img src="../../figures/gyre-helped-extraction.svg" width="640" alt="Seven dealers' pieces are added in three pairs, and the pair sums and the last piece feed two outputs. Four corrupt dealers leave three honest pieces, which make both outputs uniform.">
</picture>

**Figure 1.** Seven additions give two outputs from seven dealers, of which four are corrupt. Subtraction is drawn as the dashed arrow.

At larger $`f`$, [explicit matrices](../../proofs/gyre-helped-adders.md#1-tools) need well under $`f`$ additions per output. The cost nevertheless grows with $`f`$.

## Dithering without shares modulo $`q`$

The rounding is taken from Nunatak. It operates modulo $`8q`$ for the nonce and modulo $`16q`$ for $`\mathbf{w}`$. The sum's top bits are opened, and dividing by 8 or 16 leaves the secret value modulo $`q`$. Uniformity of the opened bits is required for every value of that residue.

The adder reads no bits of a piece except the top ones, and the carries it computes depend on those. Outputs of one dealing share dealers, and therefore top bits. If nothing counters this, the top bits opened for one output would leak information about the carries of the others.

Accordingly, each output is given *dithers* that no other output shares. The $`f + 1`$ dealers each add a value $`q\alpha`$, with $`\alpha`$ made up of three or four random bits. Being zero modulo $`q`$, the value needs no share modulo $`q`$, and it touches only the adder's top positions. If even one dither is honest, the opened top bits are uniform. Reused across two outputs, a dither leaks.

There is one quantity below the top bits on which the dither has an effect. As $`q`$ is 1 modulo 16, $`q\alpha`$ and $`\alpha`$ agree modulo 8 and modulo 16, and the rounding subtracts $`\alpha`$ before it divides. In masked form, the $`\alpha`$ of every dealer thereby enters the sum from which $`\mathbf{w}`$ is opened. Each party sends its term of this sum under a zero-sum mask, without which the terms show the dealers' parts of the mask $`\mathbf{m}`$ and their dithers of the nonce. A dealer might try to feed the adder one dither and this sum another.

Nunatak's [link in the exponent](nunatak-wider.md) rules this out. The link is a check: it binds shared bits to the sums they originate in. Besides checking the sum, it reads the dithers' bits, which leaves no need to bind a dither separately.

## Further components

Five more components make a batch of nonces cheaper or complete it.

### Three bits per field element

Bits are Shamir-shared over $`\mathrm{GF}(32)`$, which can give each party an evaluation point when there are no more than 31 parties, or over $`\mathrm{GF}(64)`$ for groups of up to 63. A reverse multiplication-friendly embedding ([Cascudo, Cramer, Xing and Yuan, 2018](https://eprint.iacr.org/2018/429)) packs three bits into one element, and each product of elements then does the work of three ANDs.

### Residues modulo $`q`$ without dealing

Each piece also has a residue modulo $`q`$, which the dealers leave unshared. A party sends its term of a sum of residues under a zero-sum mask. Every sum gets its own mask, and that mask is bound to the run. Omit these masks, or reuse one mask across two sums, and the key can be recovered. The parties open the sum of the dealers' private residues minus one shared random value. Adding that value back leaves them with shares of the sum. One link in the exponent ties each bit to these sums. As bits now lie inside field elements, the link expresses each bit as a trace of its element.

### Split masks

A short mask, $`\mathbf{m}`$ or $`\mathbf{m}'`$, is widened by the piece of each dealer. The dealers contribute nothing beyond the part that fits in the slack of the test's windows. The remainder comes from a few joint bits and trits (values uniform on three numbers) modulo $`q`$. Even so, the honest part spans 288 values for $`\mathbf{m}`$ and 18 for $`\mathbf{m}'`$. Both numbers are multiples of nine, a fact that keeps the masks on ML-DSA's own MLWE instance.

### A second lock

The high bits $`\mathbf{w}_1`$ are left in binary. As a result, each signer holds a second [lock](gyre-helped.md#conditional-release-of-the-mask) over a binary field and deals this lock's key at key generation. The signer's final message is hidden under the seeds of both locks. If there is no second lock, or one label is used for both seeds, a coordinator obtains a forgery by answering with false high bits whose challenge matches another message. A tag behind a lock is formed under zero-sum masks and under a mask used for that tag only, which covers all of the tag's field, and no sum for a tag leaves before an echo on the digest of all earlier rounds. When these masks are missing, the tags modulo $`q`$ expose the key. A mask over only part of the binary field leaks the second lock's key, and from that key a forgery follows. The hash that names a batch also covers the list of holders that receive tags, as helpers on differing lists leak the key.

### Packed sharing

Above $`2f + 1`$ parties, several shared bits are packed into one sharing. A dealer then folds its values into a packed sum through a polynomial of full degree. It would be cheaper to give a few helpers a shift, but doing so shows those helpers linear functions of the dealer's values. When $`N = 2f + 1`$, this engine does no packing. With statistical security and no preprocessing, some circuits then need on the order of $`N`$ bits per gate ([Damgård, Larsen and Nielsen, 2019](https://eprint.iacr.org/2019/220)), a bound whose setting excludes streams from keys.

## Security and cost

Neither helped Gyre nor this design programs the hash. The design is a sketch that leaves steps open. [Its binary tools](../../proofs/gyre-helped-adders.md) and their rules have a page to themselves. [The rules of helped Gyre](gyre-helped.md#protocol-rules-and-the-attacks-behind-them) stay in effect here. A dealer passes its parts of the masks to exactly one set of signers, under streams labelled for this hand-off. A helper serves a set only from a batch whose check it has passed, and only if the set has $`T`$ distinct holders, since a smaller set can be wholly corrupt and would read all masks and dithers. A dealer that signs also takes off a stream with itself, from its private seed, or corrupt co-signers read its parts. The signers are helpers and use their own points of the batch. Each helper therefore marks a group spent under one label before its MACs or its parts of the masks leave, and a signer takes a label once and only with the MACs of all helpers; without the mark or the MACs, one nonce meets two challenges and the key follows. Tags are formed for every holder that may sign. A signer drops the tags of holders outside the set and sends one lock for each member of the set and no other, in an order that it forms itself. Further locks open the masks on a false view or reveal an honest holder's lock key, and an order named by the coordinator reveals that key too. The matrix and its dealers are derived from the key, since a request that could designate only corrupt dealers for the columns would reveal the key. The argument would mirror the one given for helped Gyre, reducing to the stock signer (unmodified FIPS 204) for every hash function $`H`$, under ML-DSA-65's lattice problems. The preprocessing also makes use of ML-KEM and of SHA-3 functions modelled as random oracles. The run aborts if a party is caught deviating.

In helped Gyre a secret bit modulo $`q`$ costs two elements of 23 bits. Here an AND costs a party about one bit and its mask. Offsetting this, a coefficient takes [between about half and three quarters of <i>f</i> additions](../../proofs/gyre-helped-adders.md#1-tools), so the larger $`f`$ is, the smaller the gain.

Two main designs aim at the same setting. [Helped Moulin](../test-hidden/moulin-helped.md) programs the hash and has fewer rounds. The same circuit on [cores, with keys that more than two parties share,](nunatak-plain-cores.md) reveals fewer points and has a proof.

## Limitations

- The check on embedded bits, the link, the packed form, the claims on packed bits and the reuse of nonces are open steps.
- A dealer knows its parts of the masks, and corrupting it later reveals them. This step is open. The sketched bound would tally three MLWE terms per attempt. One option for closing the step is to guess which dealer remains honest, and that lifts the count to $`3T`$.
- The design inherits the [limitations of helped Gyre](gyre-helped.md#limits). A group has at most 63 parties, and reuse of a nonce is possible only if all its dealers return.
- The preprocessing is made of two fields, an embedding, a link and two locks, more components than helped Gyre's squares modulo $`q`$.

## Related work

Private pieces, joined by a check and an adder, reproduce the pattern of edaBits ([Escudero et al., 2020](https://eprint.iacr.org/2020/338), §3.2). TALUS ([Kao and Chang, 2026](https://arxiv.org/abs/2603.22109)) resolves carries among $`2T - 1`$ parties too, under a cap on the number of attempts. Over $`\mathrm{GF}(2)`$, a matrix extracts uniform outputs with $`f`$ pieces corrupt exactly when its rows form a basis of a code of distance at least $`f + 1`$. The statement is Theorem 2 of Chor, Goldreich, Håstad, Friedman, Rudich and Smolensky (*The Bit Extraction Problem or t-Resilient Functions*, FOCS 1985). [Bienstock and Yeo, 2024](https://eprint.iacr.org/2024/503) work with sparse extraction matrices of partial rank. The dither has a precursor in [SPDZ2k](https://eprint.iacr.org/2018/482) (Cramer et al., 2018, §3.1). To hide an overflow, that protocol opens a value plus a random multiple of the modulus. Its mask is an authenticated shared value, but ours does not need a share modulo $`q`$. The checks on embedded bits are modelled on [Polychroniadou and Song, 2021](https://eprint.iacr.org/2020/1412).
