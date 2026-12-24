# Glaze on a lasting key with six levers: specification

The six optimisations specified in this file are for [Glaze with commitments by one sample](glaze-lasting-samples.md) and run on the same store. At 17 of 25 they cut the 70 kB sent for samples, products and openings by half and save up to three rounds ([Table 3 of the proof](../proofs/glaze-lasting-levers.md#5-prices)). [The page](../ideas/test-hidden/glaze-lasting-samples.md#six-optimisations-of-the-preprocessing-session) introduces them. [The proof](../proofs/glaze-lasting-levers.md) covers the steps specified here; [a further file](../proofs/glaze-lasting-samples-bound.md) extends it to the calls specified below, in a single bound; and [the crate](../code/glaze/lasting-levers) contains their implementation, alongside the pool and the signer.

## 1. What changes

"Section X6" is section 6 of [the specification on samples](glaze-lasting-samples.md), and "L6" is section 6 of [the specification of the lasting key](glaze-lasting.md). Anything that this file does not name stays as specified there, labels included. The set-up, the store, the samples and the proof of a score do not change. V_name is the hash of J1 under the label glaze-levers/name.

Carries, crosses, sums and hashed weights are always on. The caller picks the class, and with it hashed projections, one block ahead and the tree. Class W and the constants of L2 are outside this file.

## 2. Classes, vectors and the matrix

| class; number | slots, at most | rows | cut; bits of a sample; of an entry of $`\mathsf{z}`$ | $`f`$ | $`\mathsf{nz}`$; $`\mathsf{y}`$ | $`\mathsf{pm}`$; $`g`$ | $`\beta_{\rm z}`$ |
|-|-|-|-|-|-|-|-|
| A; 1 | 4,096 | 47 | 59; 73; 74 | 27 | $`(19; 43 \cdot 2^{45})`$; $`(24; 5 \cdot 2^{60})`$ | $`(45; 197 \cdot 2^{114})`$; $`(38; 253 \cdot 2^{97})`$ | $`65 \cdot 2^{141}`$ |
| B; 2 | 16,384 | 57 | 60; 72; 76 | 24 | $`(18; 75 \cdot 2^{42})`$; $`(23; 39 \cdot 2^{57})`$ | $`(44; 43 \cdot 2^{116})`$; $`(38; 183 \cdot 2^{96})`$ | $`143 \cdot 2^{144}`$ |
| C; 3 | 65,536 | 67 | 60; 72; 77 | 22 | $`(18; 99 \cdot 2^{40})`$; $`(23; 37 \cdot 2^{57})`$ | $`(44; 33 \cdot 2^{116})`$; as B | $`161 \cdot 2^{146}`$ |
| A′; 4 | 4,096 | 70 | 59; 73; 74 | 28 | as A; $`(24; 181 \cdot 2^{55})`$ | $`(45; 181 \cdot 2^{114})`$; as A | $`173 \cdot 2^{140}`$ |
| B′; 5 | 16,384 | 85 | 60; 72; 76 | 25 | as B; $`(23; 5 \cdot 2^{60})`$ | $`(44; 165 \cdot 2^{114})`$; as B | $`3 \cdot 2^{150}`$ |
| C′; 6 | 65,536 | 99 | 60; 72; 77 | 23 | as C; $`(23; 19 \cdot 2^{58})`$ | $`(44; 2^{121})`$; as B | $`27 \cdot 2^{149}`$ |

**Table 1.** The classes, from Table 2 of the proof. A pair stands for a chain, and $`b_W = 2^{111}`$ in all classes. These constants replace those of sessions in L2. A dash after the letter, as in A′, marks hashed projections.

```text
a_j         = draws mod Q from V_vector(name of the store, class (1 byte), sid, j in 2 bytes), in the order of L2
row r of G  = words of 4 bytes from SHAKE256 on 64 bytes of V_tossed-matrix or V_hashed-matrix(seed, class and r in one part, 1 byte each), read as in L2
seed        = the first 64 bytes of stream (0, 0) of toss 1, or in a class with a dash the digest after the fold of round 1
a_j t a_k   = the sum over u <= v of t_uv (a_ju a_kv + a_jv a_ku), with one term at u = v
top(x, b)   = floor(2^b x / Q) for x in [0, Q)
```

**K2** is that of L2 on $`A = 2^{40}(2^{14}f\bar{n}I - 20\,\mathsf{G}\mathsf{G}^\top)`$, for the cap $`\bar{n}`$ and the rows of the class, with $`2^{45}`$ for $`2^{42}`$ and $`2^{38}`$ for $`2^{36}`$. This is reading (d) of [Lemma Q9](../proofs/glaze-lasting-pool.md#options), and it gives up less than $`2^{-25}`$ of the bound.

At the cap of its class an honest matrix fails K2 with probability under 0.4%, and with far smaller probability below the cap.<sup>estimated</sup> The estimate models the entries of $`\mathsf{G}`$ as normal values and applies the tail bound $`e^{-t^2/2}`$ for the largest singular value of a Gaussian matrix (Kenneth Davidson and Stanislaw Szarek, 2001, [*Local operator theory, random matrices and Banach spaces*](https://doi.org/10.1016/S1874-5849%2801%2980010-3), Theorem II.13) at $`t = \sqrt{f\bar{n}/20} - \sqrt{\bar{n}} - \sqrt{\text{rows}}`$. This gives 0.35% in A′, 0.21% in A and under $`10^{-4}`$ in the other classes.<sup>[computed](../code/calc/variants/lasting_honest_rates.py)</sup> In [a run of the crate](../code/glaze/lasting-levers/runs/long-matrices.txt) K2 refused none of 21,504 matrices at the caps of the six classes.

All inputs of this section are formed: the constants from the class in the task, the name from the store, sid, toss and digest from the channel, and the label of $`\mathsf{G}`$ from the class.

## 3. Slots, products, the coin and its claims

This section amends L7 and keeps its letters. *Round* $`r`$ of L7's program is round $`r - 1`$ here, because round 1 of L7 is removed: each product of that round comes from a cross. So $`n_{\rm m}`$ no longer includes these masks, and $`R`$ is one less. A coin on a chain of 13, with the tree and 128 points, has 24 masks and $`R = 3`$.

**Units and slots.** The sources of a coin are the chain, three low bits and $`d - 3`$ high bits. Its *units* are the high bits, the low bits, and the *pairs*: in each half of the chain, the places $`i - 1`$ and $`i`$ for each odd $`i`$ with the tree, and for $`i = 1`$ alone without it. Slot $`256j + x`$ is slot number $`x`$ of sample $`j`$, and four $`f`$ holds the samples $`4f`$ to $`4f + 3`$. Let $`c = BK_b`$ count the coins and $`p`$ the pairs of a coin.

```text
position y = 256 f + x is slot number x of four f
high bits of coin k:  position k;   low bits:  position c + k;   source a of the unit on sample a of the four
pair u of coin k, with z = p k + u:  position 2 c + floor(z / 2), on the samples 0, 1 for even z and 2, 3 for odd z
samples = the larger of 4 ceil((2 c + ceil(p c / 2)) / 256) and ceil(values / 256), for values = (c + 5 g)(n_q + 1) + 4 B
all u by coin and then all mu by block take the last empty slots, rising;   last = the sample of the first of them
all other values take the first empty slots, rising:  coin by coin the other sources and the masks, then by group and lane sp_0 .. sp_(n_q - 1), u'
products = (j, j) for each sample j, then each (j, j') with j < j' on which a unit has two sources, by rising j and then j'
refuse unless:  B >= 1;   1 <= g <= 64;   4 <= n <= 23;   128 or 64 points;   256 samples is at most the cap of the class;   n_7 <= n_s
```

On row 142, five blocks and two groups take 11 samples and 17 products. The square of a slot, and the *cross* $`a_sa_t`$ of two sources of a unit, lie in their product at their slot number.

**Program.** Each block has a program of its own. It starts on the opened squares of the block's sources, coin by coin and by rising number of the source (C7). With $`\mathsf{f}_s = 1/2\sqrt{q_s}`$, on the root below $`P/2`$, bit $`s`$ is $`1/2 + \mathsf{f}_sa_s`$. The product of the bits $`s \lt t`$ of a unit is $`1/4 + \mathsf{f}_sa_s/2 + \mathsf{f}_ta_t/2 + \mathsf{f}_s\mathsf{f}_ta_sa_t`$, and it stands where round 1 of L7 put it. A round opens its values coin by coin. Section 5 places the spare sums. In a formula each cross is one more unknown.

**Lanes.** The words, $`g_j`$, the factor 7, pl and the masks' $`\mathsf{sc}`$ stay as they are. Write $`w_s`$ for $`w_{\mathrm{pl}(s)}`$ and $`g_{st} = F(a_sa_t)`$.

```text
in each unit, by rising s and then t > s:   c_st = (g_st - 2 sum over r < s of w_r c_rs c_rt) / (2 w_s omega_s);   outside a unit c = 0
psi'_s = w_s omega_s^2 + sum over r < s of w_r c_rs^2;   form_s = omega_s a_s + sum of c_st a_t over the t > s in one unit with s;   for a mask form = sc a
df = form - sp_pl, by lane and value;   C = sum psi_i t_i + sum over sources of psi'_s q_s - F(1)
the claim on df_s has the terms (sp_pl(s), -1) and then those of its form, by rising value;   the other nine claims are those of L7
```

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| task | $`B`$, $`g`$, tree, class | picked | the caller's approval; the caps above |
| | units, places, products, last | formed | row and counts; each value has one slot, and no product stands twice |
| program | sums of squares | tested | $`K_bn_{\rm s}`$ for a block; each has a root and is not zero (C7); else free until Check |
| | shares of squares and crosses | formed | the own slots of products, after the carries (section 4) |
| | sums of openings | free | counts from the layout; Check tests those of the called coin |
| call | $`g`$, $`c`$, $`\psi'`$, forms, claims | formed | the hash of $`V_1`$, and the formulas on the record of the coin's own block |

**Table 2.** The inputs of this section.

## 4. The session

A session is that of X6 on the constants of its class, with $`m`$ rows of $`\mathsf{G}`$. The task fixes the count $`n`$ of samples (in this section $`n`$ is not the chain), the number $`n_0`$ of the first of the last samples, and the list of products (section 3). Steps keep [the numbers of the proof of sessions](../proofs/glaze-lasting-pool.md#2-the-steps), where steps 2 and 4 are the two tosses. Toss 2 falls. Put $`s = \lvert S\rvert`$, $`\mathsf{sb} = 132 - \mathsf{cut}`$, $`\mathsf{qb} = \lceil\log_2s\rceil`$, $`\mathsf{cb} = \mathsf{bt} - 43`$ and $`\mathsf{yb} = \lfloor\log_2s\rfloor + 1`$. The *rank* of a member is its place in $`S`$. Samples, sums, quotients, top bits and carries travel beside the channel, each list packed with no gap, and section 5 folds the sums into the digest.

**Places.** Put $`h = 8 + 10g`$. Places 0 to $`m - 1`$ of the use *upload* are listed and hold $`\mathsf{y}`$, and slice $`k`$ begins at $`m + kh`$. Toward one partner the places hold $`\mathsf{y}`$, then $`\zeta_{\rm e}`$ and $`\zeta'_{\rm e}`$ (three each), two masks, and for each group $`Y + \zeta`$ and $`\zeta'`$ (five each).

```text
1 Upload, on the digest dg after the nonces
  pads toward rank r, mod Q:   zeta_e = values 3 r to 3 r + 2 of zero(glaze-levers/early-first; sid);   zeta'_e the same under early-second;
                               zeta and zeta' of all groups = values 10 g r on of zero(glaze-levers/toward; sid)
  samples as in L6 at cut, in sb bits;   y, Y, masks, er, dithers, the listed and the handed part as in X6, on m and h places
  coordinator:  su = the sums over the integers;   common: su mod 2^sb for samples below n_0, and su in sb + qb bits for the others;
                to rank r: qu = floor(su / 2^sb) of the samples j < n_0 with j mod s = r, rising, in qb bits
  on the reply: lengths;   each sum below s 2^sb;   each qu below s;   ph -= 10,239 qu on these samples;   slots = Slots(ph);   ct and rest as in L6;   then the tests of X6
3 Project on G of section 2:  K2;   z in the bits of the class;   on the reply K3 with beta_z of the class
5 Early test, on the 64 bytes of toss 1 and the digest dg after step 3
  from cSHAKE256 (glaze-levers/early) on dg:  three lanes chi_l of m residues mod Q, then beta in three residues, read modulo X^3 - X - 4
  from cSHAKE256 (glaze-levers/early-columns) on the 64 bytes:  two lanes of m + h residues, then 1 at place m + 6 + l and 0 at the other mask in lane l
  rho_l = <chi_l, y> + (zeta_e + beta zeta'_e)_l - <G^T chi_l, ax>;   ubar as in X6
  sums  = the 40 sums of the column test, then for each l the like sum on tags plus lambda_i <W_l, tags on x>
  hand, step 5, context dg:  rho_0 to rho_2, ubar_0, ubar_1, then the hash on dg, these 83 bytes and the 43 sums
  on the reply as in X6, with K4 in each lane:  sum_j rho_(j,l) + the own (zeta_e + beta zeta'_e)_l = <chi_l, z - z_i> - <G^T chi_l, rest>
6 Multiply, after K4 and on the same digest dg after step 3, for product e on the samples (a, b)
  X  = lambda_i a_a^T t_i a_b - ct_a ax_b - ct_b ax_a - ph_a ph_b + pm + zero(glaze-levers/product; e (2 bytes), dg), and ct_a ct_b at rank 0, in [0, Q);   pm = draw (pm, e)
  ps = Slots(X - pm mod P) + Slots(ph_a) Slots(ph_b), slot by slot;   send floor(2^cb X / Q) in cb bits
  coordinator:  C = the sums over the integers;   cy = floor((2 C + s + 2^cb) / 2^(cb + 1));   to rank r: cy of the products e with e mod s = r, rising, in yb bits
  on the reply: length;   each cy at most s;   ps -= Slots(Q cy) on these products
Check: as in X6, with b_W of the class
```

The shares $`\mathsf{ps}`$ of all members add up to the slots of the product once the carries are taken off, if the carries are right. After the digit tests of step 5 a party erases the values, tags, keys and pads of the places below $`m + 8`$, and all that it holds by column. In the act that sends its bits of step 6 it erases $`\mathsf{pm}`$, $`\mathsf{X}`$ and the key of draws, and it shows none of them in a log or a replay, since mask and term together show the noise of a sample, and so [equations on the lasting key](../proofs/engine-carries.md#6-limits-and-credit). A party sends $`32n\,\mathsf{sb}`$ bytes of samples and lists $`\lceil 18.5m\rceil`$ bytes. It hands each partner $`\lceil 18.5h\rceil + 34`$ bytes and the counters at Upload, and 179 bytes in the early test, and it sends $`32\,\mathsf{cb}`$ bytes for each product.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| start | class, samples, products, $`n_0`$, groups | formed | the task; the class holds all slots, squares come first, crosses rise and name two samples, $`2.5n`$ products at most |
| 1 | pads of three kinds; $`\mathsf{a}_j`$; draws | formed | pair keys on sid, one label for each kind; section 2; the key of draws, with the chains of the class |
| | sums of samples | free | length formed; whole sums below $`s2^{\mathsf{sb}}`$; they enter the digest (section 5) |
| | $`\mathsf{qu}`$ | tested | only for samples of the own rank; length formed, each below $`s`$; outside the digest; applied before the own piece of toss 1 and $`\mathsf{z}`$ leave |
| | listed and handed samples, counters | tested | as in X6, with the six values $`\zeta_{\rm e}`$, $`\zeta'_{\rm e}`$ among them |
| 3 | $`\mathsf{G}`$ | formed | toss 1, or in a class with a dash the own digest after the fold of round 1; K2; one $`\mathsf{z}`$ for a run |
| 5 | $`\chi`$, $`\beta`$ | formed | the own digest, which holds the total of toss 1 and $`\mathsf{z}`$ |
| | lanes of the column test | formed | toss 1, under a label of its own |
| | three claims, $`\bar{u}`$, hash | tested | one message from each partner, under its tag on step 5 and this digest; five residues below $`Q`$; before these, no member marked; all digit tests; the write of marks; then K4 in each lane |
| 6 | $`\mathsf{pm}`$; pad | formed | a draw for each product; pair keys on the number of the product and the digest after step 3; nothing leaves before K4 |
| | $`\mathsf{cy}`$ | tested | only for products of the own rank; length formed, each at most $`s`$, else free; outside the digest |
| 3 | $`\mathsf{z}`$ | tested | $`m`$ integers in their bits; K3; it enters the digest; with a dash it comes with the echo of toss 1 and is read after C4 and C5 |
| Check | group, vw | picked; formed | by the signer, for a ready block; vw holds $`\mathrm{dg}_b`$ through $`V_1`$; else as in L10 |

**Table 3.** The rows of the session's tables in X6 and L10 that change. The rows on toss 2, $`\mathsf{hw}`$, opened squares and hidden slots fall, and Upload reads the cap of the class for 16,384.

## 5. Pool and signing

A pool is that of X8 with these changes. Bytes that travel *beside* the channel follow its fields. Where the table says so, both sides *fold* them into the digest: the new digest is V_fold(digest, bytes), after the channel has taken the reply.

```text
refuse unless:  the tests of X8;   the cap of the class holds all samples (section 3);   one block ahead only with R <= 4
task = design "glaze/lv", name V_pool-task(B, K_b, g, n, d, tree, class, ahead in 4 bytes each (one part), far (8 bytes), sn, name of the store, form)
one toss: the commitments of round 1 hold one piece;   ts = the first 64 bytes of the stream (0, 0) of toss 1
```

| Round | On the channel | Beside, from a party | Beside, to a party |
|-|-|-|-|
| 0 | nonces | | |
| 1 | commitment, List, samples of $`\mathsf{y}`$ | the engine's samples; framed messages | sums (folded); quotients; framed messages |
| 2 | echo of toss 1 with the secret of Toss; with a dash also $`\mathsf{z}`$ | | |
| 3, with no dash | $`\mathsf{z}`$ | | |
| next | the early test | | |
| next, Multiply | | bits of products; values | sums and word (folded); carries |
| each later one | | values | sums and word (folded) |

**Table 4.** The rounds of a session. $`\mathsf{G}`$ reads ts, or with a dash the digest after the fold of round 1. The early test reads ts and the digest after the reply that holds the sum $`\mathsf{z}`$.

**The chain** starts at Multiply. Its rounds have no field, and the channel still counts them. An opened block takes $`R + 2`$ rounds: its squares, the $`R`$ rounds of its program, and its last openings. At Multiply blocks 0 and 1 open, or all blocks without one block ahead. The *values* of a round are residues modulo $`P`$ in one list. First come the squares of each block that opens, by rising block, each list under zero(glaze-levers/square; block in 4 bytes, digest) modulo $`P`$. Then come the openings of all blocks in their programs, by rising block, and, in the round after Multiply, the spare sums, all under the one pad $`\mathsf{zs}(\texttt{prep}, \iota, \mathsf{dg})`$ of section 5.1 of [the engine](moulin-unaided-engine.md), for the number $`\iota`$ of the round in the session. Both pads read the digest on which the message is made. At Multiply the coordinator takes the slots of $`Q\,\mathsf{cy}`$ off the sums of squares.

While a block is unopened, one byte follows the sums, and 1 is the *word* that opens the next block in the coming round. A round in which no block is in its steps has empty messages, and its reply must hold the word. A block is *ready* at the reply to its last openings, and $`\mathrm{dg}_b`$ is the digest after the fold of this reply. Once all blocks are ready, a party erases its shares $`\mathsf{ps}`$. Prove takes a ready block only, and $`V_1`$ and the statement hold $`\mathrm{dg}_b`$ for dg. A refusal in the chain ends the pool with its open calls. The coordinator calls no attempt in a block that is not ready, or beside a pool with another count of attempts in a block than the row. An honest coordinator gives one word for each spent block, so a first block that signs takes $`R + 10`$ rounds, or $`R + 9`$ with a dash.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| start | class, tree, ahead | picked | the request, which is the approval; the task must be equal; the tests above |
| 1 | lengths of sums, quotients and frames | tested | those of sums and quotients formed from class, layout, $`S`$ and the own rank; one frame for each partner, and the frames fill the bytes; then section 4; the own piece, the secret of Toss and $`\mathsf{z}`$ leave after all tests |
| 2 | pieces and secrets | tested | C5 and the commitments of List, on one verdict |
| chain | count of values | formed | the words so far |
| | sums | free | count formed, below $`P`$; C7 on squares; folded |
| | word | picked | one byte, 0 or 1, just while a block is unopened; 1 after an empty round; folded; blocks open in their order, each once |
| | carries | tested | after Multiply alone; section 4; not folded; applied before any program starts |
| | pads | formed | pair keys on block and digest, or on round and digest |
| Prove | block | picked | ready; the tests of X8 |
| | $`\mathrm{dg}_b`$, opened values, spare sums | formed | memory, as kept at the replies |
| coordinator | messages | free | it tests lengths, frames and ranges before it adds |

**Table 5.** The rows on pool and signing that change.

## 6. Duties, limits, costs and test vectors

X9 sets the duties. Pools of all classes may share one store, as the proof makes each lever a field of the task. The host runs them under one list of marks and one count of starts. Ahead of time, the callers at all parties fix which classes they approve under a dealt key or under all keys of a description: no test enforces them, and the worst one sets the bound. A pool holds at most 1,814 attempts and 64 answered calls, so [2<sup>54</sup> starts](../proofs/glaze-lasting-samples-bound.md#5-counts-and-figures) of pools and set-ups at each party, over all these keys, stay inside the caps of the bound, and no party starts more. [The bound](../proofs/glaze-lasting-samples-bound.md#1-setting-and-theorem) also admits pools of X8 as one more kind that callers fix ahead, under the same lock, marks, counts, stops and word for the form. A store has one load at a time: a host that loads it anew for the other kind first settles the owed write, ends the pools and releases the load, and then reads the list again. Two duties are different.

- *One delivery.* Replies of the chain do not carry the number of their round, and with one block ahead one reply stays due for as long as the pool lasts. So the host hands each reply to the library once and in order: a repeated or stray reply ends the pool along with its open calls ([tried in 13 rounds](../code/glaze/lasting-levers/tests/cases/chain.rs): nine end at once and four later, and nobody is marked), or else is taken as the next reply and spoils the pool.
- *One build.* Here the version is the name of the design as written in the task. Changing any value formed in this file calls for a new name, and all functions on stored values must stay those of X2 to X4.

*Limits.* The limits of X10 hold here too, save for the cap of 16,384 slots in L12. [The proof](../proofs/glaze-lasting-levers.md#6-limits) justifies the following.

- In the classes A to C the chance that a run errs is under $`2^{-128.4}`$, not $`2^{-131.2}`$. With a dash, a hash call errs with $`2^{-193.5}`$ instead. The figure for a store is the largest figure for a run among the pools it serves, with the figure for a hash call added once if it serves a class with a dash.
- The chance that a missed key gets an honest member marked is under $`2^{-40.8}`$ for a session at $`N = T`$ at the caps (747 values, 32 signers), and under $`2^{-41}`$ with 30 signers or fewer. When $`N \gt T`$, this term is under $`2^{-47.5}`$ for a session at these caps and under $`2^{-52.7}`$ on the priced pool of row 142, whether the key is dealt or comes from one run of key generation. It is added to the other terms of [the theorem](../proofs/glaze-lasting-samples-state.md#5-false-marks-and-progress).
- A store is judged by the worst class it serves. [These steps have a bound](../proofs/glaze-lasting-samples-quantum.md) that holds against quantum queries. For 17 of 25, one run of key generation, $`2^{10}`$ set-ups and free databases, it is void once there are $`2^{129.4}`$ queries in $`2^{64}`$ layers ($`2^{126.5}`$ with a dash). Over all work it falls about 57 bits short of the level of ML-DSA-65 (49 after one set-up), and 22 to 32 bits short where it reaches 1. Its claims do not go below about $`2^{-58}`$ ($`2^{-68}`$ after one set-up), and an online error of $`2^{-64}`$ in the classes A to C comes on top. [Wider constants with a tossed name](../proofs/glaze-lasting-samples-quantum.md#1-forms-and-model) reach the level on ML-DSA-87's verifier for static corruption and the classes with no dash ([Table 4 there](../proofs/glaze-lasting-samples-quantum.md#5-figures)); they are outside this file.<sup>margins [estimated](../code/calc/variants/glaze_lasting_samples_quantum.py)</sup>
- With one block ahead the session stays open while the calls run: the shares of products of all blocks are held in memory until the last block is ready or the pool ends. In either mode, the shares of slots are kept until the pool ends. The store and the pair keys rebuild the shares of slots and of products from the messages of the session, during the pool and after it.
- A false carry spoils all slots of its product. The pool then ends without blame, at C7 or at a Check that reads this product; the end at a Check appears in [the session tests](../code/glaze/lasting-levers/tests/session.rs) and [the chain cases](../code/glaze/lasting-levers/tests/cases/chain.rs). Treating the values as normal, the chance that an honest session of five signers or more runs into one stays under 0.3%.<sup>[estimated](../code/calc/variants/lasting_samples_levers.py)</sup> At the caps of class A with 32 signers, on the small form of the store, 4 of 3,000 sessions did.<sup>[measured](../code/glaze/lasting-levers/runs/false-carries.txt)</sup>
- A coordinator may include a word in each reply or include none, and neither choice reveals a secret.

| row | $`T`$ of $`N`$ | class | blocks, groups | kB sent; received (rounds) | core-seconds |
|-|-|-|-|-|-|
| 142 | 17 of 25, groups of four | A | 5, 2 | 114; 160 (14.8) | 0.62 |
| 142 | the same | A′ | 5, 2 | 112; 167 (13.5) | 0.61 |
| 147 | 13 of 19, groups of three | A | 6, 1 | 73; 114 (14.3) | 0.44 |
| 211 | 7 of 10, ML-DSA-65 | A | 5, 2 | 87; 85 (14.8) | 0.29 |
| 212 | 13 of 19, ML-DSA-65 | B | 2, 1, repeated | 505; 284 (19.3) | 0.94 |
| 213 | 17 of 25, ML-DSA-65 | C | 2, 1, repeated | 2,167; 1,004 (21.1) | 3.3 |

**Table 6.** The first signature of a set, for the busiest party, in the mean of 100 signatures, or 50 on rows 212 and 213, each on new pools, with the tree, one block ahead and AVX2, run on dealt keys and stores. With no dealer, on keys checked on two sets, the first line took 112; 159 kB (14.6) and the third 74; 115 (14.5). Times are medians.<sup>[measured](../benchmarks/designs/glaze-lasting-levers.md)</sup> The means move with the count of blocks that a run took, 1.45 to 2.0 for a signature. The set-up and the store are those of X5 and X4, and X10 gives their costs; the key for a new set on groups costs extra (0.8 to 0.9 s at 25, 0.2 s at 19).

[The crate's vectors](../code/glaze/lasting-levers/vectors) are split by part, with one file each for ring, coins, session and signing. Whole runs come in the small form of the tests. In signing.txt one run continues to a second block and call and another to a second pool; one run has five signers at $`T = 3`$. [A second program in Python](../code/glaze/lasting-levers/reference), written from this text, produces every line anew except those marked given in session.txt, which it reads in as inputs. In the order of a party's secret draws, which Glaze leaves free, it matches the code; in keys, dealt stores, seeds, the meter and the order of steps, it matches the tests. The tests run with a feature for testing switched on. A [build without it](../code/experiments/lasting-without-lab) touches no line of these files. The only vectors it meets are the four tasks of set-ups in the vectors of X10, and vectors made for it on one run at 5 of 5, which no second program produces; so a build for real keys can meet the duty of X9 on vectors only there.
