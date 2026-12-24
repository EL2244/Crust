# Timelocks from a black-box KEM

Here we prove lower bounds for timelocks built on a key encapsulation mechanism used as a black box, in support of the page on [timelocks](../../ideas/seeds/timelocks.md).

Theorem 2 concerns schemes whose releases do not depend on ciphertexts, and that encapsulate on fresh coins to listed keys of an ideal KEM and then wrap a message with the session keys and no further call, counting only oracle calls. Within this class, each view that remains secure requires roughly $`L - 1.5\lambda`$ bits of public data, almost an entire key when $`L`$ greatly exceeds $`\lambda`$. Hence no single key can cover all future views the way one BLS key does. A committee may instead announce keys in advance, but then it has to carry them. By Theorem 3, covering every delay up to $`D`$ within a factor $`1 + \varepsilon`$ needs a number of far keys that grows with the logarithm of $`D`$. A simple binary schedule holds about $`1 + \varepsilon/2`$ times that count per doubling, so it is close when $`\varepsilon`$ is small. Theorem 4 bounds the output of a committee that reads posted ciphertexts.

In threshold BLS the committee's signature on a view number doubles as a decryption key for that view, which lets a single public key reach every view ([Gailly, Melissaris and Romailler, 2023](https://eprint.iacr.org/2023/189)). The construction is identity-based encryption; Commonware's library implements it as `bls12381::tle`. [Boneh, Papakonstantinou, Rackoff, Vahlis and Waters (2008)](https://crypto.stanford.edu/~dabo/abstracts/noibe.html) proved that identity-based encryption has no black-box construction from public-key encryption. The requirements of a timelock are weaker, since its keys are released in order and no attacker ever holds the key of a later view. [Katz and Yerukhimovich (2009)](https://doi.org/10.1007/978-3-642-10366-7_12) extend the proof to forward-secure encryption, whose keys are ordered the same way but with time reversed. Their bound counts oracle calls. Theorem 2 instead measures the cost in bits for a natural class of schemes, one in which decryption may read all earlier releases. [Schul-Ganz and Segev (2021)](https://eprint.iacr.org/2021/745) prove a similar count for generic groups, namely that public parameters of $`n`$ group elements support at most $`n`$ identities.

## Encapsulating and wrapping has a horizon

### The model

**The KEM** is ideal. A random injection $`\Gamma`$ maps secret keys of $`\lambda`$ bits to public keys of $`L \gt 2\lambda`$ bits. For every string $`\mathit{ek}`$ of $`L`$ bits, valid or not, a random injection maps coins of $`\lambda`$ bits to ciphertexts, and a random function maps the same coins to session keys. Decapsulation under $`x`$ inverts the injection of $`\Gamma(x)`$ and returns the session key, or fails. FIPS 203 rejects implicitly instead, which a scheme can imitate by hashing the secret key with the ciphertext, at one more oracle that the model leaves out. All programs call these four oracles. Calls are counted and computation is free.

**The class** encapsulates and then wraps. Letters other than $`\lambda`$ and $`T`$ are local to their section, and none stands for a parameter of ML-DSA.

1. A set-up with secret coins makes $`b`$ bits of public data and a *release* $`\pi_v`$ for each view $`v`$. Releases do not depend on ciphertexts.
2. A public program derives at most $`u \le 2^{\lambda/2}`$ keys from the public data, and each view has a list $`K_v`$ of at most $`k`$ of them. Some subsets of a list are *authorized*, and a superset of an authorized set is authorized.
3. A sender encapsulates to each key of $`K_v`$ with fresh coins and wraps a uniform message with the session keys. The wrap may read the ciphertexts and calls none of the four oracles. The session keys of any authorized set unwrap it.
4. Decryption reads the public data, the list, the releases up to $`v`$ and the ciphertext. It makes $`Q_d`$ calls and fails with chance at most $`\varepsilon`$. Set-up and derivation make $`Q_0`$ calls, with $`Q_0 + Q_d \le 2^{\lambda-1}`$.
5. The wrap hides the message from unauthorized sets. A program with $`2Q_d`$ calls gets the public data, the list, all releases and the challenge ciphertext, and may ask for session keys of the challenge, while calls at the sender's coins and decapsulations of the challenge are refused. It finds the message from an unauthorized set with chance at most $`\eta`$.

In their basic form, with fresh coins and pads, three well-known schemes belong to the class:

- one server;
- a committee that deals a key for each view;
- locks to the parties' own keys with a threshold.

Because the [own-key timelock](../../ideas/seeds/timelocks.md) derives its coins from the message, the proof does not extend to it (see [the ways out](#the-ways-out)). Varve's keys are not generated from a seed, which leaves at most the count for expanded keys below applicable to them. Also outside the class are the following:

- lists chosen by the sender;
- keys generated by the sender;
- nested encapsulation.

Let $`\mathsf{Adv}_v`$ bound the chance of opening a ciphertext to $`v`$ from the releases before $`v`$, for programs with twice the calls of the observer in the proof. For $`R`$ views and the parameter $`\gamma`$ of Theorem 2, that is $`2(Q_1 + R\lfloor \lambda k/\gamma \rfloor(2k + Q_d))`$ calls, where the derivation makes $`Q_1`$. The proof uses premise 5 and $`\mathsf{Adv}_v`$ for only two programs, the honest decryption of step 1 and the observer of step 3, which cost a number of honest runs. So it is enough that these two fail, the observer on average over its own coins. This admits wraps and public data that hide only from efficient programs, such as tags, digests and commitments under a fixed hash function.<sup>[Lean](../../lean/LowerBounds/Timelock/Statement/Observer.lean)</sup>

### Few foreign keys

Call a string in a program's output *foreign* if it is a valid key $`\Gamma(x)`$ for an $`x`$ that the program gave neither to $`\Gamma`$ nor to decapsulation.

**Lemma 1.**<sup>[Lean](../../lean/LowerBounds/Timelock/Main.lean)</sup> Let $`b`$ bits of advice depend on all oracles, and let a deterministic program output $`u`$ strings from them. Then $`r`$ distinct strings are foreign with chance at most $`2^{b - r(L - \lambda - 1 - \log_2 u)}`$.

*Proof.* Fix the other oracles and one value of the advice. Count a decapsulation under $`x`$ as a call $`\Gamma(x)`$, and condition on all answers. On the inputs not called, $`\Gamma`$ is a uniform injection. So $`r`$ given strings all lie in its image with chance at most $`(2^\lambda / (2^L - 2^\lambda))^r \le 2^{-r(L - \lambda - 1)}`$. Take the union over $`u^r`$ tuples of positions and $`2^b`$ values of the advice. $`\square`$

### The theorem

**Theorem 2.**<sup>[Lean](../../lean/LowerBounds/Timelock/Main.lean)</sup> For a scheme of the class, $`R`$ views, $`\lambda \ge 3`$ and any $`0 \lt \gamma \le k`$,

```math
\sum_{v=1}^{R} \left(1 - \mathsf{Adv}_v - \varepsilon - \eta - \frac{2(Q_0 + Q_d)}{2^{\lambda}} - \gamma - k e^{-\lambda}\right) \le \frac{b + \lambda}{L - 1.5\lambda - 1} + \frac{u}{2^{\lambda}} .
```

The count includes all data that must exist before sending, rather than only the portion a single sender reads. For concrete numbers we heuristically model ML-KEM-768 as such an ideal KEM, taking as the secret key the 32-byte half of its seed that determines the public key, and as valid keys only those that key generation outputs. This gives $`\lambda = 256`$ and more than $`2^{9242}`$ well-formed keys. If each view loses at most 1% in the sum, a view requires 8,768 bits, that is 1,096 of the 1,184 bytes of a key, minus 266 bits over all views.<sup>[Lean](../../lean/LowerBounds/Timelock/Main.lean)</sup> At ten views per second, a day of 864,000 views needs 0.94 GB, compared with 1.02 GB for announcing one key per view.<sup>[computed](../../code/calc/bounds/timelock.py)</sup> ML-KEM has more valid keys than this reading grants: [rounded keys](#the-ways-out) open from the same seeds at 800 bytes per view.

*Proof.* An *observer* works only from public values. In step 0 it derives all lists. In step $`v`$ it encrypts $`m = \lfloor \lambda k / \gamma \rfloor`$ fresh messages to the view $`v`$ and decrypts them with the releases up to $`v`$. It records every $`x`$ given to $`\Gamma`$ or to decapsulation. Let $`\mathcal{R}_v`$ be the keys $`\Gamma(x)`$ recorded up to step $`v`$.

1. *A decryption touches an authorized set.* For a fresh ciphertext let $`\Sigma`$ be the keys of $`K_v`$ whose secret key was used. A session key is learned by decapsulating, or by calling an oracle at the sender's coins. Swap the coins of a key with any point not yet called, in both tables of that key. This keeps the ciphertext, the session key and all decapsulations. So a run of $`Q = Q_0 + Q_d`$ calls names the coins with chance at most $`Q/(2^\lambda - Q) \le 2Q/2^\lambda`$. Otherwise the run is a program for premise 5, at one more call $`\Gamma(x)`$ for each decapsulation to see which key it opens. So decryption succeeds with $`\Sigma`$ unauthorized with chance at most $`\eta' = \eta + 2Q/2^\lambda`$.
2. *The observer records one.* Fix the oracles, the public data and the releases. Call a key *heavy* if it lies in $`\Sigma`$ with chance at least $`\gamma/k`$. A trial uses a key that is not heavy with chance at most $`\gamma`$. If the heavy keys are unauthorized, each trial fails, or succeeds with $`\Sigma`$ unauthorized, or uses a key that is not heavy. On average the heavy keys are thus authorized with chance at least $`1 - \varepsilon - \eta' - \gamma`$. The $`m`$ trials miss one of them with chance at most $`k(1 - \gamma/k)^m \le k e^{-\lambda}`$, where the last step uses $`\lambda \ge 3`$.
3. *It did not have one before.* An adversary runs steps 0 to $`v - 1`$, which need only the releases before $`v`$, and decapsulates the challenge under the recorded keys. So $`\mathcal{R}_{v-1} \cap K_v`$ is authorized with chance at most $`\mathsf{Adv}_v`$.
4. *Each such view adds a foreign key.* Let $`X_v = 1`$ if $`\mathcal{R}_v \cap K_v`$ is authorized and $`\mathcal{R}_{v-1} \cap K_v`$ is not. The mean of $`X_v`$ is at least the $`v`$-th term. If $`X_v = 1`$, some key of $`K_v`$ is first recorded in step $`v`$. These keys differ for different $`v`$, and they are foreign for step 0, whose advice is the public data.
5. *The count.* Put $`r = \lceil (b + \lambda)/(L - 1.5\lambda - 1) \rceil`$. By Lemma 1, $`r`$ keys are foreign with chance at most $`2^{-\lambda}`$. So the mean number of foreign keys is at most $`r - 1 + u 2^{-\lambda}`$. $`\square`$

### The ways out

Each case below drops a premise of Theorem 2. That breaks the proof or lowers its count, but need not give a scheme that beats the bound.

- If every string is a valid key, a hash of the view is a foreign key and the bound of Lemma 1 is empty.<sup>[Lean](../../lean/LowerBounds/Timelock/Witness/Controls.lean)</sup> On its own this yields no scheme, since no party knows the secret. Such keys do not escape the separation above, nor the one for generic groups whose elements are strings ([Zhandry, 2022](https://eprint.iacr.org/2022/226), Theorem 1.9). A master secret must open every hashed key. BLS gets this from the pairing, and lattice IBE from a trapdoor ([Gentry, Peikert and Vaikuntanathan, 2008](https://eprint.iacr.org/2007/432)).
- A construction may place the code of the KEM inside a circuit. By garbling encryption, [Döttling and Garg (2017)](https://eprint.iacr.org/2017/543) obtain identity-based encryption from Diffie-Hellman without pairings, or from factoring. Their construction additionally requires chameleon encryption, which they build from the same assumptions.
- Keys need not be generated from a seed. Decapsulation as specified in FIPS 203 accepts any expanded key, since it does not check the range of coefficients (FIPS 203, section 7.3). The number $`2^\kappa`$ of secret keys enters the proof only at step 5, and for $`\lambda \le \kappa \lt L/2`$ the proof gives $`L - \kappa - \lambda/2 - 1`$ bits per view. With every key in the standard's range of coefficients admitted, $`\kappa = 3{,}823`$, and at the same 1% loss a view still requires 654 bytes, minus 262 bits over all views.<sup>[Lean](../../lean/LowerBounds/Timelock/Statement/Observer.lean)</sup> Allowing wider keys reduces the cost further: coefficients up to 3 give $`\kappa = 4{,}569`$ and 562 bytes, and beyond $`\kappa = 4{,}620`$ the premise $`\kappa \lt L/2`$ of the Lean statement fails.<sup>[computed](../../code/calc/bounds/timelock.py)</sup> The written proof does not need this premise. Lemma 1 uses only $`2^L - 2^\kappa \ge 2^{L-1}`$, so the count holds while $`L - \kappa - \lambda/2 - 1`$ is positive.<sup>proof</sup> Coefficients up to 4, as in a sum of two standard secrets, give $`\kappa = 5{,}126`$ and 493 bytes, and the count is void from coefficients up to 27.<sup>[computed](../../code/calc/bounds/timelock.py)</sup> [Summed keys](../../ideas/seeds/timelocks.md#a-single-key-per-view) lie outside the model for another reason: they use the algebra of the KEM. A sum of public keys on one matrix is again a valid key, formed with no call, and a random $`\Gamma`$ has no such structure.
- An ML-KEM key may be published rounded. The public data hold $`\rho`$ and, for each coefficient of $`\mathbf{t}`$, its bin among $`2^d`$. Senders fill the bins by a hash of these data and run the standard's Encaps on the filled key. The release is still the 32-byte seed, from which a reader forms a decapsulation key around the filled key and runs the standard's Decaps. At $`d = 10`$, 9 and 8 a view takes 992, 896 and 800 bytes, and decapsulation fails with chance about $`2^{-106}`$, $`2^{-49}`$ and $`2^{-13}`$. With 201 bins it takes 767 bytes and fails with chance 1%.<sup>[measured; failure estimated](../../code/calc/bounds/timelock-rounded.py)</sup> A uniform $`\mathbf{t}`$ gives a uniform filled key, so with the hash as a random oracle the ciphertext hides under MLWE as for a whole key.<sup>sketch</sup> A filled key is an expanded key with a wide error, outside the counts of 1,096 and 654 bytes. At $`d = 8`$ it has $`\kappa = 5{,}845`$, for which the written proof gives 404 bytes.<sup>[computed](../../code/calc/bounds/timelock-rounded.py)</sup>
- The wrap may make calls to the KEM. Left uncounted, these calls break step 1, because with $`2^{\lambda}`$ calls the wrap could hold the table of ciphertexts.<sup>[Lean](../../lean/LowerBounds/Timelock/Witness/Controls.lean)</sup> Coins derived from the message break step 1 as well. The theorem applies to a wrap through a fixed hash function unrelated to the KEM.
- The public data may grow as the committee announces keys in advance. This case is the subject of the next section.
- Releases may read ciphertexts, a case handled in the section after the next.

## Far views cost a logarithm of keys

A sender may accept a late opening: for a delay of $`d`$ views, any key between $`d`$ and $`(1 + \varepsilon)d`$ views ahead. How many keys must then be outstanding? (For $`\varepsilon \lt 1`$ every view still gets a key, so this saves storage of far keys and not keys made.) A *schedule* is a family of keys, each with a view $`x`$ and an earlier view $`c`$ at which it is announced. It is announced $`x - c`$ views *ahead*. The schedule *serves* $`D`$ if at each view $`y`$, each delay $`1 \le d \le D`$ has an announced key for a view in $`[y + d, y + d + \lfloor \varepsilon d \rfloor]`$. The keys announced by $`y`$ for views beyond $`y + U`$ are *far*. In a protocol, $`U`$ is what the sitting committee's set-up covers, and far keys must be carried across changes of committee. Put $`W = \varepsilon(D + 1) + 1`$ and $`W_0 = \varepsilon(U + 1) + 1`$.

**Theorem 3.**<sup>[Lean](../../lean/LowerBounds/Timelock/Main.lean)</sup> A schedule that serves $`D`$ holds at least $`(\log_2(W/W_0) - 0.0861)/\varepsilon`$ far keys on average over time, in the limit of ever more views. Averaged only over every $`E`$-th view, the same holds with $`U + E - 1`$ for $`U`$.

*Proof.* Let $`U \le D`$, since the bound is empty otherwise. Let $`a(x)`$ be the most views ahead that a key for $`x`$ is announced, or 0.

1. *Time average.* The earliest key for $`x`$ is far at $`(a(x) - U)^+`$ views. So the average is at least the mean of $`(a(x) - U)^+`$ over views $`x`$, up to end effects, with equality if no view has two keys. On every $`E`$-th view it is far at least $`(a(x) - U - E + 1)/E`$ times.
2. *The earliest key of a gap.* Take the open interval of views between $`s`$ and $`s + G`$, and the view $`x`$ inside whose key is announced first, at $`c`$. At the view $`c - 1`$ no key inside is announced. The delay $`d = s + 2 - c \le a(x) + 1`$ points at $`s + 1`$. If $`d \le D`$, its window must reach the far end, so $`G - 1 \le \varepsilon d`$. If $`d \lt 1`$, or no key lies inside, the delay 1 at the view $`s`$ gives $`G - 1 \le \varepsilon`$. Hence $`a(x) \ge D`$ or $`G - 1 \le \varepsilon(a(x) + 1)`$, and $`\varepsilon (\min(a(x), D) - U)^+ \ge \min(G, W) - W_0`$.
3. *Splitting.* Split the interval at $`x`$ and repeat. Put $`g(G) = G \log_2(G/(2W_0)) + W_0`$ for $`G \ge W_0`$, and 0 below. For $`G = G_1 + G_2`$ one has $`g(G) \le (G - W_0)^+ + g(G_1) + g(G_2)`$. If both parts reach $`W_0`$ this is convexity of $`G \log G`$. If $`G \le 2W_0`$ the first term suffices, since $`(1 + t)\log_2(1 + t) \le 2t`$ on $`[0, 1]`$. If one part is below $`W_0`$, compare with the split at $`W_0`$, as $`g`$ grows. By induction an interval of size $`G \le W`$ contributes at least $`g(G)/\varepsilon`$.
4. *The rate.* A split of an interval longer than $`W`$ contributes at least $`(W - W_0)/\varepsilon`$. So each view contributes at least the least value of $`(g(l) + W - W_0)/(\varepsilon l)`$. For $`l \ge W_0`$ this is $`(\log_2(l/(2W_0)) + W/l)/\varepsilon`$, least at $`l = W \ln 2`$, where the bracket is $`\log_2(W/W_0) + \log_2 \ln 2 - 1 + 1/\ln 2`$. The constant is $`-0.08607`$. Smaller $`l`$ give no less. $`\square`$

**The binary schedule.**<sup>[Lean](../../lean/LowerBounds/Timelock/Main.lean)</sup> If $`2^j`$ is the highest power of two that divides $`x`$, call $`j`$ the *level* of $`x`$ and announce the key for $`x`$ this many views ahead: $`a_j = \min(D + \lfloor \varepsilon D \rfloor, 2^j - 2 + \lceil (2^{j+1} - 1)/\varepsilon \rceil)`$. A view with $`a_j \le 0`$ gets no key. The schedule serves $`D`$, and each level $`j`$ adds at most $`1/\varepsilon + 1/2`$ far keys on average.

*Proof.* Fix $`y`$ and $`d`$. Take the largest $`j`$ with $`2^j \le \lfloor \varepsilon d \rfloor + 1`$, and the least multiple $`x`$ of $`2^j`$ from $`y + d`$ on. It lies in the window. Also $`\varepsilon d \lt 2^{j+1} - 1`$, so $`x - y \le d + 2^j - 1`$ meets the second term of $`a_j`$, and the window's end meets the first. Last, $`a_i`$ grows with $`i`$. A fraction $`2^{-(j+1)}`$ of the views has level $`j`$, and $`a_j 2^{-(j+1)} \le 1/\varepsilon + 1/2`$. $`\square`$

The constant 2 in $`a_j`$ cannot be raised. Putting 3 in its place misses a delay at $`\varepsilon = 1/4`$ and $`D = 4{,}096`$.<sup>[Lean](../../lean/LowerBounds/Timelock/Witness/Controls.lean)</sup> The slope of the binary schedule is close to optimal. Whenever $`\varepsilon \le 1`$ and $`\Lambda = \log_2(W/W_0) \ge 2`$, every schedule that serves $`D`$ holds on average at least $`(1/\varepsilon + 1/2 - \varepsilon (\ln 2)/8)(\Lambda - \log_2 \Lambda - 2.1)`$ far keys.<sup>[Lean](../../lean/LowerBounds/Timelock/Main.lean)</sup> The proof of this bound refines step 2 of Theorem 3 using the distance from $`s`$ to $`x`$ and weights each split by its binary entropy. The gain over Theorem 3 is only asymptotic: at $`\varepsilon = 1/4`$ the new bound exceeds Theorem 3 only past 78 doublings.

| $`U`$ | $`\varepsilon`$ | $`D`$ | Theorem 3 | Theorem 3 at $`E = U`$ | binary schedule |
|-|-|-|-|-|-|
| 864,000 | 1/4 | $`2^{27}`$ | 28.7 | 24.7 | 34.4 |
| 864,000 | 1/4 | $`2^{40}`$ | 80.7 | 76.7 | 92.9 |
| 864,000 | 1/4 | $`2^{64}`$ | 176.7 | 172.7 | 200.9 |
| 864,000 | 1/32 | $`2^{64}`$ | 1,414.1 | 1,382.1 | 1,442.8 |
| 36,000 | 1/4 | $`2^{64}`$ | 195.1 | 191.1 | 221.2 |

In the last three columns, far keys are counted as limits of the average over ever more views. A run of many fewer than $`D`$ views need not attain these counts. Every entry is [computed](../../code/calc/bounds/timelock.py). The first and third rows, apart from the column at $`E = U`$, also appear in Lean, with upper bounds of 34.41 and 200.95. Hence roughly 200 far keys reach any delay up to $`2^{64}`$ views within a quarter. Coarser rounding, a shorter $`D`$, or a key made on request while the sender waits would allow fewer keys.

## Posted ciphertexts

Here the committee gains the ability to read the ciphertexts that senders post. With this in place, each ciphertext is opened by one of two means. Either the public decapsulates it under an authorized set of released keys, or something specific to that ciphertext appears in what the committee outputs. For public decapsulation, the proof of Theorem 2 has its observer use only test ciphertexts that are never posted, so that theorem ought to keep bounding the views served this way by the public data as of the moment of sending.<sup>sketch</sup> Theorem 4 bounds the cost of opening through the committee's output.

**Theorem 4.**<sup>[proof](own-keys.md#3-posted-ciphertexts-cost-their-openings)</sup> Keep the KEM and premises 1 and 2 of the class. Sender $`j`$ encapsulates on fresh coins to each key in the list of a view that public data fix, and posts its encapsulations, lock data and $`M_j \oplus G(\ell_j, \kappa_j)`$, for a random oracle $`G`$ and a label $`\ell_j`$ of its own, such as a key with its encapsulation. With no call it computes $`\kappa_j`$ and lock data from public data, its list, encapsulations, fresh coins and session keys (or labelled hashes of these keys). For uniform session keys, each value of $`\kappa_j`$ has chance at most $`2^{-\lambda}`$ given any values of public data, list, encapsulations, lock data and session keys of an unauthorized set. Messages are independent of all else. Put $`s_j = -\log_2(2^{-H_\infty(M_j)} + Q/(2^\lambda - Q))`$ for $`Q \lt 2^{\lambda-1}`$ calls beside those for the output; $`Q`$ counts set-up, derivation, senders and decryption. If with chance $`p`$ decryption returns $`n`$ messages to lists of at most $`k`$ keys, decapsulating each only under an unauthorized set, the output takes $`(p - (nk)^2 2^{-\lambda-1}) 2^{\sum_j s_j}`$ values or more.

Masks with no label, and senders whose $`\kappa_j`$ or lock data take other calls or read the message, lie outside the theorem.

If $`T - 1`$ of $`T`$ releasing parties and the decryption together decapsulate only under unauthorized sets, the same bound holds for the string of the remaining party, with their calls counted in $`Q`$.<sup>[proof](own-keys.md#3-posted-ciphertexts-cost-their-openings)</sup> For uniform 32-byte messages, $`\lambda = 256`$, $`2^{64}`$ calls and $`p`$ near 1 this is just under 24 bytes per ciphertext, and 1.6 kB from all $`T = 67`$ parties if the premise holds for each set of $`T - 1`$.<sup>[computed](../../code/calc/bounds/timelock.py)</sup>

## What Lean covers

| Statement | File | Theorem |
|-|-|-|
| The model, Lemma 1 | [Statement/Kem.lean](../../lean/LowerBounds/Timelock/Statement/Kem.lean) | `sparse_keys` |
| Theorem 2 against the two programs, their calls, the numbers | [Statement/Observer.lean](../../lean/LowerBounds/Timelock/Statement/Observer.lean) | `kem_horizon`, `kem_horizon_calls`, `kem_horizon_bits` |
| Theorem 3, the slope, the schedule, two rows | [Statement/FarKeys.lean](../../lean/LowerBounds/Timelock/Statement/FarKeys.lean) | `far_keys`, `far_keys_slope`, `binary_schedule`, `far_keys_row` |
| One server with one key of 9,242 bits meets all premises against the two programs at a loss below 1%, also with a tag in the wrap | [Witness/Secure.lean](../../lean/LowerBounds/Timelock/Witness/Secure.lean) | `Kem.witness`, `Kem.witness_tagged` |

Lean models programs as deterministic trees of calls and a randomized program as an average of such trees. Since the witnesses have one server and one or two views, Lean exhibits no member of the class with a threshold. Lemma 1 is stated in Lean for programs that call only $`\Gamma`$, the case to which the first step of its proof reduces. The following is not covered by Lean:

- implicit rejection;
- a hash modelled as a further oracle;
- posted ciphertexts;
- the step from schedules to bytes carried across committees.

## Credit

At the heart of the proof of Theorem 2 is an observer that watches test decryptions, an idea borrowed from Boneh, Papakonstantinou, Rackoff, Vahlis and Waters (2008). For comparison we use the threshold-BLS timelock of Gailly, Melissaris and Romailler.
