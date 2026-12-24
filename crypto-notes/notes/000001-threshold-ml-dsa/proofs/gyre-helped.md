# Helped Gyre: protocol and proof

This file specifies the protocol of [helped Gyre](../ideas/test-opened/gyre-helped.md) and reduces its security to that of the stock ML-DSA-65 signer. The parties form a group with a coordinator. [Helpers](../terms.md#helper) prepare each nonce, and no dealer takes part in key generation, which runs among the parties. A forgery under a key made by this key generation maps to a forgery against the stock signer, with $`\mathbf{t}`$ given and one call per attempt. An *attempt* is one try at a signature on one prepared nonce. Nonces are prepared before the message in a [batch](../terms.md#batch), whose polynomials each carry $`\kappa`$ values, the *slots*; each attempt is one slot of a [group](#the-batch) of $`\kappa`$ attempts. Here the stock signer draws its keys and nonces. The further terms from it to unmodified FIPS 204 as written are in [Section 6 of Gyre's proof](gyre.md#6-reduction-to-fips-204), and Lean joins that step, to the internal functions with bounded loops, under static corruption. The rest of the bound is made up of terms for decision MLWE at the masks' distribution, terms for ML-KEM-1024, which links the parties, and statistical terms.

Corruption is adaptive and of class *memory*: on corrupting a party the adversary obtains that party's lasting state and present state, but no value that the party has erased. $`\mathsf{PRF}`$, $`G`$ and $`\mathsf{Hash}`$ are random oracles with classical queries.

The $`M`$ helpers include at most $`h`$ corrupt ones. Their polynomials have degree $`D_0 = h + \kappa - 1`$ and carry $`\kappa`$ slots, with $`M \ge 2D_0 + 1`$, $`M \ge 2`$ and $`1 \le \kappa \le h + 1`$.

- In *setting A* the helpers are themselves key holders, $`N \ge 2T - 1`$, and $`h = T - 1`$ limits corruption in all roles.
- In *setting B* the helpers are not key holders, and corruption may reach $`T - 1`$ holders and $`h`$ helpers.

By the theorem of [section 4](#4-the-theorem), under its premises on the callers' seeds and on ML-KEM's keys, the adversary's advantage is at most

```math
\mathsf{Adv} \le R_k\big[\mathsf{Adv}^{\mathsf{stock}} + 3Q_s\,\mathsf{Adv}^{\mathsf{mask}} + \varepsilon_s\big] + (Q_b + 3R_k)\,\varepsilon_c + \frac{Q_o + Q_sT}{q^{11}} + \frac{Q_o}{q^{16}} + n_{ct}\,\mathsf{Adv}^{\mathsf{KEM}} + \frac{4Q_o + n_{ct}^2}{2^{256}} + \frac{N_pN_n^2}{2^{257}} + \frac{Q_o^2}{2^{512}} + \varepsilon_{\mathrm{key}} ,
```

with each term as defined in that section. All the proofs below are paper proofs. [Section 8](#8-what-lean-covers) explains how the Lean model differs from the paper's, [a further file](gyre-helped-variants.md) proves the forms of sections 6 and 7, [section 9](#9-inputs-of-the-forms-with-no-code) collects the inputs of the forms that have no code, and [section 10](#10-blank-keys-test-signatures-and-records) proves the callers' rules on blank keys, test signatures and records.

## 1. The circuit

Throughout, $`Y_0 = 523{,}776`$.

A *show* sends a sum of products of [points](../specs/gyre-helped.md) (the values the helpers hold of shared polynomials) minus a masking polynomial of degree $`M - 1`$. Its value is then kept (less a random mask, and shared again), opened, or handed off. Each helper computes every root, inverse, sign and weight itself from opened values, slot by slot. It then uses its point of the polynomial of degree $`\kappa - 1`$ through them, and the coordinator gives no point.

A *bit* is $`(1 + a/\beta')/2`$ for a random $`a`$ whose square is opened, where $`\beta'`$ is the root of $`a^2`$ in $`[0, (q-1)/2]`$.

A *trit* keeps $`a^2`$ for a random $`a`$ and opens $`a^3`$. It is $`(a/s - a^2/s^2)/1{,}898{,}495`$ for the cube root $`s = (a^3)^{1{,}862{,}315}`$. Since $`1{,}898{,}495^2 \equiv -3`$, a trit is uniform on $`\lbrace -1, 0, 1 \rbrace`$, and two trits give $`U[-4, 4]`$.

A *range-tested value* is a value $`V`$ of 23 bits, uniform on $`[0, q)`$. For a random $`\tau'`$, the product of $`\tau'(296 + S)`$ and $`\tau'(941{,}781 + S')`$ is opened. It is a non-square exactly when $`V \lt q`$. Here $`S`$ counts the ones among bits 13 to 22, and $`S'`$ adds to them the zeros among bits 0 to 12. This holds for all 154 pairs of counts.<sup>[Lean](#8-what-lean-covers)</sup>

A *character test* on a form $`\varphi \ne 0`$ opens $`g = \varphi \tau'^2(2a_0 + 3\beta_0)`$. Here $`b`$ is a bit whose square $`a_0^2`$ has opened and whose root is $`\beta_0`$. Then $`g = \varphi \tau'^2\beta_0 5^b`$. Since 5 is a non-square, $`\chi(g)\chi(\beta_0) = \chi(\varphi)(-1)^b`$ is public, where $`\chi`$ is the quadratic character. Each helper gives the bit the factor $`-\chi(g)\chi(\beta_0)/\beta_0`$ in place of $`1/\beta_0`$. This turns the bit into $`[\varphi \text{ is a square}]`$.

Before the message, for each slot:
1. Of 1,292 candidates, the first 1,280 that pass the range test give $`\xi`$ and $`\mathbf{y}_0 = \lfloor \xi/8 \rfloor - Y_0`$. The mask $`\mathbf{m}`$ is $`U[-4,4] + 9U[-32,31]`$.
2. Of 1,550 candidates, the first 1,536 that pass give $`R`$. Draw $`u`$ on $`[0,16)`$ and $`\mathbf{m}' = U[-4,4] + 9U[0,1] - 5`$ on $`[-9, 8]`$.
3. Open $`D = \mathbf{x} - R`$ for $`\mathbf{x} = 16(\mathbf{A}(\mathbf{y}_0 - \mathbf{m}) + \mathbf{m}' + \gamma_2) + u`$; a helper's point of $`\mathbf{x}`$ is then its point of $`R`$ plus that of the public $`D`$. Put $`\vartheta = \lfloor (q - D + 512)/1024 \rfloor`$ and $`o = D + 1024\vartheta - q \in [-511, 512]`$.
4. Two character tests give $`\mathsf{wrap} = [\lfloor R/1024 \rfloor \ge \vartheta]`$, and a third gives the borrow $`B`$. Keep $`E = R \bmod 16 - u - \mathsf{wrap} + 16B \in [0, 15]`$.

The character tests' forms $`\varphi`$ compare bits. Write $`\vartheta = \vartheta_0 + 2\tau_0 + 128\tau_1`$ with $`\vartheta_0 \in \lbrace 0, 1 \rbrace`$ and $`\tau_0, \tau_1 \lt 64`$.

- Test 0 reads bits 11 to 16 of $`R`$ against $`\tau_0`$. Its carry is bit 10 of $`R`$ if $`\vartheta_0 = 1`$, and 1 if not.
- Test 1 reads bits 17 to 22 against $`\tau_1`$, with the result of test 0 as its carry, and gives $`\mathsf{wrap}`$.

Each form is affine in the six bits $`b`$ and the carry. Its constant and weights are in row $`\tau`$ of a table of 64 rows. It is a nonzero square exactly if $`b \gt \tau`$, or $`b = \tau`$ and the carry is 1.

The borrow's form is $`48{,}140 + (R \bmod 8) + 6{,}846{,}142 R_3 - (u \bmod 8) + 3{,}222{,}806 u_3 - \mathsf{wrap}`$, where $`R_3`$ and $`u_3`$ are the bits of weight 8. It is a nonzero square exactly if $`R \bmod 16 - u - \mathsf{wrap} \lt 0`$.

The crate's [circuit.rs](../code/gyre-helped/src/circuit.rs) holds the table and the borrow's form. Its test compares all 8,192 cases of the wrap tests and all 512 of the borrow, and each form turns out nonzero and exact (computed).

The outputs are $`(\xi, \mathbf{x}, E, \mathbf{m})`$.

- $`\xi`$, $`\mathbf{x}`$ and $`E`$ are at degree $`D_0`$.
- $`\mathbf{m}`$ is carried by no show. It is held as sums of products of points with public values, of degree $`D_0 + \kappa - 1`$.

$`\mathsf{pub}`$ stores $`D \bmod 1024`$ along with a flag for a [void](#the-batch) slot, meaning a slot dropped because an opened value is zero, an opened square or cube is not one, or it has used up its spares. Put $`\mathbf{w}_1 = (-D - E) \bmod 16`$, $`\psi(c) = \xi + 8c\mathbf{s}_1`$, $`\psi'(c) = \mathbf{x} - 16c\mathbf{s}_2`$ in $`[0, q)`$, and $`v = \lfloor (\psi' + \mathbf{w}_1)/16 \rfloor - \gamma_2`$.

**Test** passes if all four of these hold:

- (T1) $`o + 16\beta \le \psi' \lt o + q - 16\beta`$;
- (T2) $`-261{,}683 \le v \le 261{,}682`$;
- (T3) at most 55 coefficients have $`v + 9 + c\mathbf{t}_0 \gt \gamma_2`$ or $`v - 8 + c\mathbf{t}_0 \le -\gamma_2`$;
- (T4) $`8\beta \le \psi \lt q - 8\beta`$.

On a pass, $`\mathbf{z} = \lfloor \psi/8 \rfloor - Y_0 - \mathbf{m}`$.

**Lemma 1 (Ahead).** In a slot that is not void, all that opens before the message is independent of $`(\xi, \mathbf{m}, \mathbf{m}', u)`$.<sup>[Lean](#8-what-lean-covers), for one slot</sup>

*Proof.* An opened square or cube is independent of its sign or trit. The product of a range test is uniform on squares or on non-squares, according to its verdict. A character test opens a uniform nonzero value. $`D`$ is uniform, since $`R`$ is uniform on $`\mathbb{Z}_q`$. Whether a slot is void depends only on the view. □

**Lemma 2 (Uniform).** $`(\mathbf{w}_1, \xi, \mathbf{x})`$ reads the masks only through $`\mathbf{b} = \mathbf{Am} - \mathbf{m}'`$, and is uniform given $`D`$ if $`\mathbf{b}`$ is.<sup>[Lean](#8-what-lean-covers)</sup>

*Proof.* $`X = D + R - q \mathsf{wrap}`$ is the lift of $`\mathbf{x}`$ into $`[o, o + q)`$. Since $`q \equiv 1 \pmod{16}`$, we get $`\mathbf{w}_1 = (u - X) \bmod 16`$. For uniform $`\mathbf{b}`$, $`\mathbf{x}`$ is uniform given $`(\xi, u, D)`$. □

*Fit* takes a stock signature and does the following:

- it puts $`\mathbf{w}_1, r`$ as the high and low bits of $`\mathbf{Az} - c\mathbf{t}`$;
- it draws $`\mathbf{m}, \mathbf{m}', u`$ and $`l \in [0, 8)`$;
- it puts $`\psi = 8(\mathbf{z} + \mathbf{m} + Y_0) + l`$ and $`\psi' = 16(r + \mathbf{m}' + \gamma_2) + u - \mathbf{w}_1`$ over the integers.

The signature *fits* if Test passes.

**Lemma 3 (Fit).** Fix $`H`$, $`\mathbf{A}`$, the key, $`D`$ and $`\mu`$. A passing view has the distribution of a fitting signature's view. An attempt passes with $`3.492`$ times the chance that a stock pass signs and fits.<sup>[Lean](#8-what-lean-covers)</sup>

*Proof.* Map a draw to $`(\mathbf{y} = \mathbf{y}_0 - \mathbf{m}, \xi \bmod 8, \mathbf{m}, \mathbf{m}', u)`$.

By (T4), $`\psi - 8c\mathbf{s}_1 = \xi`$. So $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$ with $`\lvert\mathbf{z}\rvert \le 523{,}580 + 292 \lt \gamma_1 - \beta`$.

By (T1), $`\psi' + 16c\mathbf{s}_2 = X`$. Write $`X + \mathbf{w}_1 = 16a + u`$ and use $`16 \cdot 2\gamma_2 \equiv -1`$. This gives $`\mathbf{Ay} - c\mathbf{s}_2 \equiv 2\gamma_2\mathbf{w}_1 + r`$ for $`r = v - \mathbf{m}'`$, and (T2) gives $`\lvert r \rvert \lt \gamma_2 - \beta`$.

So the stock loop on $`\mathbf{y}`$ hashes the same input and passes both norm tests, and (T3) bounds its hints. Conversely, a stock pass that fits gives $`\xi \in [0, q)`$ and $`X \in [o, o + q)`$, so the circuit finds the same values.

Both sides draw uniformly. The circuit draws $`\xi`$ with chance $`q^{-1280}`$. The stock loop with Fit draws $`(\mathbf{y}, l)`$ with chance $`2^{-23 \cdot 1280}`$. So a passing draw is $`(2^{23}/q)^{1280} = 3.492`$ times as likely. □

## 2. The protocol

### Lasting state

$`\mathsf{kid}`$ hashes the transcript of key generation, the parties, the slots and the public key.

Key generation gives each pair a key $`k_{ij}`$. It hashes three things:

- the name of its run, defined under key generation below;
- the pair;
- the secrets of one ML-KEM-1024 encapsulation in each direction, under the parties' authentic keys.

Each input of $`\mathsf{PRF}`$ and of a MAC names four things:

- its role;
- the pair in its direction (for the pads of signing, the lower party and then the higher);
- the run ($`\mathsf{rid}`$, $`\mathsf{lab}`$ or $`d_r`$, each of which hashes $`\mathsf{kid}`$, or the name of the run of key generation);
- its index.

Digests, nonces and decapsulation seeds are 64 bytes; MACs, pair keys and other seeds are 32. A pad on a dealt point is uniform in the field of the point and is added there.

Put $`\mathbb{F} = \mathbb{F}_{q^{11}}`$. At each NTT position the 11 values of $`(\psi, \psi')`$ form one element of $`\mathbb{F}`$, and $`E`$ forms 28 more, so

```math
V(c) = (E, \psi(c), \psi'(c)) = V_0 + \hat{c} \ast \Sigma + P(c) \in \mathbb{F}^{284},
```

with $`V_0 = (E, \xi, \mathbf{x})`$, $`\Sigma`$ made from $`(8\mathbf{s}_1, 16\mathbf{As}_1)`$ and $`P(c) = (0, 0, -16c\mathbf{t})`$.

Holder $`i`$ knows a uniform $`K_i`$, fresh for this key. Holders keep shares of degree $`T - 1`$ of $`\mathbf{s}_1`$ and of each $`\sigma_i = K_i \ast \Sigma`$. Each holder also keeps a count of the nonces that it has given out as a signer under this key.

For a few *levels* $`\kappa'`$, helpers keep points of $`K_i + Z_{\kappa'} r`$. Here $`Z_{\kappa'}`$ vanishes on the first $`\kappa'`$ slots, and $`r`$, of degree below $`h`$, is drawn afresh for each level.

Each party keeps the committee of its key generation, and $`\rho`$, $`\mathbf{t}`$ and $`\mathsf{kid}`$ as it tested them there. So no later step takes them from the coordinator. It keeps them in one record with the key. All lists are tested for repeats.

### The batch

A batch runs the circuit, or another program, on all $`M`$ helpers of the key, through the coordinator. It runs several groups of $`\kappa`$ attempts side by side. Its parts are those of [the specification](../specs/gyre-helped.md#4-dealing) of [the crate](../code/gyre-helped), sections 4 to 7. Helper $`j`$, counted from 0, stands at $`x_j = j + 1`$, and slot $`s`$ at $`-s`$.

**Name.** The caller and the coordinator name a task, and the helper refuses unless the two agree. Each helper draws a fresh nonce. Before this nonce leaves, the helper's caller tests that the task is new in its epoch ([section 10](#10-blank-keys-test-signatures-and-records)) and notes it durably, in one step, under $`\mathsf{kid}`$ and the helper's number. $`\mathsf{rid}`$ hashes $`\mathsf{kid}`$, the task and the nonces of all $`M`$ helpers in order. A helper refuses a list of nonces that does not hold its own nonce at its place. It holds the state of one batch and joins one $`\mathsf{rid}`$: it runs its steps once, in order, and stops at its first refusal.

**Dealing.** A pair's *stream* hashes $`k_{ij}`$, $`\mathsf{rid}`$, the phase, the use, the dealer and the receiver.

Dealer $`i`$ makes a *random sharing* of degree $`D_0`$ in three steps:

1. the points of the $`D_0 + 1`$ helpers that follow it come from its streams with them;
2. it interpolates;
3. it sends each remaining helper its point under a pad from their stream.

It makes a *cover* in a similar way. A cover has degree $`M - 1`$ and is zero in every slot. The points of the helpers outside $`i, \dots, i + \kappa - 1`$ come from streams. The dealer solves for the other $`\kappa`$, and sends those that are not its own under pads.

Each helper deals $`\lceil n/(M - h) \rceil`$ of each kind. For $`o \lt M - h`$, output $`o`$ of dealing $`u`$ is $`\sum_i (i + 1)^o p_{i,u}`$. This Vandermonde map makes the outputs uniform, whatever the $`h`$ corrupt dealers send.

The program's sharings and covers are dealt before round 1. The check's are dealt with the echo after the last round. The first coin waits for a further echo, which each helper sends once it has taken the check's dealings. So every honest point of a coin is fixed before any opens.

Dealt points carry no MAC and enter no digest. The degree test below finds a false point of a random sharing of the program. A cover with a nonzero slot is an error of its show, which the check finds.

**Shows.** A *show* is a sum of products $`\sum_t a_t b_t + c`$ at the helper's point. Each factor is a point of a sharing of degree $`D_0`$ or of a public value, and $`c`$ has degree at most $`D_0`$.

- An *opened* show sends its value less a fresh cover.
- A *kept* show sends its value less a cover and a fresh random sharing $`r`$.

The coordinator sends all helpers the slots of the polynomial of degree $`M - 1`$ through the $`M`$ values.

An opened show's slots are public, and nothing else of it is revealed. A kept show leaves helper $`j`$ the point $`r(x_j)`$ plus its point of the polynomial of degree $`\kappa - 1`$ through the slots. This is a sharing of degree $`D_0`$ with the show's slots. Given $`h`$ points, $`r`$ and the cover hide what the honest helpers sent.

Each cover and random sharing serves once. Every show, opened or kept, is a relation for the check.

**Rounds.** For each group, the circuit takes 98,416 fresh random sharings: 85,334 bits, 5,632 trits, and 7,450 values $`\tau'`$ of range and character tests. It takes one more to mask each kept show.

It runs in 13 rounds for $`\kappa \ge 2`$. At $`\kappa = 1`$, a sum of bits and trits by public weights already has degree $`D_0`$. So the five rounds that keep only such sums fall away, and 8 rounds remain. A round's shows read the public values of the rounds before it.

| Round | Opened | Kept |
|-|-|-|
| 1 | 85,334 squares of bits, those of the character tests included | 5,632 squares of trits; 4,608 squares $`\tau'^2`$ of the character tests |
| 2 | 5,632 cubes | 5,684 forms $`296 + S`$ and $`941{,}781 + S'`$, as sums; 4,608 values $`\tau'^2(2a_0 + 3\beta_0)`$ |
| 3 | | 5,684 products $`\tau'(296 + S)`$ and $`\tau'(941{,}781 + S')`$ |
| 4 | 2,842 products of range tests, after which each slot picks its values | |
| 5 | | $`\xi`$, $`R`$ and $`\mathbf{y}_0 - \mathbf{m}`$, as sums |
| 6 | $`D = \mathbf{x} - R`$ | |
| 7, 9, 11 | | the forms of test 0, test 1 and the borrow, as sums |
| 8, 10, 12 | test 0, test 1 and the borrow | |
| 13 | | $`E`$, as a sum |

Weights, table rows and the picks of spares follow from opened values by fixed rules, which use each spare at most once.

A slot is *void* if any of these happens:

- an opened square is zero or not a square;
- an opened cube is zero or not a cube;
- a range product or character test is zero;
- its spares run out.

Each helper voids a slot on the basis of the opened values alone, and the program keeps running for the other slots. An honest slot ends up void in about 1.2% of cases, nearly always through an opened zero. Spares run out with chance about $`10^{-9}`$.<sup>computed: [void slots](../code/calc/gyre/helped.py), [spares](../code/calc/gyre/helped_errors.py)</sup>

**The check.** After the last round, the helpers test every show ([Goyal and Song, 2020](https://eprint.iacr.org/2020/134)).

A *coin* opens as $`\lceil 16/\kappa \rceil`$ random sharings of the check. Each helper sends its points, and the coordinator sends all lists to all. Each helper refuses unless all three of these hold:

- there are exactly $`M`$ lists;
- its own list stands as it sent it;
- every list fits degree $`D_0`$.

The coin is a stream of 16 elements of $`\mathbb{F}_q`$, read as an element of $`\mathbb{F}_{q^{16}}`$. It is hashed from the digest, the coin's index and the opened slots.

The first coin $`\gamma`$ joins the relations of the $`n_s`$ shows into one claim in each slot. Put $`u_i = \gamma^{t+1}a_i`$ and $`v_i = b_i`$ for the products of show $`t`$. Put $`z = \sum_t \gamma^{t+1}(r_t - c_t)`$, where $`r_t`$ is the result of show $`t`$. The claim is $`\langle u, v \rangle = z`$, and every helper holds its points of $`u`$, $`v`$ and $`z`$.

A *fold* of $`K`$ chunks works as follows:

1. it cuts $`u`$ and $`v`$ into $`K`$ chunks;
2. it puts the polynomials $`f`$ and $`g`$ of degree $`K - 1`$ through them at the nodes $`1, \dots, K`$;
3. it keeps $`H(c) = \langle f(c), g(c) \rangle`$ at the nodes $`1, \dots, 2K - 1`$ except $`K`$, as kept shows of their 16 coordinates.

Then $`H(K) = z - \sum_{1 \le c \lt K} H(c)`$. After the fold's coin $`\rho`$, which may not be a node, the claim is $`\langle f(\rho), g(\rho) \rangle = H(\rho)`$.

Folds take 16 chunks while more than 16 entries are left. The last fold takes the rest. It adds to each side, at node 0, a random chunk of its own in $`\mathbb{F}_{q^{16}}`$, from 16 random sharings of the check. It keeps $`H`$ at the nodes $`0, \dots, 2K`$ except $`K`$.

The helpers then open two things, with the same tests of count, own list and fit:

- $`f(\rho)`$, $`g(\rho)`$ and $`H(\rho)`$ of the last fold;
- the *degree test*: a random mask in $`\mathbb{F}_{q^{16}}`$, from 16 random sharings of the check, plus $`\sum_u \delta^{u+1}R_u`$ over all random sharings $`R_u`$ of the program. Here $`\delta \in \mathbb{F}_{q^{16}}`$ is hashed from the digest and the last coin.

All 64 coordinates must fit degree $`D_0`$. Also, $`f(\rho)g(\rho) = H(\rho)`$ must hold in each slot apart.

The chances of an error surviving are at most these:

- a false relation survives the joining with chance $`n_s/q^{16}`$ in a slot;
- it survives a fold of $`K`$ chunks with chance $`2K/q^{16}`$;
- a false point of a random sharing survives the degree test with chance $`n_R/q^{16}`$, for $`n_R`$ sharings.

**Echoes.** The *digest* starts at $`\mathsf{rid}`$ and takes in every broadcast: each round's slots, each fold's slots, each coin's lists and the last opening's lists.

An *echo* is a MAC of 32 bytes from each helper to each other helper. It covers $`\mathsf{rid}`$, both names, the stage and the digest. A helper tests all $`M - 1`$ echoes before it goes on.

Echoes come at five points:

- after the last round;
- after the check's dealings are taken;
- after each fold's kept values;
- after the last coin;
- after the last opening.

So each coin and the last opening wait for an echo. A helper *passes* once it has tested every MAC of the last echo. Only then may its outputs be handed off.

An echo binds the digest of all the common data up to that point. Each helper tests the count and its own points, and these tests bind every opened list at that helper. So after the next echo, every honest point in that list is true, and the $`M - h \ge D_0 + 1`$ honest points fix each opened polynomial. Until the next echo the slots of shows bind nothing, and the check catches their errors.

Nothing else is authenticated. The coordinator may drop, split or change any message. Each change then meets one of three fates:

- a count, a fit, an own-point test or an echo refuses it;
- the check finds it;
- it only spoils the batch.

A batch that no honest helper passes may reveal its own values, since false or split slots change the public factors of later shows. No step uses the values of such a batch.

Only one batch has values that matter beyond it, and it reveals nothing even when it fails. That is key generation's batch of products, which reads $`\mathbf{s}_1`$ after $`\rho`$ and $`\mathbf{t}`$ have opened. Its shows are all kept, in one round, and no factor is drawn from a value opened in the batch. Its check opens only after echoes.

$`\mathbf{A}`$ is common to all honest helpers. Each has tested the MACs on $`\mathbf{t}`$, whose digest holds the lists of $`\rho`$. The tests of count and of own points add no byte.

### Hand-off

The coordinator names four things:

- groups of $`\kappa`$ attempts of a batch;
- $`T`$ holders $`S`$, with a fresh nonce of each;
- one of the key's levels $`\kappa'`$, at which the senders take their points;
- senders $`H'`$ with $`\lvert H' \rvert \gt D_0 + h + \kappa' - 1`$ and $`2\lvert H' \rvert \gt M + h`$.

Here $`M`$ is the count of the batch's helpers, which are all the helpers of the key. Every party refuses a level that the key does not hold. It also refuses $`H'`$ unless its members are distinct and lie among these helpers. $`\mathsf{lab}`$ hashes all four, the nonces included, with $`\mathsf{kid}`$, $`\mathsf{rid}`$ and $`\mathsf{pub}`$.

A sender $`a`$ that passed acts in this order:

1. it takes $`\mathsf{kid}`$ from the batch's own $`\mathsf{rid}`$;
2. it tests the rules on its own data and its own copy of $`\mathsf{pub}`$;
3. it refuses a group that it has marked spent;
4. it marks the groups spent before any byte leaves.

It then sends $`v(a) - \sum_{j \in S}\mathsf{PRF}(k_{aj}; a, j, \mathsf{lab}, v)`$ for each named group, which the index $`v`$ names too. It does so for each $`v`$ among these:

- $`\xi`$ and $`\mathbf{x}`$;
- $`E`$, five digits to an element;
- $`\mathbf{m}`$, two values to an element, as $`m_{2g} + 1024 m_{2g+1}`$;
- $`\tau_i = \langle K_i, V_0\rangle`$ for $`i \in S`$.

It also sends a MAC on $`\mathsf{lab}`$ for each $`j`$.

Signer $`j`$ hashes each nonce from its private seed, its number $`j`$ among the holders, a seed from the caller and its count of nonces. This input does not name the key. The count goes up by one with each nonce, and no nonce is given once the count has reached $`2^{64} - 1`$. The raised count is stored before the nonce leaves. A restart goes on from the last stored count, and a signer runs one process on a key at a time. So nonces stay new across a restart, even if the caller's seed repeats.

A nonce is *live* from its issue to its strike or its drop, in the process that gave it out. A restart holds no live nonce, no attempt and no key generation under way. At a helper, a restart also holds no batch, passed or under way, and no sender.

A signer may drop a live nonce, or an attempt at any stage, and then answers on it no more. A drop that reads no secret adds nothing to the game: an adversary can play it by never naming the dropped nonce or attempt again.

The signer tests the rules, the form of $`\mathsf{pub}`$, and that the nonce which the request names for it is live. It strikes that nonce at the first take that passes the rules and these tests. It strikes before any MAC is tested, whether the MACs then hold or not. It then tests the XOR of its MACs, drops void slots, and holds $`\sum_a L_{s,a}\mathsf{PRF}(k_{aj}; a, j, \mathsf{lab}, v)`$.

A party in both roles uses its private seed $`s_a`$ for $`k_{aa}`$, under a label other than that of signing.

### Signing

Each message carries a mask that sums to zero over $`S`$. The mask is keyed on $`d_1 = \mathsf{Hash}(\mathsf{lab}, \text{group}, \text{slot}, M')`$, where $`M'`$ is the formatted message itself, and on $`d_{r+1} = \mathsf{Hash}(d_r, \text{reply})`$. Each round is answered once. A reply is refused unless it has the count of its round and each value lies below $`q`$.
1. On a message and a set of signers that its caller approved, $`j`$ refuses with no change unless this set is the $`S`$ under which it took the attempt. It then removes the attempt from the fresh ones and sends $`[E]`$. The reply $`E^\ast`$ gives $`c^\ast`$ by the five low base-16 digits of each element; the lock covers the whole element.
2. It sends $`[\psi(c^\ast)], [\psi'(c^\ast)]`$.
3. On a reply of the right count and range, this round ends the attempt. If Test fails on $`V^\ast`$, it sends nothing. If Test passes, it puts $`g_j = \mathsf{PRF}(s_j; d_3, j) \in \mathbb{F}`$ for a private seed $`s_j`$ of its own, so that no fresh byte enters, and sends $`[\mathbf{m}] + G(d_3, j, g_j)`$ and, for each $`i`$, $`[\tau_i] + \langle\hat{c}^\ast, [\sigma_i]\rangle`$, plus $`g_j + \langle K_j, P(c^\ast) - V^\ast\rangle`$ at $`i = j`$.

The coordinator adds its shares, reads the seeds, and forms $`\mathbf{z}`$ and the hints.

### Key generation

Key generation runs on all parties. Each of its batches runs with $`\kappa = 1`$ on all helpers. A party runs at most one key generation on a task under its lasting key: before its first message leaves, its caller tests that the task is new under this key and notes it durably, in one step.

Its *committee* is made up of these:

- the ordered list of holders and the ordered list of helpers, each party named by its authentic key;
- $`T`$, $`h`$ and the $`\kappa`$ of signing;
- the levels and the setting.

A party refuses a committee in any of these cases:

- it breaks a bound at the head of this file;
- it has $`M \gt 128`$, or breaks $`1 \le T \le N \le 1{,}024`$;
- it has a level outside $`\kappa \le \kappa' \le M - 2h - \kappa + 1`$, for the $`\kappa`$ of signing;
- its two lists differ in setting A, or share a party in setting B.

A level above this bound leaves the hand-off no legal set of senders, since $`M`$ is then at most $`D_0 + h + \kappa' - 1`$. The bound also gives $`\kappa' \le M - 2h`$, so that the points of $`M - h`$ honest helpers fix a level.

Each party computes the run's *name* itself, as the hash of the task and of the committee that it was given. So two parties that compute the same name put each party at the same place. A party's own place is that of its own key, and it refuses lists that do not hold this key. Each input under a fresh seed names the party and the task, directly or through the run's name. A *run key* serves one key generation alone. The run's digest starts at its name and takes in each batch's digest and each opened list. The MACs on the points of $`\rho`$ serve as the echo of the test of form.

0. *Links.* Each party sends each other an ML-KEM-1024 encapsulation under the other's authentic key, which gives the pair keys. Each party also makes a fresh ML-KEM pair and sends its public key in the same pass, and then sends each other an encapsulation under the fresh key that it received, with a MAC under $`k_{ij}`$ on the run's name, the pair in its direction, both fresh keys as it holds them and the ciphertext. A party tests all these MACs, on the name that it computed, before it decapsulates, so it stops before it deals if an honest party of its lists was given another committee. The run key of a pair hashes the run's name, the pair and both fresh secrets, and each party erases its fresh decapsulation key, secrets and coins once its run keys are formed.
1. Each holder $`i`$ deals $`K_i`$, and each helper deals a blind (a uniform element of $`\mathbb{F}_{q^{16}}`$, as 16 values). Each is dealt at degree $`h`$ and at each level, on streams that hash a run key and the run's name.

   To deal a given value, the dealer draws the points of $`h`$ helpers from streams, and sends each other helper its point under a pad. A helper takes all points of every $`K_i`$ and every blind before the batch of this step begins. So it takes them before the echo that frees the coin of the test of form. Each value of each polynomial, at degree $`h`$ or at a level, has a place of its own in these streams and pads.

   Several values hash the party's lasting decapsulation seed beside its fresh seed: $`K_i`$, the blinds, the fresh decapsulation keys, the coins of ML-KEM and the private seed $`s_j`$. The coins hash the peer's key too. So a stuck or known random source gives none of them away. The coins also name the pair in its direction and which of its two encapsulations they serve. So a copied key does not draw two equal ciphertexts from an honest sender.

   A batch on run keys then runs, with the run's name in the place of $`\mathsf{kid}`$. It makes $`\mathbf{s}_1, \mathbf{s}_2`$ with FIPS 204's distribution and the 256 bits of $`\rho`$. It keeps 16 random sharings for a coin. After its last echo the coin opens, and an echo on the coin follows.

   Only then do the helpers open the coin's combination. Its weights are the powers $`\gamma, \gamma^2, \dots`$ of the coin $`\gamma`$, in one run over the values of all $`K_i`$, and 1 on each blind. The helpers open it in two kinds of opening:
   - one opening of all sharings of degree $`h`$ with the blinds;
   - one opening for each level, with the same weights, of the sharings at this level with the blinds at this level. These share their values with the other forms, and no other coefficient.

   Each opening holds exactly $`M`$ lists, and each helper tests its own. Each coordinate must fit the degree of its own opening: $`h`$, or $`\kappa' + h - 1`$ at level $`\kappa'`$. Each level must equal, at its slots, the value at 0 of the other form.
2. $`\rho`$ and then $`\mathbf{t}`$ open as points of all $`M`$ helpers. Each helper sends its list to each other with a MAC under the pair key on the run's name, the stage, the digest and the points. It tests its own list as it sent it, all $`M - 1`$ MACs and the fit of degree $`h`$.
3. A batch on run keys gives $`\sigma_i`$ at degree $`h`$ from the tested points of $`K_i`$ by kept products. $`\mathsf{kid}`$ hashes the run's name, the digest, the committee and the public key.
4. In setting A the points are the shares. In setting B each helper $`a`$ draws a mask $`\mu_a`$ for the holders on the run keys, one polynomial of degree $`T - 1`$ for each value of its points of $`\mathbf{s}_1`$ and of each $`\sigma_i`$, and forms these points less $`\mu_a(0)`$, and the points of $`\mu_a`$ under pads.
5. Each helper erases its fresh seed once it has drawn the nonces of both batches.

   Here it also erases its run keys and every secret value of the run, except the following:
   - in setting A, its share;
   - its level points, its pair keys and its private seed;
   - at a holder, $`K_i`$.

   Only then does it send its last message. This is the last echo: a MAC under the pair key on the run's name and $`\mathsf{kid}`$, to each other helper. In setting B it also sends its masked points and the points of $`\mu_a`$ to each holder. These go with a MAC under the pair key that covers the run's name, $`\mathsf{kid}`$, $`\rho`$, all of $`\mathbf{t}`$, its masked points and the points of $`\mu_a`$. Both kinds of last MAC also cover the image of the key ([the specification](../specs/gyre-helped.md), section 12), a public function of $`\rho`$ and $`\mathbf{t}`$, which changes no step of the proof.

   A holder of setting B forms $`\mathsf{kid}`$ from the digest that comes with $`\rho`$ and $`\mathbf{t}`$, and from its own name and committee. So no other run gives it this $`\mathsf{kid}`$. It takes all three only under these MACs, from all $`M`$ helpers, each tested on the name that the holder computed.

   A helper keeps its share once all $`M - 1`$ echoes hold. In setting B a holder interpolates over all $`M`$ helpers and accepts only on the MACs of all of them. Whether it accepts or refuses, it erases its run keys here, and its fresh seed no later.

   Each party keeps its committee, and $`\rho`$, $`\mathbf{t}`$ and $`\mathsf{kid}`$ as it tested them. A helper keeps them as it formed them in steps 2 and 3, once the last echo holds. A holder of setting B keeps them as these MACs cover them.

## 3. The game

The adversary has control of the network and the coordinator, corrupts adaptively and launches all runs concurrently. A party *falls* at the moment the adversary adaptively corrupts it. On a fall the adversary receives the party's memory, meaning its lasting state and its present state but no value it has erased (the class *memory* of [adaptive corruption](../security/adaptive.md)). A key *counts* from the moment an honest helper has sent its point of $`\rho`$ in the key generation that created it, and only if its committee keeps within its corruption bounds throughout the key's lifetime. Since no step ends a key, this lasts as long as any verifier accepts the key, and a read of a party's lasting seed, stored string or backup counts as a fall until then. Any listed key other than the lasting ML-KEM key of one of the game's machines (for instance one made by the adversary, a fresh key of some run or a key of a different design) is handled as a party corrupt from the outset. A message is *signed* under a key once a digest under that key's $`\mathsf{kid}`$ designates $`T`$ holders $`S`$, and every party of $`S`$ that is still honest has sent round 1 for the message on this digest. A win for the adversary is a valid signature, under a key that counts, on a message that is not signed under that key. $`H`$ and ExpandA can be arbitrary fixed functions, while $`\mathsf{PRF}`$, $`G`$ and $`\mathsf{Hash}`$ are random oracles with classical queries.

## 4. The theorem

**Theorem.** Let every seed that a caller draws for a key generation, a batch or a signer's nonce of an honest party be fresh and hidden: uniform, drawn independently of all else, and shown only by a fall while the party holds it. Let the lasting decapsulation seed of each honest party be uniform, be drawn independently of all else, and serve this design alone. Let no public key of ML-KEM-1024 come from more than 128 of the $`2^{256}`$ seeds $`d`$ of FIPS 203. For $`Q_s`$ attempts, $`Q_b`$ signing batches, $`Q_o`$ oracle calls (honest ones included, each test of a MAC among them), $`R_k`$ key generations (one for each name of a run that an honest party starts), $`N_p`$ parties (one for each lasting key that honest code has shown, on a list or not, and for each other key that stands on a list), $`n_{ct} = 2R_kN_p(N_p - 1)`$ places for honest encapsulations, and at most $`N_n`$ nonces drawn by each honest party,

```math
\mathsf{Adv} \le R_k\big[\mathsf{Adv}^{\mathsf{stock}} + 3Q_s\,\mathsf{Adv}^{\mathsf{mask}} + \varepsilon_s\big] + (Q_b + 3R_k)\,\varepsilon_c + \frac{Q_o + Q_sT}{q^{11}} + \frac{Q_o}{q^{16}} + n_{ct}\,\mathsf{Adv}^{\mathsf{KEM}} + \frac{4Q_o + n_{ct}^2}{2^{256}} + \frac{N_pN_n^2}{2^{257}} + \frac{Q_o^2}{2^{512}} + \varepsilon_{\mathrm{key}} .
```

The proof given in section 5 is on paper. Lean proves a bound of this form in both settings, from real links down to the stock signer, under static corruption with one committee and independent seeds.<sup>[Lean](#8-what-lean-covers)</sup> The case of step 8 in which a helper falls in key generation before it erases is proved in [a file of its own](gyre-helped-quantum.md#7-a-fall-inside-key-generation). The premise on seeds and the last term are from that file. The term $`\varepsilon_{\mathrm{key}} = ((N_p + N_r)^2/2 + n_{ct}N_r)2^{-249}`$, with $`N_r = R_kN_p`$, accounts for ML-KEM keys that are equal or met before they are shown. At 25 parties and one key generation its value is about $`2^{-234}`$. That file also proves that the bound holds when a fall shows the party's whole history, so that parties need not erase, and it lifts the theorem to quantum queries.

*stock* is, as in [Gyre's assumptions](gyre.md#1-assumptions), the unforgeability of the stock signer on drawn keys and nonces, with $`\mathbf{t}`$ given and one call per attempt. *mask* is decision MLWE at the masks' distribution, an assumption that follows by convolution from the key's instance. $`\varepsilon_s = Q_s(\mathbb{E}_\rho\min(1, \tfrac74\varepsilon(\mathbf{A})) + 2^{-299})`$ is the statistical term of [Gyre's proof](gyre.md#4-proof-of-theorem-1), and stays below $`Q_s2^{-298}`$ when $`\mathbf{A}`$ is uniform. $`\mathsf{Adv}^{\mathsf{KEM}}`$ is the IND-CCA advantage against ML-KEM-1024, including its failure rate and the chance that a ciphertext is delivered before it is made. With 1,024 parties and $`2^{64}`$ nonces each, the term for nonces is $`2^{-119}`$. At most $`2N_p(N_p - 1)`$ encapsulations occur in a key generation, one in each direction for the pair keys and one for the run keys.

$`\varepsilon_c = \sum_{j \le h}\binom{M}{j} n/q^{16}`$ bounds one check, where $`n`$ counts the batch's shows, its random sharings and $`2K`$ for each fold of $`K`$ chunks. Key generation has two batches and its test of form, whose combination counts $`3{,}124N`$ terms. The batch of products has $`2{,}816N`$ kept shows and as many random sharings, $`5{,}632N`$ together. Both numbers stay under $`2^{24}`$ for $`N \le 1{,}024`$.<sup>[computed](../code/calc/terms/gyre_helped.py)</sup> Summing over sets is necessary because parties may fall after a coin has opened, and each set of survivors defines its own polynomials ([tools](adaptive-tools.md)). Shows and random sharings together number at most $`2^{24}`$ in a batch, and no fold adds more than 32 to $`n`$. With these limits, $`\varepsilon_c \lt 2^{-217}`$ up to $`M = 128`$ when $`h \le 63`$, and $`2^{-229}`$ when $`h \le 42`$. A key has at most 128 helpers, since beyond that the sum grows quickly: $`\varepsilon_c`$ passes $`2^{-128}`$ near $`M = 217`$ at $`2^{24}`$ relations.<sup>[computed](../code/calc/gyre/helped_errors.py)</sup> A signing batch at $`\kappa \ge 2`$ has 136,408 shows and 134,872 random sharings for each group, which leaves room under the cap for 61 groups. Coins in $`\mathbb{F}_{q^8}`$ would leave $`2^{-33}`$ at the cap for $`h \le 63`$. The term $`Q_o/q^{16}`$ accounts for a call at a coin's input before the coin opens, since its $`\lceil 16/\kappa \rceil`$ sharings leave at least 16 unknown elements of $`\mathbb{F}_q`$ in that input.

**The count as a hardening.** Let the seeds that callers give for signers' nonces be known or repeat, while the callers' other seeds stay fresh and hidden. With the count kept as section 2 says, the bound then holds with $`R_kQ_o/2^{256}`$ added. The input of a nonce names the signer's number but not the key, and each key generation puts one holder at each number, so one call tests up to $`R_k`$ private seeds at once. For one key this term is $`Q_o/2^{256}`$, whatever the number of parties.

**The specification's inputs.** Three hashes of key generation in the specification depart from the rules that section 2 and step 1 read. The seed of a helper's nonce hashes its fresh seed and the batch's task of 32 bytes, and names no party, so one call tests up to $`MR_k`$ fresh seeds, with $`M`$ the most helpers of a run. The coins of an encapsulation name no run, so once a party has fallen, one call tests its seeds for coins of up to $`R_k`$ runs. A party's run key with itself hashes its lasting decapsulation seed with no fresh seed, and any later fall shows it. That key enters only the nonces of key generation, so a proof can hide their seeds first and form the key when the party falls. Two equal tasks also need a term, and so does the hash of a helper's nonce, which names no run: one call tests up to $`R_k`$ private seeds and $`R_k`$ seeds of nonces. A call has one label, so the largest count covers all of these. For these inputs, read $`(3 + MR_k)Q_o`$ for $`4Q_o`$, with $`M \ge 2`$.<sup>[proof](gyre-helped-quantum.md#2-the-theorems), Corollary 3</sup> We know no attack that gains from them.

## 5. Proof

1. *Links.* A pair key is *exposed* once an end is corrupted, a private seed once its party is corrupted, and a fresh seed once its party is corrupted while it holds it. A run key is exposed once an end is corrupted while it still holds the run key, its fresh secrets or coins, or the fresh seed they come from. So a run key that both ends have erased is never exposed. This carries Lemma N0 of [the tools](adaptive-tools.md#5-keys-that-are-hidden-until-a-holder-falls) to the class memory, by [Lemma 1 of a further file](adaptive-tools-active.md#1-exposure-by-what-a-leak-holds).

   Stop at any of these events: a collision of digests; a seed or nonce that repeats at one honest party (the caller's seed for a signer's nonce may repeat); two equal honest ciphertexts; a MAC that an honest party accepts under a key that is not exposed and that its peer did not make; a call of $`\mathsf{PRF}`$ or of a MAC by the adversary at a key that is not exposed, on an input that an end hashes under that key before it is exposed, earlier or later; or a call by anyone but its owner of any oracle on a private seed that is not exposed, that is, at an input that the owner hashes under that seed while it is honest, earlier or later.

   By Lemma N0 each honest encapsulation costs $`\mathsf{Adv}^{\mathsf{KEM}}`$. The coins of two honest encapsulations differ in the pair, the task or the encapsulation that they name, so equal ciphertexts cost $`n_{ct}^2/2^{256}`$ even under a copied key. The adversary can copy an honest ciphertext into another pair or run, where its receiver takes it again, so the solver for a ciphertext tests calls that name any pair and run in which an honest party holds its secret. A call that forms a pair key or a run key names one pair and one run, where each honest end makes one such input, from the secret of its own encapsulation and that of the ciphertext that it took. To equal that input the call must hold both secrets, so one test for each end is enough: on the first secret if it went under the peer's own key and was not exposed before the call, and else on the second. Each call thus meets at most two secrets, and the KEM secrets cost $`2Q_o/2^{256}`$ in all. An input that holds a party's lasting decapsulation seed also holds its fresh seed, so it is a table entry under that seed (tool N2), and the solver needs no decapsulation key for it. Calls at keys that are not exposed, and MACs that are guessed, cost $`2Q_o/2^{256}`$ more. Off a collision of digests, the run in an honest input fixes the key generation, and with the role and the pair it fixes one key at each end. So at most two keys stand at one address, also where the run is formed after the call ([Lemma 4 on late addresses](adaptive-late-committees.md#3-four-lemmas-on-names)). A call of the adversary tests these two, and an honest call tests the other end's key and, at a MAC, one guess.

   A call of $`\mathsf{PRF}`$ or of a MAC names the party and the run, so it tests one private seed. A call at the hash of signers' nonces names a holder's number but no run. Under fresh hidden seeds the caller's seed in it is a second hidden value of 256 bits, so the call equals one of at most $`N_pN_n`$ honest inputs with chance at most $`N_pN_n/2^{512} \lt 2^{-256}`$, within this term. Under seeds that are known or repeat, the call tests up to $`R_k`$ private seeds, since the honest parties that compute one name put one holder at each number; this gives the further term of section 4. Streams and MACs under keys that are not exposed are now fresh, and the fresh keys of key generation are those that their owners made.

   *One committee.* The adversary may give each party of a key generation another committee, as [the definitions](../specs/definitions.md) allow. A MAC of step 0 covers the run's name as its sender computed it, and the receiver tests it on the name that the receiver computed. So when an honest party forms its run keys, each party of its committee that is still honest holds the same name, and with it the same lists in the same order, $`T`$, $`h`$, $`\kappa`$, levels and setting. Honest parties that hold different names under one task share no run key, and $`R_k`$ counts their runs apart. The steps below read one committee for each run, with the bounds on corruption taken in it, since no other key counts. Its honest parties did not refuse it, so the points of $`M - h`$ honest helpers fix each list that is tested for its degree, the levels of degree $`\kappa' + h - 1`$ among them, and in setting A each party stands at one place as holder and as helper. An honest holder deals $`K_i`$ for the places at which the honest helpers take it. A holder of setting B takes the $`\mathsf{kid}`$ of its own run, since the MACs that carry $`\mathsf{kid}`$ cover the name that the holder computed.
2. *Batch.* If an honest helper passes, all honest helpers hold one digest, their points fit and all claims hold, but for $`\varepsilon_c`$ and $`Q_o/q^{16}`$: for each possible final set of honest helpers, errors stand before the coins, and each has its own monomial. They also run one number of groups: the length of each round is a fixed multiple of it and enters the digest, so equal digests at the first echo give equal numbers. In key generation the counts follow from the run's name. This reads the batch as section 2 gives it, with the forms of the character tests nonzero and exact on all inputs, as the test in the crate's [circuit.rs](../code/gyre-helped/src/circuit.rs) shows. Fix a view with its final corrupt set. Any $`h`$ points are independent of the slots, and each honest message is masked in all but the shown values. So each choice of slot values that keeps the shown values has equally many honest coins that give this view. The count is made view by view, so it covers adaptive corruption. A batch that no honest helper passes shows only its own values, which no step uses; key generation's batch of products shows nothing even then (section 2). With Lemma 1 the outputs may be drawn at the message.

   *The map for the check.* The check's last opening needs a map of its own, which section 7 uses too. Fix $`h`$ helpers $`C'`$ that include $`C`$. A move of one output of a dealing, by a polynomial of its form that vanishes on $`C'`$, is made by moves of the dealings of $`M - h`$ dealers outside $`C`$, with weights from the inverse of the Vandermonde map on them, which keep the other outputs. Each dealer's move changes only its streams and pads to helpers outside $`C`$. Where a dealer does not send under $`\mathsf{rid}`$, only the receiver reads its stream or pad, which takes the dealer's weighted move there. Each show of the program moves alike: a kept show's random sharing takes the slot moves and its cover the rest, and an opened show has no slot move when the points fit and the claims hold. A batch of kept shows alone needs no fit. So the first $`z`$ moves by a polynomial of degree $`D_0`$ that vanishes on $`C'`$, with the slot moves of $`\langle u, v\rangle`$.

   Through the folds the moves of $`u`$ and $`v`$ reach $`f`$ and $`g`$ at each node and each coin linearly, for any points. The sum of products of a kept value $`H(c)`$ then moves at each helper by a polynomial of degree at most $`M - 1`$ that vanishes on $`C'`$, and in slot $`s`$ by $`\sum_a L_{s,a}`$ times the move of $`\langle f_a(c), g_a(c)\rangle`$, with $`L_{s,a}`$ the weights of slot $`s`$ over all $`M`$ helpers. Its random sharing takes a move of degree $`D_0`$ with these slot moves that vanishes on $`C'`$, and its cover takes the rest. Kept values hide any points, so a coin that the coordinator splits changes nothing until the next echo, which then fails, and nothing more opens. After the echo before the last opening all coins are common. In the last fold the random chunk at node 0 on each side takes that side's move of the opened value divided by $`-\ell_0(\rho)`$, the Lagrange weight of node 0, which is not zero since $`\rho`$ is not a node. So $`f(\rho)`$ and $`g(\rho)`$ stay, and the degree test's mask takes the move of its sum. Each helper's product is a polynomial in the node, so by induction over the folds the slots of each claim's right side move as those of its left side do. At the end these do not move, and $`H(\rho)`$, which moves by a polynomial of degree $`D_0`$ that vanishes on $`C'`$, stays.
3. *Hand-off.* An honest signer takes a label only if each sender that is honest then has sent under it, after a pass and on the same $`\mathsf{pub}`$. The senders of two labels on one group lie among the $`M`$ helpers of the batch, so $`2\lvert H' \rvert \gt M + h`$ makes them share more than $`h`$ senders, one never corrupted, and honest signers take at most one. A signer strikes its nonce at the first take that passes the rules and the tests of section 2 (the form of $`\mathsf{pub}`$, and that the nonce is live), before any MAC is tested, and a restart holds no live nonce, so each nonce meets one set of MACs. The premise is that a signer's nonces are new. Fresh seeds give this within the terms of step 1. The count gives it under any seed from the caller, but for a collision of digests, since it is stored before the nonce leaves and never rolled back, and a signer runs one process on a key at a time. An honest signer's streams mask all honest messages.
4. *Masks.* An attempt is *settled* when all parties of $`S`$ that are still honest have sent round 1 on one digest. No sum opens before, single messages are uniform given their sum, and a party that is never corrupted answers each round once. So each round opens on one chain of replies.
5. *Locks.* Let $`V^\ast \ne V(c^\ast)`$ and let $`i \in S`$ be never corrupted. Here $`g_i = \mathsf{PRF}(s_i; d_3, i)`$, and $`d_3`$ differs between attempts, so until the adversary calls an oracle on $`s_i`$ (within the terms of step 1) each $`g_i`$ is uniform and fresh. Until it calls $`G`$ at $`g_i`$ of such an attempt, its view is independent of $`K_i`$, since each lock is masked by its own seed. A call hits with chance $`q^{-11}`$, so $`\mathbf{m}`$ stays hidden. A corrupt party's lock shows $`\langle K_{i'}, V(c^\ast)\rangle`$, which rounds 1 and 2 already gave.

   Errors on handed-off values, shares and $`\sigma_i`$, and a change of the points of an honest $`K_i`$ that helpers hold, are additive. Each is computable by the simulator with no key. A change $`\delta`$ of $`K_i`$ is alike on all forms, by the test of form, but for $`\varepsilon_c`$ and $`Q_o/q^{16}`$. The game then runs as with the key $`K_i + \delta`$, whose tags and $`\sigma_i`$ the helpers hold, apart from $`i`$'s own lock, which is short by $`\langle \delta, P(c^\ast) - V^\ast \rangle`$, a public value. In setting B a holder accepts only on the MACs of all $`M`$ helpers, so no honest helper's message of step 5 of key generation is replaced. In both settings a signer keeps $`\rho`$ and $`\mathbf{t}`$ as it tested them, so Test and $`P(c^\ast)`$ read the true $`\mathbf{t}`$.
6. *Attempts.* Number the keys by the time at which an honest helper first sends its point of $`\rho`$. A win is a win under key number $`r`$ for some $`r \le R_k`$. Steps 6 to 8 bound one such event while all other runs keep their real code, and the sum over $`r`$ gives the factor $`R_k`$. At settling, the simulator tosses the coin of Gyre's proof, asks the oracle at most once, and shows a fitting view with chance $`p'`$ and else a uniform failing view, where $`\lvert p' - p \rvert \le \tfrac74\varepsilon(\mathbf{A})`$. Let $`L`$ be the event that round 2 first opens on a false $`E^\ast`$, false high digits of an element included, which the signers do not read but the lock covers; on $`L`$ it answers uniformly. Change one attempt at a time, and let the *middle* game be the real attempt with uniform answers on $`L`$. Three solvers make their own key and plant $`\mathbf{b}`$. $`\mathcal{B}_1`$ and $`\mathcal{B}_2`$ show $`\mathbf{w}_1`$ from $`\mathbf{b}`$, output 0 off $`L`$, and answer on $`L`$ from $`\mathbf{b}`$ and the key, or uniformly. On a true sample $`\mathcal{B}_1 - \mathcal{B}_2`$ is the real game less the middle one, and on a uniform sample it is zero by Lemma 2. $`\mathcal{B}_0`$ shows the view from $`\mathbf{b}`$ if it fails, a fresh uniform failing view if it passes, and uniform answers on $`L`$. By Lemma 3 the middle game less the simulation is its signed advantage plus a term of at most $`\lvert p' - p \rvert`$, as in Gyre's hybrid.
7. *Late corruption.* The simulator runs batches and hand-offs honestly on its own values, with the key shares of step 8. On corrupting $`j`$ it hands these over with $`j`$'s private seed $`s_j`$, programs $`\mathsf{PRF}`$ at $`s_j`$ under the label of $`g_j`$ so that $`j`$'s past $`g_j`$ fit, and programs $`j`$'s masks with a party of $`S`$ that is still honest, so that past messages fit and each sum has its settled value.
8. *Key generation.* By step 2 the outputs may be redrawn, so $`\rho`$ and $`\mathbf{t}`$ open on polynomials through the challenger's values. A helper $`j`$ that is corrupted before it erases shows its run keys and the values of the run. The simulator runs real code on a key of its own and moves the streams of the circuit's batch when the first point of $`\rho`$ leaves. The products that this makes false are charged to the covers of one honest helper, and to another when that one is corrupted. $`K_i`$, the test of form and the batch of products run on real coins.<sup>[proof](gyre-helped-quantum.md#7-a-fall-inside-key-generation)</sup>

   The test of form is sound within the third $`\varepsilon_c`$ of key generation, and the blinds of a never-corrupted helper make its opened combinations independent of the $`K_i`$. A coin of that test that the coordinator splits among helpers that are never corrupted is refused before any combination opens: the digest of the echo on the coin holds the coin's lists, so by step 1 no honest helper goes on. A helper that holds another coin than those helpers fails the same echo and opens nothing while it is honest. So all honest points of the combinations open under one coin. A party that is corrupted after it erases shows a part of the same values, its share of the simulator's key among them. No step reads these shares but through sums that steps 5 and 6 name. The simulation reads no key, and its forgery wins *stock*. □

## 6. Variants

**Band opening.** [A further file](gyre-helped-variants.md#4-band-opening) proves this variant; its Lemma 5 covers the offsets $`o \in [-511, 512]`$ of this circuit and the three rows of widths.<sup>[proof](gyre-helped-variants.md#4-band-opening)</sup>

With the circuit of [band opening](band-opening.md), $`V_0`$ reads $`\xi + 8\mathbf{m}`$ and $`\mathbf{x} + 16\mathbf{m}'`$. Each slot has a fresh $`\alpha \in \mathbb{F}_{q^6}`$. The committee of key generation also names this form, one of the two fields for $`\alpha`$ in this paragraph, and the widths and cap of a row of [Table 1 there](band-opening.md#what-an-attempt-shows) that has a bound. A party refuses other values, and $`\mathsf{kid}`$ ties helpers and signers to these. The hand-off adds $`\alpha`$, the masks $`\nu_c`$ one by one, the products $`\alpha\nu_c`$, a veil $`\phi \in \mathbb{F}_{q^6}^2 = \mathbb{F}_{q^{12}}`$, and, for each signer, $`a_i`$ in the field of $`\phi`$ with $`a_i\phi`$.

At $`\kappa \ge 2`$, before the hand-off, $`\xi + 8\mathbf{m}`$ and $`\mathbf{x} + 16\mathbf{m}'`$ are kept at degree $`D_0`$ by one kept show each. An unkept mask has degree $`D_0 + \kappa - 1`$, and a tag on it would exceed the degree $`D_0 + h + \kappa' - 1`$ that the rule on $`H'`$ allows. Each $`\nu_c`$ is $`8\mathbf{m}`$ or $`16\mathbf{m}'`$ at the place $`c`$. At $`\kappa \ge 2`$ it is read off a kept value less $`\xi`$ or $`\mathbf{x}`$, at degree $`D_0`$, and each $`\alpha\nu_c`$ is handed off as an unreduced product, since its degree $`2D_0`$ stays within that bound for $`\kappa' \ge \kappa`$.

Round 3 opens the band's masks under the lock above, and its reply returns all seeds. A signer that finds its own $`g_j`$ and passes the band's test sends $`[\delta] - [\phi]`$ for $`\delta = \sum_c \chi_c \alpha(\nu_c - \nu^\ast_c)`$, with each $`\chi_c`$ in the field of $`\phi`$. The signer hashes each $`\chi_c`$ from the place $`c`$ and from $`d_4`$, the digest that has taken in the reply with $`\nu^\ast`$. Round 5 releases $`\mathbf{m}`$ under seeds locked by $`a_i\delta`$. The seed of signer $`j`$ is $`\mathsf{PRF}(s_j; d_5, j)`$ in the field of $`\phi`$, and $`G`$ reads $`d_5`$ there. A false $`\nu^\ast`$ passes with $`q^{-12}`$ per hash call or $`q^{-6}`$ per attempt.

In step 6, answers on $`L`$ are a function of the key and of $`(\xi + 8\mathbf{m}, \mathbf{w}_1, \mathbf{x} + 16\mathbf{m}')`$, which is statistically near uniform for any challenge. So $`3Q_s\mathsf{Adv}^{\mathsf{mask}}`$ gives way, in the bracket, to $`Q_oq^{-12}`$ and the mean over $`\rho`$ of $`Q_s(\varepsilon_{\mathrm{b}} + 2\varepsilon^0_{\mathrm{b}})(\mathbf{A})`$, with the distances of Lemma 5 of [the further file](gyre-helped-variants.md#4-band-opening). For a uniform $`\mathbf{A}`$ this mean is under $`2^{-134}`$ at $`2^{64}`$ attempts on masks of 15 and 12 bits.<sup>[computed](../code/calc/gyre/helped_band_distance.py)</sup> The bound gains $`Q_sq^{-6} + Q_o^2/2^{513}`$. The term $`Q_sq^{-6}`$ is $`2^{-74}`$ at $`2^{64}`$ attempts; $`\alpha \in \mathbb{F}_{q^9}`$ makes it $`2^{-143}`$ for 2 to 5% more bytes. If round 4 does not wait for $`g_j`$, false central $`\psi^\ast`$ and $`\psi'^\ast`$ empty the band and open all of $`\mathbf{m}`$: in the toy of [section 9](#9-inputs-of-the-forms-with-no-code), all masks of a refused attempt opened at full size in its one run, and none under the rule.<sup>[measured](../code/calc/variants/gyre_variants_inputs.py)</sup>

**One key for all signers.** Section 9 gives the steps of this variant, and Theorem 1 of [a further file](gyre-helped-variants.md#3-one-key-for-all-signers) its bound.<sup>[proof](gyre-helped-variants.md#3-one-key-for-all-signers)</sup> One $`K`$, known to nobody, is made by the helpers, tied across levels by the test of form and shared among holders with $`\sigma = K \ast \Sigma`$. Each attempt has a veil $`\phi \in \mathbb{F}`$ and, for each signer $`i`$, a one-time $`a_i \in \mathbb{F}`$ with the checked product $`a_i\phi`$. The helpers hand these off as shares, and nobody knows $`\phi`$ or $`a_i`$, signer $`i`$ included. On a pass, round 3 opens $`\langle K, V - V^\ast\rangle - \phi`$, and round 4 releases $`\mathbf{m}`$ under seeds locked by $`a_i`$ times the reply plus $`a_i\phi`$, which is $`a_i\langle K, V - V^\ast\rangle`$ on a true reply. The lock of a corrupt signer is zero or uniform, so the view reads $`K`$ by one yes or no per attempt, which adds $`2Q_sq^{-11}`$. A corrupt signer that knew its $`a_i`$ would read $`\langle K, V - V^\ast\rangle`$ on one false $`V^\ast`$. Since $`K`$ lasts, a false reply to round 3 would cancel the same change in a later attempt, and the masks of a rejected attempt would open. In the toy of section 9, with $`a_i`$ not under the streams of all of $`S`$, two attempts with one shift of the response opened the masks of a refused attempt at full size, in its one run, and none opened under the rule.<sup>[measured](../code/calc/variants/gyre_variants_inputs.py)</sup>

## 7. Reuse of nonces

This variant is for short masks only. An attempt whose $`\psi`$ never opens may give its nonce $`\xi`$, with $`l = \xi \bmod 8`$, to a later attempt, which draws new $`\mathbf{m}, \mathbf{m}', u`$ and $`R`$. Under band opening reuse gives the key. There the masks leave the nonce alone, so $`\mathbf{w}`$ repeats. Rule 1 needs the band's masks on $`\psi'`$ to open before $`\psi`$. They show $`\mathbf{w} - c'\mathbf{s}_2`$ at some tens of places, a later signature shows $`\mathbf{w} - c\mathbf{s}_2`$ in full, and the differences are exact linear equations in $`\mathbf{s}_2`$. About 30 to 60 such pairs give the key, by elimination on $`\mathbf{s}_1`$ through $`\mathbf{s}_2 = \mathbf{t} - \mathbf{A}\mathbf{s}_1`$: 32 at masks of 15 and 13 bits, 59 at 15 and 12. Few nonces that fail pass later, so these pairs took 640 to 1,920 attempts in all. A nonce that keeps failing needs no signature: 35 to 75 attempts on new messages give the key.<sup>[measured](../code/calc/security/attacks-gyre-helped-band-reuse.py)</sup> Two other moves, in a ring of degree 8, also give the key (Table E, part B).<sup>[measured](../code/calc/variants/gyre_variants_inputs.py)</sup>

*Rules.* These add to section 2.
1. Round 2 opens $`\psi'`$ first. A signer sends $`[\psi]`$ only if (T1) to (T3) pass on the reply.
2. A signer *closes* an attempt that it has taken and for which it has not sent $`[\psi]`$, and then sends nothing more for it. On closing it gives each helper a *vouch*: one MAC on the label, group and slot.
3. A helper keeps a *mark* for each nonce: the attempt ($`\mathsf{rid}`$, group, slot) that the nonce serves. The nonce is *free* at the helper once the helper has passed that batch, the slot is not void, and it holds vouches from all $`T`$ parties of the $`S`$ of one label on that group. It tests each vouch on the group and slot of the mark, and on a label that it recomputes from the $`\mathsf{rid}`$ of the mark, with $`\mathsf{kid}`$ and $`\mathsf{pub}`$ of that batch as it holds them. The label's other inputs (the groups, $`S`$ with its nonces, $`\kappa'`$ and $`H'`$) come with the vouches, and the helper refuses them unless $`S`$ is $`T`$ distinct holders of the key and the groups hold that of the mark. So the vouches of another batch free no nonce.
4. A task may name a *donor* for slot $`s`$ of a new group: an attempt of the same $`\mathsf{kid}`$ and helpers, at slot $`s`$. A helper refuses a task unless its donors are distinct, each stands at the slot that it serves, and each slot of a new group has one at most. $`\mathsf{rid}`$ covers the donors, their new groups and the number of groups, which the task fixes. (With unlike numbers under one $`\mathsf{rid}`$, one cover serves the show of rule 5 at some helpers and another show at the rest. At 61 against 60 groups that gave $`\xi - l`$ of the donor's other slot, and so $`\mathbf{s}_1`$, on the crate's engine with the circuit scaled to rings of degree 1 to 8, beside one corrupt helper of five and with two slots; at 41 against 40 it gave nothing.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/group_counts.rs)</sup>) A helper sends nothing under the task if some donor is named by none of its marks, or the nonce under a donor's mark is not free; so distinct donors bring distinct nonces. Otherwise, as one step with that test, it marks each such nonce with the task, so that no other task can enter it; once $`\mathsf{rid}`$ is fixed, the mark names the new attempt ($`\mathsf{rid}`$, group, slot). At full size, one donor for two groups gives the key, and so do donors left out of $`\mathsf{rid}`$, from one failed batch, and a mark made after the test in place of with it; none does under the rules.<sup>[measured](../code/calc/security/attacks-gyre-helped-reuse.py)</sup>
5. For each new group and each donor polynomial $`P`$ of $`\xi`$ or $`l`$, $`W_P`$ is the public polynomial of degree $`\kappa - 1`$ that is 1 on the slots that $`P`$ gives to this group and 0 on the others. The group keeps its $`\xi`$ and $`l`$ at degree $`D_0`$ by one kept show each, whose value is $`\sum_P W_P P`$ plus the circuit's fresh values on the other slots. Each $`W_P P`$ is a product with a public factor, and the check tests the show like any other. No other step reads an old point: $`\mathbf{y}_0`$, $`\mathbf{x}`$, $`D`$, $`E`$, the tags and the hand-off use the kept values.
6. A batch that a helper does not pass, and a void slot, end at that helper the nonces entered there.
7. The kept $`\xi`$ is handed off with its batch, to any $`S`$, under one whole tag. A signer that asks the others for their shares of its tag on a rejected attempt, to see a lie, spends that attempt's nonce; no step here does so.
8. Marks, vouches and old points live in the memory of the process that passed the batch, which also runs the later batches, and a restart ends all nonces under them. The test and the close of rule 2 are one step.

So $`\psi`$ opens at most once for each nonce. A pass needs the echo of all helpers, and each honest helper moves the mark from a free state, so the passing batches that enter a nonce are ordered. Each attempt but the last holds the vouch of a never-corrupted party of its $`S`$, who never sent $`[\psi]`$. Honest signers take at most one label on a group (step 3).

*Lemma 4 (entry).* Let $`C`$ be the final set of corrupt helpers, and $`P`$ an old polynomial of degree $`D_0`$ from a batch that an honest helper passed. Let $`J`$ be the slots of $`P`$ that helpers outside $`C`$ enter into later batches, with $`\lvert J \rvert \le \kappa - 1`$. The joint view of all later batches, passed or failed, with their hand-offs and signing, is independent of the other slots of $`P`$, given $`P`$ on $`C`$ and on $`J`$.

*Proof.* By step 2, $`P`$ fits degree $`D_0`$ outside $`C`$, but for $`\varepsilon_c`$. Fix $`h`$ helpers $`C'`$ that include $`C`$. The polynomials of degree at most $`D_0`$ that vanish on $`C'`$ and on $`J`$ form a space of dimension $`\kappa - \lvert J \rvert`$, which maps one to one onto the values at the other slots, and $`P`$ on $`C'`$ is independent of the slots (step 2). So it suffices to show that, for each such $`\Delta`$, replacing $`P`$ by $`P + \Delta`$ outside $`C`$ leaves every message unchanged, once a bijection changes some streams between helpers outside $`C`$, some covers, and some random sharings of the check. No changed value ever reaches a party in $`C`$, so late corruption is covered. By rule 5, an honest helper reads $`P`$ only in a batch whose task enters a slot of $`P`$: as $`W_P P`$ in a show, and in the check as the relation of that show. Fix such a batch with identifier $`\mathsf{rid}`$. Let $`X`$ be the helpers outside $`C`$ that send under it. By rule 4 all of $`X`$ take one $`W_P`$ for each group and one number of groups from the task, so each cover serves the same show at all of them.

(i) *Shows.* A helper $`a \in X`$ sends $`F(a) - Z(a)`$, less $`r(a)`$ too for a kept show. $`F`$ is its sum of products, $`Z`$ the show's cover, and $`P`$ enters $`F`$ only as $`a_0 W_P P`$ with $`a_0`$ public. So $`F`$ moves by $`a_0 W_P\Delta`$, which has degree at most $`D_0 + \kappa - 1 \le M - 1`$ and vanishes on $`C'`$ and on all $`\kappa`$ slots, and the cover takes this move by the map of step 2 of section 5: $`M - h`$ dealers outside $`C`$ move their dealings of it with weights that keep the other covers. Where such a dealer sends under $`\mathsf{rid}`$, its streams to helpers outside $`C`$ take its move. Where it does not, nobody but the receiver $`a`$ reads its stream to $`a`$ under $`\mathsf{rid}`$, and that stream, or pad, takes the dealer's weighted move at $`a`$. Each cover serves one show. The terms of $`F`$ without $`P`$, misfit dealt points among them, do not move.

(ii) *The check.* $`P`$ enters it only as a factor beside a public $`\gamma^{t+1}a_0W_P`$, so only one side of the folds moves, and the map of step 2 of section 5 applies with that side's random chunk alone. The first claim does not move, since $`W_P\Delta`$ vanishes on all $`\kappa`$ slots, and neither do the results of shows, the coins and the degree test, which read no point of $`P`$. So every message of the check stays.

(iii) *Hand-off and signing* read only kept values (rule 5).

Each batch has its own streams, covers and random sharings, so one $`\Delta`$ serves all of them at once. □

[A further file](gyre-helped-variants.md#5-reuse-of-nonces) proves the theorem for this form, with rules 1 to 8 and Tables A to D of section 9. Lemma 7 there handles a nonce that moves down a chain of entries, a case that Lemma 4 does not cover.<sup>[proof](gyre-helped-variants.md#5-reuse-of-nonces)</sup>

The theorem holds with reuse, with $`Q_s`$ counting the attempts on which a signer sends round 1 while it is honest, each entry of a nonce apart, and with $`\varepsilon_c`$ counting the shows of rule 5 among its relations.<sup>[proof](gyre-helped-variants.md#5-reuse-of-nonces), Theorem 3 there</sup>

## 8. What Lean covers

[The Lean development](../lean/GyreHelped/Main.lean) proves, in both settings, a bound of the theorem's form from real links down to the stock signer, under static corruption and for one committee. The bound holds against classical adversaries, for every $`H`$, ExpandA and KEM, and with up to 1,024 helpers and 1,024 holders. Under adaptive corruption the theorem remains a paper result. Lean does not cover adaptive corruption, erasure, copies and restarts, quantum queries, the variants of sections 6 and 7, [binary adders](../ideas/test-opened/gyre-helped-adders.md), split or refused committees, keys and seeds hashed from a lasting seed, seeds that are known or repeat, the step from FIPS 204's internal functions to the standard as written, or a count of the reductions' work. [A list](../lean/GyreHelped/TOPS.txt) summarises each top theorem and the main witnesses and controls in one sentence. Lean's name for a slot is *lane*.

The proof is built in layers, each row of the table taking as ideal what later rows build. The joined bound does not use `ahead'`, `lockSum'` or the hand-off facts other than `handoffOverlap'`, and its proof makes these steps on models built for that bound. Most of the bounds also come in a second form, marked by the suffix 65 (`linksUnforgeable65'`, for example), which puts each term of *mask* on ML-DSA-65's MLWE instance.

| Part of this file | Lean | What the row takes as given |
|-|-|-|
| the range test; the lift $`X`$ and the digit $`E`$ | `aheadRange'`, `aheadRounding'` | $`\mathsf{wrap}`$ and the borrow as comparisons |
| Lemma 1 | `ahead'` | one slot that is not void, honest helpers, and forms that never vanish; the masked openings of kept values are left out |
| Lemmas 2 and 3; each accepted attempt signs; a uniform view passes with chance at most 0.19; $`(\mathbf{m}, -\mathbf{m}')`$ is distributed as a fresh key plus an independent value | `uniformView'`, `oneLaw'`, `signs'`, `rare'`, `widens'` | ideal preprocessing |
| attempts that open on true values, at one term of *mask* and one call of *stock* each | `unforgeable'`, `asks'` | ideal preprocessing, with $`D`$ named by a forger that holds no share of the key |
| step 6: a false $`\mathbf{w}_1`$, at three terms | `onlineLies'`, `onlineUnforgeable'` | the same, and a rule of the game keeps $`\mathbf{m}`$ shut |
| steps 4 and 5: zero-sum masks and locks | `lockSum'`, `layerReduces'`, `layerUnforgeable'` | ideal key generation, preprocessing, hand-off, digests, zero-sum masks and seeds $`g_j`$; one key; calls of $`G`$ only after the corrupt holders and their $`K_i`$ are named |
| the algebra of packing, levels and the hand-off | `handoffPacked'`, `handoffLevelsAll'`, `handoffCorrect'`, `handoffPrivate'`, `handoffOverlap'` | ideal streams and true messages |
| steps 2, 3 and 8: dealing, circuit, check, hand-off and key generation | `engineCorrect'`, `engineOneLabel'`, `engineKeyOpened'`, `engineRealizes'`, `engineUnforgeable'` | ideal links, MACs and digests |
| step 1: keys from a KEM, streams, MACs, nonces and digests of 64 bytes | `linksLinked'`, `linksUnforgeable'` | the model below |
| the key that honest parties open, keep or store is the key that counts, and the bound holds under any key that they hold | `linksOneKey'`, `linksHeldUnforgeable'` | the same |
| approvals that name run, signers and message (level 4 at approval) | [`Approved.reduces'`, `Approved.unforgeable65'`](../lean/GyreHelped/Approved/Main.lean) | ideal links, MACs and digests; not joined to real links |
| from *stock* to FIPS 204's internal functions | [`Standard.onLinks`, `Standard.atApproval`](../lean/GyreHelped/Standard/Main.lean) | the premises of [Gyre's step](gyre.md#6-reduction-to-fips-204) on SHAKE and on the share of atypical keys; a solver of linear programs, not counted |
| each term on ML-DSA-65's instance equals a term of *mask* | [`Own.terms`, `Own.onLinks`](../lean/GyreHelped/Own/Main.lean) | nothing further |

**The joined bound.** It concerns a play with at most $`R_c`$ keys that count and $`n_a`$ attempts handed off under each, used or not. The bound on forging a new message is built like section 4's, with these changes.
- The bracket is summed over the $`R_c`$ keys, with $`n_a`$ where section 4 has $`Q_s`$. Advantages are signed, and the $`\mathcal{B}_2`$ term is subtracted.
- *stock* denotes ML-DSA-65 where $`\mathbf{t}`$ is given, where $`\rho`$, the key and the nonces are random draws and not derived from seeds, and where the signer aborts after $`L`$ passes, for any $`L \ge 6`$. `Standard.onLinks` swaps this term for a forger of FIPS 204's internal functions, in whose key only $`\mathbf{t}_1`$ appears and who makes $`2^{38}`$ more requests, and adds terms for derived keys and nonces and for the probes that find $`\mathbf{t}_0`$. When $`n_a = 2^{67}`$, this forger issues more requests than the $`2^{64}`$ at which ML-DSA is assessed, and a repeat of the signer's 32 random bytes costs $`2^{-122}`$ for each key. The term on $`\mathbf{A}`$ is the one from section 4, and the bound presumes that it is small for a fixed ExpandA.
- The locks contribute $`2Q_G/q^{11}`$ per key, where $`Q_G`$ is the number of calls of $`G`$ and of round 3. At $`Q_G = 2^{128}`$ this comes to about $`2^{-124}`$.
- The check adds $`(Q_b + 2R_k)(2^{24} + 256 + 3{,}124N)/q^{16}`$, where $`Q_b`$ and $`R_k`$ are counted at a single fixed honest helper, with no sum over sets of helpers. A further $`Q_c/q^{16}`$ comes from $`Q_c`$ calls of the coins' hash, including those made by honest helpers.
- From the links come $`n_{ct} = 2R_sN_p(N_p - 1)`$ terms of IND-CCA security and of failed decapsulation, together with $`(4Q_o + n_{ct}^2)/2^{256} + N_pN_n^2/2^{257} + Q_o^2/2^{512}`$. In these terms $`N_p`$ is the number of honest parties in the single committee, which is fixed before its lasting keys are drawn, and $`R_s`$ caps the key generations that start.

Each forger of the stock signer that the proof builds asks for at most $`n_a`$ signatures (`linksAsks'`), and the decapsulations of each KEM solver are counted (`linksDecapsulates'`), but the forgers' and solvers' work goes uncounted. For at most 128 helpers and 128 holders, $`2^{67}`$ attempts for each key, $`2^{128}`$ calls to each hash, $`2^{64}`$ batches under all keys and $`2^{20}`$ key generations, and with the term on $`\mathbf{A}`$ no larger than $`2^{-200}`$, the terms other than those for *stock*, *mask* and the KEM come to at most $`(R_c + 1)2^{-123} + N_n^2/2^{249}`$ ([`Links.Witness.total`](../lean/GyreHelped/Links/Witness/Total.lean)). $`N_n`$ counts every nonce that the coordinator asks of a party, used or not, for batches and hand-offs under all keys together, and the caps on attempts and batches do not bound it. The last term is $`2^{-121}`$ at $`2^{64}`$ nonces, and $`2^{-115}`$ at $`2^{67}`$, which one key reaches with one attempt in each hand-off.

**The solvers' work.** At these counts the terms of *mask* have content only at the masks' width. Under [the linear rule](../security/margins.md#the-method), for solvers that find a nonce by its index and a value of $`G`$ by its point, so that each does the work of the $`2^{128}`$ calls, the terms sum to $`2^{-73}`$ per key. On ML-DSA-65's instance, in the forms with the suffix 65, they pass 1 from roughly $`2^{117}`$ calls for one key, a count that halves with each doubling of the keys. As written, the solvers [search a list of the nonces handed off](../ideas/methods/formal-methods.md#uncounted-work-in-reductions) at each round and each new call of $`G`$. At 72 gates per step this search brings the sum at the masks' width to $`2^{-18}`$ per key and the term of *stock* to $`2^{-3}`$, and on ML-DSA-65's instance the sum passes 1 with no call of $`G`$.<sup>[estimated](../code/calc/security/gyre-helped-work.py)</sup>

Since the reductions of `engineUnforgeable'`, `linksUnforgeable'` and `linksHeldUnforgeable'` draw all their tables at the start, they cost more than breaking ML-DSA-65. On real links this always holds. On ideal links, at one gate for a bit against [a price of $`2^{204}`$](../security/margins.md#five-cost-models), it holds at least from seven helpers upward at $`2^{20}`$ processes, and at $`2^{64}`$ batches from three helpers on, that is, for every committee that bears a corrupt helper ([`whole_size`](../lean/GyreHelped/Engine/Witness/Draws.lean)).

Reductions that draw on demand reach the same bounds (`cellsUnforgeable'`, and `placesUnforgeable'` on real links, the latter also covering any key that an honest party holds). These draw a *cell* of the engine's table, one for each batch and each key generation, when they first read it. Private seeds are drawn in the same way, and the search covers only names of runs in use. No cell is read until an honest party has started its batch or run. With $`2^{64}`$ batches and $`2^{32}`$ key generations, fewer than $`2^{110}`$ field elements are filled at $`M = N = 25`$, and fewer than $`2^{117}`$ at 128. On real links a call of the adversary reads a single place of a stream, and the solvers draw a place the first time it is read: one for each such call, and fewer than $`2^{114}`$ for the parties of these batches at 25. When a call hands over a whole stream, as in `linksLazyUnforgeable'`, it draws $`2^{60}`$ values or more. Every place read is counted as a call. Of the entries still drawn as a whole, the largest is the masks of a hand-off, at $`3{,}764 + 11N`$ values. These give fewer than $`2^{140}`$ at $`2^{128}`$ calls with $`N = 25`$, and fewer than $`2^{142}`$ at 1,024. The counts take in every start, including refused ones, and nothing in the premises of the bounds caps them. Keys and encapsulations for the runs that may start are generated in advance.

**The model.**
- The model has static corruption and no erasures. This leaves step 7 and the falls of step 8 out of scope, and no claim mentions erased run keys.
- In none of these games is a party copied or restarted, and no signer drops a nonce or an attempt. KEM keys, encapsulation coins and private seeds are drawn independently, whereas section 2 hashes them from a lasting seed and a fresh one. That excludes the count as a hardening, along with seeds that are known or repeat.
- All key generations use a single committee with one set of corrupt parties, and the committee's bounds are assumed. These assumed bounds admit more than the design does: a level up to $`M - 2h`$, and $`2^{32}`$ products in a check, whereas the specification stops at $`2^{28}`$. Run names never collide, and honest parties hold one another's true lasting keys, which are used for this committee only. This is why *One committee* in step 1 is argued on paper. Because no nonces belong to the two batches of key generation, the adversary cannot split a list of nonces there, though in the design it can. In setting B a holder reads $`\mathsf{kid}`$ under the helpers' MACs, whereas in the design the holder forms it.
- For a signing batch the task is its number of groups. The specification instead makes the task 32 bytes and has the caller supply the number separately, in which case honest helpers may run different numbers under one $`\mathsf{rid}`$. Should that happen, their broadcasts differ in length, the first echo fails, and a signing batch holds no key and, without the reuse of section 7, no old nonce. The argument for this step is on paper.
- $`\mathsf{PRF}`$, $`G`$ and $`\mathsf{Hash}`$ are modelled as random oracles on typed inputs, with classical queries. The model leaves out encodings and the sampling of field elements from bytes.
- Lemma 1 applies to true roots named from the opened squares and cubes, which is how the design names its roots. It does not cover roots that also read range products, $`D`$ or earlier tests.
- Privacy of the engine is expressed through one-to-one maps of the helpers' random sharings and covers, as in step 2, which the joined bound uses. It is not given the form of a standalone privacy game.
- The engine evaluates section 1's circuit on a copy of the crate's table, and its proof shows that the forms are nonzero and exact. Values, shows and products come in the order the crate uses.

[A table of tests](../lean/GyreHelped/Engine/TESTS.md) matches each test of the engine to its step in the design and lists the smaller differences on ideal links. For [the game on real links](../lean/GyreHelped/Links/Statement/Real.lean) and [the link service](../lean/GyreHelped/Links/Statement/Service.lean), the differences are listed at the head of each file.

**The code.** A [refinement proof](../lean/ties/Refine/GyreHelped/Main.lean) brings the signing layer's bound, but not the engine's, down to the crate's signers, for one key and at most $`2^{32}`$ attempts. Within it, key generation, batches and hand-off are ideal. Digests, zero-sum masks and seeds are ideal as well, or else come from a single random function under uniform hidden keys, with further terms added. Separately, the refinement proof shows that a signer stores no name twice across restarts, assuming each restart continues from a count that does not lag and no two digests clash. No bound uses this result.

A [second refinement proof](../lean/ties/Refine/GyreHelpedBatch/Main/Game.lean "Refine.GyreHelpedBatch.Play.unforgeable") transfers the engine's bound on ideal links to the helpers, senders and signers of the crate, for under $`2^{32}`$ hand-offs. There, key generation is the model's; streams, MACs, digests, nonces and coins are ideal; and within a batch the honest helpers all run equally many groups.

In [a further form](../lean/ties/Refine/GyreHelpedBatch/Main/Oracle.lean) (`Hashed.unforgeable`), where the cap is absent, streams, MACs, digests, nonces and coins are all outputs of a single classical random function under uniform hidden keys, and this brings in four terms: a guessed key, a forged MAC, a digest or nonce that collides with another string, and a seed that turns up in a call of $`G`$. In that form key generation, its links and $`\mathsf{kid}`$ stay the model's ideal ones, so ML-KEM appears in none of the terms. The hidden keys are separate from those of key generation, and keys of pairs with a corrupt member are fixed before the function is drawn, while in the crate a corrupt party is free to search over its pair keys. The largest of the four terms is the key guess, $`2^{-96}`$ for $`2^{128}`$ calls and $`2^{32}`$ run names. With a single call handing over a stream of $`2^{30}`$ values, the simulator samples up to $`2^{163}`$ bits, around $`2^{35}`$ for each call, and the level at which the solvers' terms can be read drops by this factor. In that form a digest, a MAC and a stream at one input are independent values. [`Hashed.Raw.lifts`](../lean/ties/Refine/GyreHelpedBatch/Main/Raw.lean) reaches the same bound when they are read from one random block of bytes, as the crate reads cSHAKE256. A block of a stream is supposed to hold $`2^{30}`$ values, and at $`2^{128}`$ calls the simulator draws about $`2^{164}`$ more bits, which no claim accounts for.

For key generation and links in the crate, the refinement proceeds call by call and states no bound. [`Public.unforgeable`](../lean/ties/Refine/GyreHelpedBatch/Main/Public.lean) goes through the public call of round 1 with ideal values, at level 4 at approval. All other games of both refinement proofs send round 1 through a private call, which skips the test of the approved signer set. Both the public and the hashed bound reach down to the internal functions of FIPS 204 ([`toStandard`](../lean/ties/Refine/GyreHelpedBatch/Main/Standard.lean)), and the public bound and the bound on bytes also hold with each term at the masks' distribution ([`ownWidth`](../lean/ties/Refine/GyreHelpedBatch/Main/Own.lean)).

In both refinement proofs, the claim that the hashes implemented in the crate compute the oracles is conditional on no cSHAKE256 stream running out of values below $`q`$, since the sampling loop of the crate is unbounded ([premises](../lean/BOUNDS.md#s21), [loop](../lean/BOUNDS.md#s54)). Acting in the crate's place, the games of the second proof do not accept strings of $`2^{32}`$ bytes or more, $`2^{32}`$ or more live nonces or attempts (and, with ideal values, labels), $`2^{255}`$ or more helpers or nonces, and a signer's count that reaches $`2^{64} - 1`$ ([sizes](../lean/BOUNDS.md#s23), [refusals](../lean/BOUNDS.md#s95)). In each of these games, as in the code, SampleInBall reads 256 bytes and returns a lighter challenge if they run out ([games](../lean/BOUNDS.md#s3)). The bounds that reach FIPS 204 hold for a sampler that halts within 256 bytes ([challenge](../lean/BOUNDS.md#s4)).

**Witnesses and controls.** An unbounded forger wins each game up to the engine's with chance at least 98/100, so none of these games is empty ([signing](../lean/GyreHelped/Witness/Play.lean), [engine](../lean/GyreHelped/Engine/Witness/Relay/Wins.lean)). In the engine, a fixed coordinator, with any corrupt parties that the rules allow following the protocol, relays a key generation, a batch of one group, a hand-off at a level leaving a legal set of senders, and one attempt. It signs whenever no coin falls on a node and the attempt passes on the slots' unshared values. That happens with chance at least 1/21 if, for the fixed $`H`$ and ExpandA, $`c\mathbf{t}_0`$ is small on average and the term on $`\mathbf{A}`$ is at most $`2^{-100}`$, and with chance at least 1/20 averaged over a uniform table substituted for ExpandA. Both bounds hold at nine sizes from the cost tables, with $`h`$ helpers and $`T - 1`$ holders corrupt ([`signs_at_sizes`](../lean/GyreHelped/Engine/Witness/Sizes.lean)). The witness stays under the measured rate of about 0.18, which is not claimed.<sup>[computed](../code/calc/gyre/helped.py); [measured](../benchmarks/designs/gyre-helped.md#accept-t2-n3-f1-m3-h1-k1-groups32)</sup>

The engine's simulator wins the ideal signing layer as often as the attempt passes, minus $`2^{-299}`$, against a forger that relays one attempt and, if its signature verifies, uses unbounded search to find one on some other message. A simulator that never answers one kind of move, that answers $`G`$ from a uniform function read by no other answer, or that, under a hash that copies its input, does not plant the key wins with chance at most $`2^{-256}`$. Many tests of section 2 come with a control exhibiting what passes or opens once the test is deleted. The controls do not get as far as the key, some tests have none, and no control has a simulator whose replies to starts, hand-offs, takes or rounds are non-empty but wrong.

The witnesses on real links involve no corrupt party, and a witness that includes corrupt parties is open. A win is shown only to have a positive chance, along the path on which all keys, MACs and digests are zero. A fixed relay signs on every table of KEM seeds and oracle answers on which the two ends of each pair hash one key, no coin falls on a node and the attempt passes on unshared values. Unless the KEM always fails, it signs with a positive chance under each key. In the tables shown to pass, $`\mathbf{y}_0 = \mathbf{m}`$, making $`\mathbf{z} = c\mathbf{s}_1`$ and $`\mathbf{w}_1 = 0`$. The size of this chance is not claimed, nor is any lower bound on the chance of signing or of winning. In the games of the second refinement proof a signer of the crate answers all three rounds on made-up claims ([`played_three`](../lean/ties/Refine/GyreHelpedBatch/Witness/PlayThree.lean)). They include no run that reaches a signature and no control in which the step to one random function fails.

## 9. Inputs of the forms with no code

Several levels (section 2) and three forms in this file have no code: band opening and one key for all signers (section 6), and reuse (section 7). Tables A to D list their inputs, in the sense of [tables of inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets). *The base* is section 2 at one level with [the specification](../specs/gyre-helped.md), and each of its tests stays unless a row replaces it. The *form* of a key is one of four words: short, band, one key and reuse. Several levels go with each form, and no two forms combine. A host with several keys takes key, role and number of a task, request or attempt from its caller or from the state that the message picks. Under band opening $`e_\alpha \in \lbrace 6, 9 \rbrace`$ is the degree of the field of $`\alpha`$, and $`\mathbb{K} = \mathbb{F}_q[Z]/(Z^{2e_\alpha} - 7)`$ is the field of $`\phi`$, with $`\alpha`$ on the even powers of $`Z`$. With one key $`\mathbb{K} = \mathbb{F}`$. The sum that opens before the last round of these two forms is $`\zeta \in \mathbb{K}`$. The last column names [one-line changes](../code/gyre-helped/tests/mutants.tsv) to the code of the base that drop the test at one level and that its tests refuse.

**Table A.** Keys, the store and a user. A refusal ends the key generation. A refused load or report changes nothing, and nobody but the party writes its store, as in the base.

| Step | What comes in | Read as | Source and test | Code |
|-|-|-|-|-|
| start | committee | trusted; tested | from the caller; it also names the form, one level or more in rising order, each within the bound of section 2, and under band opening $`e_\alpha`$, and the widths and the cap on the band of one of the first three rows of [Table 1 there](band-opening.md#what-an-attempt-shows); the run's name and $`\mathsf{kid}`$ hash all of these | run-committee, level-bound |
| | task, seeds, links | as the base | | link-mac |
| deal | none | formed | each $`K_i`$ and each blind on one polynomial of degree $`h`$ and one for each level, all with the same value; each stream and each pad names its polynomial by a number: 0 for degree $`h`$, and $`\kappa'`$ for a level; each value has a place of its own (step 1) | |
| | with one key | formed | no holder deals; each of the $`M`$ helpers draws a part as a holder draws $`K_i`$, deals it in the same way and erases it in step 5; $`K`$ is the sum of all $`M`$ parts | |
| take | padded points | free | 3,124 values for a key or part and 16 for a blind, on each polynomial; all before the batch of step 1 | |
| batches of steps 1 and 3 | all fields | as the base | they run their own programs in each form, with no donor and no mark | |
| test of form | coin, echo on the coin | as the base | | |
| | weights | formed | for the coin $`\gamma`$, value $`t`$ of $`K_i`$, both counted from 0, takes $`\gamma^{3124i + t + 1}`$, value $`t`$ of $`K`$ takes $`\gamma^{t + 1}`$, and each blind takes 1; the same on all polynomials | |
| | lists | tested | one opening for degree $`h`$ and one for each level; each has $`M`$ lists with its own as sent, fits the degree of this level, and equals the first at 0 in each slot of this level; all enter the run's digest | form-own, level-degree, level-lanes |
| $`\rho`$, $`\mathbf{t}`$, products, last message | all fields | as the base | with one key $`\sigma = K \ast \Sigma`$ is the one product, and $`K`$ goes to the holders as $`\sigma`$ does: as the points of degree $`h`$ in setting A, and under a mask of its own and the same MAC in setting B | seal-mac, kid-mac, hand-mac |
| store, report | guard | trusted; as the base | it stores the string, loads it back, and then reports key, shape and parties | |
| load | guard, role, number, $`\mathsf{kid}`$; the stored string | trusted; as the base | the shape also holds the form, its values and the levels; a helper's string holds its points at each level, and with one key a holder's holds its shares of $`\sigma`$ and $`K`$ | stored-seal, pin-shape |
| | program, steps of signing, widths, cap, fields, levels | formed | from the shape; a key takes no step of another form | |
| restart | count of nonces; tasks that were used | as the base | it holds no batch, passed or not, no live nonce, attempt, mark, vouch or old point, and no step forms them again | |
| a user | reports | as the base | the shape, with form, values and levels, is that of its own record | |
| | test signatures | trusted; as the base | the user runs the coordinator of these tests itself, or trusts its verdicts, on links to the signers that nobody else can change; under band opening step 5 of the circuit there, on the masks that round 3 opens, stands for Test | |

**Table B.** A batch, as a helper sees it. Each task starts a new batch on fresh draws. A helper takes each step once and stops at its first refusal. With reuse, the process that holds the marks runs all later batches of the key, each on a state of its own. A refusal at the task changes nothing, and a later one before the pass erases the marks of the nonces that the task entered.

| Step | What comes in | Read as | Source and test | Code |
|-|-|-|-|-|
| task | task, seed, number of groups | as the base | the caller's | batch-task |
| | donors | picked | none but with reuse; each is named with a new group of this task and a slot; it is the attempt that one of its marks under this $`\mathsf{kid}`$ and number names, is free, stands at this slot and comes once; a slot takes one at most; this act moves the marks to the task and takes the donors' old points into the state of this batch | |
| name | nonces | as the base | | own-nonce |
| | $`\mathsf{rid}`$ | formed | with reuse it also hashes the number of groups and each donor with its group; the marks then name the new attempts, as not free | rid-kid, rid-nonces |
| dealings | padded points | as the base | the counts follow from the form, its values, the number of groups, the donors and $`T`$; for each group new random sharings give $`\alpha`$ (band), and $`\phi`$ and $`a_1, \dots, a_T`$ (band, one key), each on all coordinates of its field; all stand in the degree test, and each serves once | degree-test, one-mask |
| rounds | slots | as the base | | round-digest |
| | program under band opening | formed | steps 1 and 2 of [the circuit there](band-opening.md#the-circuit), with the rounding and the offset $`o`$ of section 1; at $`\kappa \ge 2`$ it keeps $`\xi`$, $`R`$, $`\mathbf{y}`$, $`\xi + 8\mathbf{m}`$ and $`\mathbf{x} + 16\mathbf{m}'`$ | |
| | program with one key | formed | section 1, and kept shows of each $`a_i\phi`$ | |
| | program with reuse | formed | round 5, at $`\kappa = 1`$ too, keeps $`\xi`$ and $`l`$ by rule 5, and at $`\kappa \ge 2`$ also $`\mathbf{m}`$ in place of $`\mathbf{y}_0 - \mathbf{m}`$; $`\mathbf{y}_0 = (\xi - l)/8 - Y_0`$ on the kept values; $`W_P`$ from the donors of this group that lie in $`P`$; in these two shows the fresh $`\xi`$ and $`l`$ take the weight 0 on slots with a donor, and $`R`$, $`\mathbf{m}`$, $`\mathbf{m}'`$ and $`u`$ are new in each slot; a group with a donor in each slot draws no candidates for $`\xi`$ | |
| check | echoes, coins, lists | as the base | each show of the form's program is a relation | echo-first, last-product |
| pass | last echo | as the base | with reuse it keeps $`\mathsf{pub}`$ and its points of the kept $`\xi`$ and $`l`$ while a mark names the batch, gives each new nonce a mark, as not free, and erases the mark of each void slot | echo-last, outputs-early |

**Table C.** The hand-off. A refusal changes nothing, but for the strike of a nonce, as in the base.

| Step | What comes in | Read as | Source and test | Code |
|-|-|-|-|-|
| sender, signer | groups, $`S`$ with its nonces, $`H'`$ | as the base; tested | $`S`$ in rising order | groups-distinct, signer-count, signers-distinct, senders-majority |
| | level | picked | one of the levels of its key; the rule on $`\lvert H' \rvert`$ reads this level | level |
| | $`\mathsf{lab}`$ | formed | it hashes the whole request, the level among it | |
| sender | batch; groups | as the base | passed in this process; not spent, and marked before a byte leaves | sender-kid, group-spent |
| | values | formed | tags from its points at the named level; each stream names label, group, output and place, and each value goes under the streams of all of $`S`$ | |
| | under band opening | formed | $`\xi + 8\mathbf{m}`$ and $`\mathbf{x} + 16\mathbf{m}'`$ for $`\xi`$ and $`\mathbf{x}`$, in the tags too; $`E`$; each $`\nu_c`$ in an element of its own, in place of $`\mathbf{m}`$; $`\alpha`$, $`\alpha\nu_c`$, $`\phi`$, $`a_i`$ and $`a_i\phi`$, with the products unreduced and $`i`$ the place in $`S`$ | |
| | with one key | formed | one tag $`\tau = \langle K, V_0\rangle`$; $`\phi`$, $`a_i`$ and the kept $`a_i\phi`$, with $`i`$ the place in $`S`$ | |
| | with reuse | formed | the kept $`\xi`$ and, at $`\kappa \ge 2`$, the kept $`\mathbf{m}`$; neither $`l`$ nor an old point | |
| give a nonce; take | seed; own nonce, $`\mathsf{rid}`$, $`\mathsf{pub}`$, MAC | as the base | it forms its shares of the values that a sender of this form sends, from the same streams | nonce-live, nonce-struck, take-mac, label-shown |

**Table D.** Signing, and the life of a nonce. Each reply gives the next digest $`d_r`$, and each message goes under the mask over $`S`$ on this digest. A request on an attempt that is not approved or not at this round changes nothing, as in the base. Nor does a reply of another count or range, or a refusal at a close or at a helper. Any other refusal ends the attempt, with no vouch.

| Step | What comes in | Read as | Source and test | Code |
|-|-|-|-|-|
| each round | attempt | picked | taken, and its last round is the one before in the order of its form | stage |
| | reply | tested | the count that the signer forms, and each value in $`[0, q)`$ | value-range |
| rounds 1, 2 | $`M'`$ and the approved set of signers; $`E^\ast`$ | as the base | with reuse round 2 sends $`[\psi']`$ only | approval, set-test, chain-message, chain-reply |
| *Band:* round 3 | $`\psi^\ast`$, $`\psi'^\ast`$ | free; tested | the band that it forms keeps the cap; it sends $`[\nu_c]`$ on the band only, under $`G(d_3, j, g_j)`$, and the locks of the base | lock-value, lock-seed |
| | $`o`$, $`\mathbf{w}_1`$, $`c\mathbf{t}_0`$, band | formed | $`o`$ from $`\mathsf{pub}`$ by step 3 of section 1; the band by step 4 of the circuit of band opening, with the widths of the key | |
| round 4 | seeds | tested; free | $`T`$ elements of $`\mathbb{F}`$; its own is $`g_j`$ | |
| | $`\nu^\ast`$ | tested | one value for each place of its band; step 5 of that circuit passes on $`\psi^\ast`$ and $`\psi'^\ast`$ of round 3 less $`\nu^\ast`$ | |
| | $`\chi_c`$, $`\delta`$ | formed | one $`\chi_c \in \mathbb{K}`$ for each place $`c`$ of the band, hashed under a label of its own from $`d_4`$ and the number of the place, below 2,816; the sum runs over all these places; it sends $`[\delta] - [\phi]`$ | |
| round 5 | $`\zeta^\ast`$ | free | one element of $`\mathbb{K}`$; it sends $`[\nu_c]`$ on the 1,280 places of $`\psi`$ under $`G(d_5, j, g'_j)`$, and $`[a_i]\zeta^\ast + [a_i\phi]`$ for each $`i \in S`$, plus $`g'_j = \mathsf{PRF}(s_j; d_5, j) \in \mathbb{K}`$ at $`i = j`$ | |
| *One key:* round 3 | $`\psi^\ast`$, $`\psi'^\ast`$ | tested | Test; it sends $`[\tau] + \langle\hat{c}^\ast, [\sigma]\rangle + \langle[K], P(c^\ast) - V^\ast\rangle - [\phi]`$ and nothing else | signer-test |
| round 4 | $`\zeta^\ast`$ | free | as round 5 above, with $`[\mathbf{m}]`$ and $`d_4`$ | |
| *Reuse:* second half of round 2 | $`\psi'^\ast`$ | tested | (T1) to (T3); it sends $`[\psi]`$ under the next digest, or closes by the row *close*, with its test | |
| round 3 | $`\psi^\ast`$ | tested | (T4); $`V^\ast`$ holds the $`\psi'^\ast`$ of the step before; $`g_j`$, $`G`$ and the masks read the fourth digest; this round erases the attempt, as the base does | |
| close | attempt | picked | with reuse only; taken, and $`[\psi]`$ not sent; this act erases it and gives the vouches, each on label, group and slot | |
| free, at a helper | attempt | picked | one that a mark names, of a batch that it passed | |
| | groups, $`S`$, nonces, level, $`H'`$ | tested; free | $`S`$ is $`T`$ distinct holders of the key, and the groups hold that of the mark; the rest enters the label only | |
| | label; vouches | formed; tested | from $`\mathsf{kid}`$, $`\mathsf{rid}`$ and $`\mathsf{pub}`$ of the mark's batch; MACs of all $`T`$ of $`S`$ on this label, group and slot, at its own place in setting A under its private seed | |
| drop | a nonce or an attempt | as the base | it gives no vouch | close-none |
| | at a helper, a batch or a mark | picked | by a choice that reads no secret; it ends the nonces under it | |
| coordinator | committee, $`\mathsf{kid}`$, shape, $`\rho`$, $`\mathbf{t}`$, task; $`M'`$ | trusted | its own record; its caller | |
| | all messages | free | it holds no key; it relays key generations, batches and hand-offs as in the base, names donors and levels, asks for closes, runs Algorithm 8 of the base in the steps of the form, forms the band and the $`\chi_c`$, adds its own shares in each sum and lock, and keeps each request for the vouches | void-lane |
| | $`\mathbf{z}`$ and hints | tested | Verify on $`M'`$ under this public key; under band opening $`\mathbf{z} = \lfloor((\psi - \nu) \bmod q)/8\rfloor - Y_0`$ | |
| a verifier | key; message, signature | trusted; tested | from a user's record; Verify of FIPS 204 | |

**Free and picked fields.** Padded points of keys, parts and blinds are errors that stand before the coin of the test of form. A false point or slot at one level must pass the opening of this level, so the error of section 4 holds with no sum over levels, and step 5 reads one change of $`K_i`$ on all polynomials. Each polynomial takes $`h`$ points from places of its own, so $`h`$ points of each are independent of its value. With one key this hides the part of a helper that is never corrupted, and so $`K`$. The request stands in the label, so the honest senders of a label that an honest signer takes read one level, and $`H'`$ is larger than the degree of each product that they send. With one $`\kappa`$ for a key the least level admits each $`H'`$ that a higher one admits.

After a pass $`\alpha`$, $`\phi`$ and the $`a_i`$ are slots of sharings that fit, so they are uniform and serve one attempt, and false points or shares shift $`\zeta`$ and the locks by known values. Under band opening a false $`\psi^\ast`$ or $`\psi'^\ast`$ leaves $`g_j`$ hidden, so the masks stay shut and round 4 refuses. The seeds of other signers only enter $`d_4`$. A last lock opens only if $`\zeta^\ast + \phi = 0`$, and each round answers once, so $`\alpha`$, $`\phi`$ and $`a_i`$ meet one reply each. Beside the vouches, all fields but $`S`$ and the groups only enter a label, and an honest member of $`S`$ vouches only on a label that it took. A refusal that changes nothing reads public values, the party's own marks or a MAC, and $`Q_o`$ counts each try.

**What dropped rules give away.** [A toy](../code/calc/variants/gyre_variants_inputs.py) plays the moves of Table E. Links, the key with its products and shares, the coin of the test of form, bits and trits, the digit $`E`$ and the check of a batch are ideal in it, and it has no guard, stored string or record of used tasks, so it leaves out the tests on these. Each of its 79 plays also runs under all rules and fails there. A lie on opened squares is played as a slot that is told as void, whose values are then known.

**Table E.** Moves of a lying coordinator beside one corrupt helper and one corrupt holder, among three to seven helpers. Some have no corrupt party or a corrupt helper only, one has two corrupt parties among eight, and one adds a second key whose holders are all corrupt. Each works with the rule of its row dropped. *Masks open* means that $`\mathbf{m}`$ opened on an attempt at full size whose true values fail the test, from which [the page](../ideas/test-opened/gyre-helped.md#conditional-release-of-the-mask) and [band opening](band-opening.md#what-an-engine-must-do) show the way to the key; for masks that Test guards, [a long play](../code/experiments/attacks-gyre-helped/variants/fresh-lock-seed-long.toml) follows it to the key. The other moves run in a ring of degree 8 with the same modulus and rounding, but for those on a row with a bound, the first power of the coin, test signatures, a new $`R`$, the field of $`a_i`$ and the formed $`o`$. In that ring $`\mathbf{s}_1`$ has eight values and a lock gives eleven equations; at full size the move on the test of each level gave the key from 117 locks.<sup>[measured](../code/calc/variants/gyre_variants_inputs.py)</sup>

| Table | Rule that is dropped | What follows |
|-|-|-|
| A | each level within its bound; one opening for each level; the test of each level; its own degree; each of its slots; a power of its own for each $`K_i`$ | the key |
| | the level in streams; in pads; 0 as the name of degree $`h`$ | an honest $`K_i`$ |
| | powers from the first | five equations on $`\mathbf{s}_1`$ |
| | the rule on test signatures; step 5 in place of Test | a key with a false share is not failed in 16 attempts; a true key is failed |
| | the form with its values, in the run's name and in $`\mathsf{kid}`$ (together; the move gives helpers masks of 15 bits and holders a band for 14); the steps of the key's own form; parts of all helpers | masks open |
| | a row with a bound; the form at a user | a refused attempt shows $`\xi + 8c\mathbf{s}_1`$; a key of other widths is taken |
| | a restart ends batches; it forms no marks again (here from a clone taken at *free* that misses the move of a mark) | the key |
| B | under band opening no donors, no marks and no close (together; the signers close after round 1, $`\mathbf{w}_1`$ and $`o`$ of later entries fix $`\mathbf{x} - u`$ at a place where it lies near 0, and the band shows $`c\mathbf{s}_2`$ there); these three and an unsent $`[\psi]`$ at a close (the move reads $`\psi`$ on the band) | the key |
| | a donor of this key, free, at its slot, once; the move of a mark; donors in $`\mathsf{rid}`$; a new mark is not free; a failed batch ends its nonces; $`W_P`$ for each group | the key |
| | one donor for a slot; weight 0 on its fresh $`\xi`$ and $`l`$ | a batch passes with $`l \ne \xi \bmod 8`$ |
| | a new $`R`$ in a slot with a donor | $`\mathbf{s}_2`$ |
| | the veil; a new one for each group; an $`a_i`$ for each signer (each in both forms); $`a_i`$ in the degree test (band) | masks open |
| | $`a_i`$ on the whole field (both forms) | the honest seed is one of $`q`$ values |
| | kept masks under band opening; later batches in the process that holds the marks | an honest run does not sign; an honest entry does not run |
| C | a level of the key; the size at this level; the level in the label; unspent groups; group, or output, in streams; the kept $`\xi`$ | the key |
| | $`a_i`$ under the streams of all of $`S`$ (one key) | masks open |
| D | the range of a reply | $`\mathbf{m}`$ opens on a false $`\mathbf{w}_1`$ |
| | one answer: round 4 or 5 of band opening, round 3 or 4 with one key | masks open |
| | the formed $`o`$ | a valid signature leaves on an attempt that the test on the true $`o`$ refuses |
| | the own seed; the band's test; $`\chi`$ from $`d_4`$; the place in it; all places in $`\delta`$; the seed on $`d_5`$ | masks open |
| | Test with one key; (T1) to (T3) with reuse; (T4) with reuse; $`\psi'^\ast`$ from the step before | masks open |
| | one answer in round 2 with reuse; the order, $`\psi'^\ast`$ from the step before and the erasure of an attempt in round 3 (all three together); one answer in the second half of round 2 and no close after $`[\psi]`$ (together); no close after $`[\psi]`$; $`T`$ holders in $`S`$; distinct ones; the label from the mark; vouches of all; group, or slot, in a vouch | the key |

Without the rule on the field of $`\chi`$, weights in $`\mathbb{F}_q`$ make $`\delta = 0`$ for a false $`\nu^\ast`$ with chance $`1/q`$ at each hash call, so an attack needs about $`q \approx 2^{23}`$ calls; the toy does not play it.

## 10. Blank keys, test signatures and records

This section proves that three sets of rules in [the specification](../specs/gyre-helped.md#12-limits) keep the theorem and do what they are for. The proofs are on paper.

**Blank keys.** By [section 8 of the specification](../specs/gyre-helped.md#8-key-generation), a party refuses an authentic or fresh ML-KEM key whose vector $`\hat{\mathbf{t}}`$ holds an aligned block of 32 zero coefficients, and a user refuses such a key in its own record of the lists. The game counts as corrupt from the start any listed key under which others can read (section 3). A refusal depends on public bytes. The probability that key generation outputs a key with an aligned block of 32 zero coefficients is below $`2^{-369}`$, well under the failure rate that $`\mathsf{Adv}^{\mathsf{KEM}}`$ accounts for. Hence no term changes. The refinement proofs treat encapsulation as an arbitrary function that may refuse.

**Test signatures.** Because [the reading of this design](levels.md#helped-gyre) treats a test as a command to sign $`M'`$, the theorem holds with a test's attempts counted in $`Q_s`$, its batches in $`Q_b`$ and its nonces in $`N_n`$. $`M'`$ fixes mode and context, since it starts with the byte 0 or 1, the length of the context, which has at most 255 bytes, and the context. In pure mode it also fixes the message. By [the specification](../specs/gyre-helped.md#keys-that-do-not-sign), each caller forms the $`M'`$ of a test itself, in pure mode under the context gyre-helped/test, and approves no other message as a test, and no application signs or accepts under this context or on raw bytes. It follows that no $`M'`$ of an application is signed through a test. The proof makes no use of the user's word, the single approval per number, the cap or the report. Their only role is to limit work. None of them needs a persistent record.

**Lemma R.** Take the places and the rules W1 to W3 of the specification. (a) After any cuts and losses, a loaded count does not lag, and a loaded list holds each task used in its epoch. (b) Across epochs a signer's count never goes back or repeats, and the theorem, the count as a hardening and the theorems of the files on [quantum queries](gyre-helped-quantum.md) and [resets](gyre-helped-resets.md) hold with the calls under *record* and *epoch* counted in $`Q_o`$. (c) Off a collision of digests, a note that passes W3 names the committee of the operator's record.

*Proof.* (a) Within an epoch each valid copy is at least as new as all that has left: a value leaves only after both places hold it, and under the lock each later write holds a loaded valid value or more. A torn or damaged copy fails its MAC but for $`2^{-256}`$ a load. The second place serves progress alone: one cut or one loss since the last whole change leaves a valid copy, and two may stop the role. Without the lock, two batches note their tasks over one another, or both pass the test on one task.

(b) The raise makes all older copies invalid, among them those of an image, of a place that comes back and of a process that still runs. Without the test of the epoch at a load, a run of W2 that is cut after the bytes are put back, or an old list that is longer than the new one, restarts on a stale record. Counts stay inside their epoch and each epoch starts once, so a signer's nonces stay new under any seeds, off a collision of digests. An epoch holds $`2^{48} - 1`$ nonces. A task of a batch may come again in a later epoch. For signing batches the proofs read only that a helper's nonce is new (step 1, the halt *Again* of the quantum file, and (C1) and Theorem 3 of the file on resets), and with it $`\mathsf{rid}`$, since a helper joins only a list that holds its own nonce. A fresh hidden seed XOR a pad that is independent of it is again fresh and hidden, so the premise on seeds and all terms stay. The guards are independent of all else, and a reduction draws them. Under a source that repeats or is picked, where no bound is claimed, the task is new within an epoch, and across epochs two inputs agree only if two seeds differ by the hidden difference of two pads. This has chance at most $`N_b^2/2^{257}`$ for a helper with $`N_b`$ nonces, and $`Q_o/2^{256}`$ for a guess of a guard. An open hash of epoch and seed to 32 bytes would let picked seeds collide in $`2^{128}`$ calls. Key generation keeps new tasks under each key that starts a run, a party joins only a list that holds its own key, and a key unlike all earlier ones gives new names of runs, off a collision. Such a key counts in $`N_p`$ and is drawn and made authentic like the first.

(c) The string comes from the party's own key generation, by its MAC under the guard, and that run formed $`\mathsf{kid}`$ from its own name. The test is a further honest call with this value, so off a collision both inputs agree, whatever digest was given: $`\mathsf{kid}`$ fixes the name, the name fixes task, shape, setting and digest of parties, and keys of one length fix the list. This is form (a) of [Lemma 7.1 on second committees](second-committees-rime-nunatak.md#7-where-the-name-in-an-approval-comes-from). The digest is a function of the name and of bytes that the coordinator sent, so the note shows nothing. □

Section 2 uses the check of [Goyal and Song, 2020](https://eprint.iacr.org/2020/134). As there (sections 2.3 and 3.3), the Vandermonde map on dealings and the masked product that opens through one party come from [Damgård and Nielsen, 2007](../references.md#dn07). The hybrid of step 6 and the statistical term are borrowed from [Gyre's proof](gyre.md#4-proof-of-theorem-1), and the variant of section 6 and the band's circuit are those of [band opening](band-opening.md).
