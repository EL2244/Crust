# Helped Gyre: specification

Here we specify the messages and tests of Helped Gyre. Working on packed shares, helpers prepare [attempts](../terms.md#attempt) at a stock ML-DSA-65 signature, meaning one that the unmodified FIPS 204 verifier accepts. After testing the attempts, the helpers pass them to $`T`$ signers, who need two rounds to reject an attempt and three to sign. If attempts are handled one at a time, a signature needs 12.1 rounds on average.<sup>[computed](../code/calc/gyre/helped.py)</sup> For the construction, see [the page](../ideas/test-opened/gyre-helped.md). The protocol and its reduction are stated in [the proof file](../proofs/gyre-helped.md); the reference implementation is at [code/gyre-helped](../code/gyre-helped).

## 1. Parameters

The ML-DSA-65 symbols keep their FIPS 204 meanings: $`q = 8{,}380{,}417`$, $`(k, \ell) = (6, 5)`$, $`\eta = 4`$, $`\tau = 49`$, $`\beta = 196`$, $`\gamma_1 = 2^{19}`$, $`\gamma_2 = (q-1)/32`$, $`d = 13`$, $`\omega = 55`$. The protocol adds the parameters in the table below.

| Symbol | Meaning | Values |
|-|-|-|
| $`M`$, $`h`$ | helpers, and how many of them may be corrupt | $`2D_0 + 1 \le M \le 128`$, $`M \ge 2`$ |
| $`\kappa`$ | lanes, i.e. how many attempts are packed into a sharing | $`1 \le \kappa \le h + 1`$ |
| $`D_0`$ | degree of a sharing | $`h + \kappa - 1`$ |
| $`T`$, $`N`$ | signers of a message, holders of the key | $`1 \le T \le N \le 1{,}024`$ |
| $`\mathbb{F}_{q^{11}}`$ | the field for the locks | $`\mathbb{F}_q[Z]/(Z^{11} - 2)`$ |
| $`\mathbb{F}_{q^{16}}`$ | the field for the check's coins | $`\mathbb{F}_q[Z]/(Z^{16} - 5)`$ |

In setting A the holders double as the helpers, with $`T \ge 2`$, $`M = N \ge 2T - 1`$ and $`h = T - 1`$. In setting B the helpers are parties other than the holders, and $`h \lt M/2`$. A helper and a holder on one machine count against both bounds, $`h`$ and $`T - 1`$. Where roles overlap in this way, the bound on such co-located parties is $`\min(h, T - 1)`$. At 3 of 3 with $`h = 1`$, two such co-located pairs give the key.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/helpers_beyond_bound.rs)</sup> For each field, the tail is the smallest value that makes its polynomial irreducible: 2 is not an 11th power modulo $`q`$, and 5 is not a square.

## 2. Packed sharings

Helpers are numbered from 0, and helper $`j`$ has the place $`x_j = j + 1`$. Key generation places all parties in one joint numbering, and its hashes are computed on these numbers: helper $`j`$ is party $`j`$, and holder $`i`$ is party $`i`$ in setting A and party $`M + i`$ in setting B. In sharings among the holders, holder $`i`$ (numbered from 0) has the place $`i + 1`$. The remaining hashes are computed on either a helper's number $`j`$ or a holder's number $`i`$, depending on the role. Lane $`s`$, for $`s \lt \kappa`$, has the place $`-s`$. A *sharing* of degree $`D`$ is the list of values $`p(x_j)`$ of some polynomial $`p`$ of degree at most $`D`$, and its lanes are the values $`p(-s)`$. The value $`p(x_j)`$ held by helper $`j`$ is its *point*.

- $`\mathsf{Lanes}(v_0, \dots, v_{M-1})`$ interpolates the polynomial of degree $`M - 1`$ through all the points and evaluates it at each lane.
- $`\mathsf{At}_j(\ell_0, \dots, \ell_{\kappa-1})`$ is helper $`j`$'s point on the polynomial of degree $`\kappa - 1`$ that passes through the lanes. With this map, a value that is public in every lane is brought to helper $`j`$'s point.
- $`\mathsf{Fits}(v, D)`$ asserts that some polynomial of degree at most $`D`$ passes through all $`M`$ points. Equivalently, the polynomial through the first $`D + 1`$ points passes through the rest as well.

A *cover* is a sharing of degree $`M - 1`$ all of whose lanes are zero.

## 3. Hashes and streams

All hashes are cSHAKE256 from NIST SP 800-185 with an empty function name. The customization string is the label, which has the form gyre-helped/purpose, and each input is absorbed as encode_string: its length in bits, left-encoded, followed by its bytes. The labels thereby separate the domains of all these functions from each other and from FIPS 204's H, which is SHAKE256 itself. A *digest* is an output of 64 bytes. A *short* hash has 32 bytes and acts as a key, a MAC, a seed, coins, the task of a batch or the mark of the image in a stored key. A *stream* squeezes field elements from the hash: every three bytes, least first and without the top bit of the last, become a 23-bit candidate, and a candidate $`\ge q`$ is rejected and another is squeezed. In hash inputs, a number is encoded on four bytes (the count of nonces on eight) and a field element on three, least significant byte first. Requests, and broadcasts that a digest absorbs exactly as they arrived, are hashed in their wire form (section 11). The lists that key generation opens under seals, and the replies that the signing chain absorbs, are hashed element by element at three bytes each. Pair keys $`k_{ij} = k_{ji}`$ have 32 bytes. The entry $`k_{ii}`$ of a party is its *private seed*, and it is the key for a pair in which one party plays both roles, for example sender and signer.

| Label | Inputs | Output |
|-|-|-|
| nonce | the helper's key with itself (its private seed, or in key generation its run key with itself), its number, the caller's seed, the task | a helper's nonce (a digest) |
| batch | kid, the task, all nonces in order, concatenated into one input | rid, the name of the batch |
| deal | $`k_{ij}`$, rid, an input of two bytes (phase: 1 program, 2 check; use: 0 random, 1 cover or 2 pad), dealer, receiver | a stream of points or pads |
| common | the latest digest, a broadcast | the next digest of common data |
| echo | $`k_{ij}`$, rid, sender, receiver, stage, digest | a MAC of 32 bytes |
| coin | digest, index (0 for the first coin and $`1 + f`$ for the coin of fold $`f`$, folds being numbered from 0), the opened lanes ordered by sharing, as one input | a coin in $`\mathbb{F}_{q^{16}}`$ |
| degree | digest, the last coin | the coin of the degree test |
| label | kid, rid, the request, the public part | the label of the hand-off |
| hand-off | $`k_{aj}`$, sender, signer, label, group | a stream of masks |
| mac | $`k_{aj}`$, sender, signer, label | a MAC from a sender to a signer |
| signer-nonce | the signer's private seed, its number, the caller's seed, the count of nonces it has issued | a signer's nonce (a digest) |
| attempt, reply | label, group, lane, $`M'`$; the chain so far, the reply | the chain $`d_1, d_2, d_3`$ |
| pad | $`k_{jj'}`$, the lower and the higher number, the chain | the pads for a round |
| draw | the signer's private seed, $`d_3`$, the signer | $`g_j`$ |
| lock | $`d_3`$, the signer, $`g_j`$ | $`G(d_3, j, g_j)`$ |
| parties | all authentic keys in order, as one input | a digest |
| keygen | the task, the shape ($`N`$, $`T`$, $`M`$, $`h`$, $`\kappa`$, $`\kappa'`$ and a byte equal to 1 for setting A), the digest of the parties | the name of the run |
| private, values, link-seeds | the fresh seed, the lasting decapsulation seed, the name | the private seed; a stream of $`K_i`$ followed by the blind; 64 bytes of fresh KEM seed and 32 bytes of seed for coins |
| link-coins | the seed for coins, the lasting seed, the peer's key, the pass (one byte, 0 or 1), the peer | the coins for an encapsulation |
| pair, run | the name, the lower and the higher number, the secret sent by the lower party, the secret sent by the higher one | a pair key; a run key |
| run-self | the name, the lasting seed | a party's run key with itself |
| link | $`k_{ij}`$, the name, sender, receiver, the fresh keys of the sender and the receiver, the ciphertext | a MAC |
| forms | a run key, the name, the use (one byte: 0 share, 1 level, 2 pad, 3 mask, 4 pad on a mask), dealer, receiver | a stream of points or pads |
| keygen-batch, nonce-seed | the name and one of the words `circuit` and `products`; the fresh seed and that task | the task of a batch; the seed of its nonce |
| keygen-common | the latest digest, the bytes absorbed | the next digest of the run |
| form-coin | the digest of the run, the opened lanes, as one input | the coin of the test of form |
| seal | $`k_{ij}`$, the name, sender, receiver, the stage (0 for $`\rho`$, 1 for $`\mathbf{t}`$, 2 for kid, 3 for a hand-off to a holder, 4 for the coin), the run's digest (or kid, at stages 2 and 3), the points (at stage 2 the image, and at stage 3 the image, $`\rho`$, $`\mathbf{t}`$, the masked points and the sent points of the mask, as one input) | a MAC |
| kid | the name, the run's digest, the shape, the public key | kid |
| image | the image of the key (section 12), as one input | 32 bytes, which a stored key holds before its MAC |
| stored | the guard, every byte of a stored key except the final 32 (as one input) | those final 32 bytes (a MAC) |
| record | a guard, then each field of a record (section 12) | a MAC, formed by the caller |
| epoch | the guard, kid, the helper's number, the epoch | 32 bytes, which the caller XORs into the seed of a batch |

## 4. Dealing

Each helper deals random sharings of degree $`D_0`$ and covers, and collects its points from all dealings; a Vandermonde matrix then maps $`M`$ dealings to $`M - h`$ outputs, and these outputs are uniform for any values that the corrupt dealers sent.

**Algorithm 1 (dealer $`i`$, random sharing).**
1. For each of the $`D_0 + 1`$ helpers $`j = i + 1, \dots, i + D_0 + 1`$ (modulo $`M`$), set the point of $`j`$ to the next value of the stream (deal, $`k_{ij}`$, random use).
2. Interpolate, and evaluate the polynomial at all helpers outside this set, including $`i`$.
3. To each of these helpers $`j \ne i`$, send the sum of its point and the next value of the stream (deal, $`k_{ij}`$, pad use).

**Algorithm 2 (dealer $`i`$, cover).**
1. For each helper $`j`$ not among $`i, i + 1, \dots, i + \kappa - 1`$, let the point of $`j`$ be the next value of the stream (deal, $`k_{ij}`$, cover use).
2. Solve for the $`\kappa`$ points of $`i, i + 1, \dots, i + \kappa - 1`$ so that every lane is zero.
3. Send helpers $`i + 1, \dots, i + \kappa - 1`$ their points under pads, as above.

A receiver steps through each stream in the same order and strips off each pad. To obtain $`R`$ random outputs, each helper deals $`\lceil R/(M - h) \rceil`$ sharings; for $`o \lt M - h`$, output $`o`$ of dealing $`u`$ equals $`\sum_i (i + 1)^o\, p_{i,u}`$. Covers are extracted in the same way. A dealer deals its random sharings before its covers, and of each kind only as many outputs as are wanted are formed, dealing by dealing and by rising $`o`$. Each output is used at most once, as one fresh value, mask, chunk, cover or coin, in the order of use, except that all fresh values of the program come before the masks of its kept shows. The batch check (section 6) verifies the degree of every random output. A cover needs no test: a cover with a nonzero lane amounts to an error in a show, and the check catches that error.

## 5. A batch

In a batch, every helper runs a *program* on its points, communicating through one untrusted coordinator. The program fixes in advance how many fresh random sharings it uses and how many shows of each kind it makes.

A *show* is a sum of products $`\sum_t a_t b_t + c`$, evaluated at the helper's point, in which the degree of $`c`$ is at most $`D_0`$. Helper $`j`$ subtracts from its value either a fresh cover (an *opened* show) or a cover and a fresh random sharing $`r`$ (a *kept* show), and sends the difference. The coordinator reads the lanes of each show with $`\mathsf{Lanes}`$ and sends them to every helper. For an opened show, the lanes are public. From a kept show, helper $`j`$ is left with the point $`r(x_j) + \mathsf{At}_j(\text{lanes})`$, a sharing of degree $`D_0`$ that carries the lanes of the show.

**Algorithm 3 (a batch, as a helper sees it).** Each step lists the coordinator's message first and the reply after it.
1. The task. The caller names the task too, and the two must agree. The caller also gives the number of groups, which rid does not hash: callers give one number for a task, and helpers with unlike numbers fail the first echo. Reply: a nonce.
2. All nonces; its own must stand at its place. Put rid, which is also the first digest. Reply: its dealings for the program (random sharings for the fresh values and the kept shows, covers for all shows), one list for each other helper.
3. The dealings for the helper. Perform the extraction. Then, in each round of the program: reply with the masked values of that round's shows; the following message brings their lanes, which become inputs to the digest and to the program.
4. When the program asks for no more shows: reply with an echo (a MAC on the digest for each other helper) and the dealings of the check. On the echo, test every MAC and take the check's dealings, then reply with a second echo. No coin opens before every helper has taken them, so no corrupt dealer can choose its last values after seeing some honest points of a coin. Without this second echo, at 3 of 5, two corrupt helpers and the coordinator chose 6 or more of the 16 values of the first coin, though no false show passed. The coordinator can do this because dealt points carry no MAC, so it can move a routed value.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/late_dealer.rs)</sup>
5. The remainder of the check of section 6: steps 2 to 5 of Algorithm 4. Step 1 of Algorithm 4 is step 4 here, and its step 5 is the last echo. A helper *passes* once it has verified every MAC of the last echo, and its outputs may be handed off only after that.

A message is refused unless its lengths are exactly as expected, each of its values is less than $`q`$ and each padding bit is zero, so that every list can be encoded in only one way. A helper replies to each round of a batch, from the task through the last echo of the check, once each and in order; it stops at its first refusal; it runs every round with the $`M`$, $`h`$ and $`\kappa`$ of its key (using one lane during key generation); and it refuses, without changing its state, any message that arrives after its end. A batch is limited to $`2^{24}`$ shows and random sharings (fresh values and the masks of kept shows), the number for which the error of the check is stated, and to $`2^{28}`$ products. Every reply except the empty one at a pass starts with a byte that tells the coordinator which action to take: 1 to forward the nonces, 2 to route a list and 32 bytes to each helper, 3 to read lanes, 4 to forward all lists. The 32 bytes are the MAC of an echo. In step 2, and at a helper's own place, these bytes are zero and are not read. A reply with byte 2 and a broadcast of all lists (in key generation also that of the opened lists) hold the count $`M`$ in four bytes, least byte first, before their $`M`$ lists, and a broadcast of lanes is one list, show by show.

## 6. The batch check

The check verifies every show: in each lane, the show's value must be $`\sum_t a_t b_t + c`$, where the factors are points of sharings of degree $`D_0`$ or of public values. A coin $`\gamma`$ merges all $`n`$ relations, lane by lane, into one inner product:

```math
\sum_{t} \gamma^{t+1} \Big( \sum_{i \in t} a_i b_i + c_t - r_t \Big) = 0 \quad\text{in each lane,}
```

with $`r_t`$ the show's result. Define $`u_i = \gamma^{t+1} a_i`$, $`v_i = b_i`$ and $`z = \sum_t \gamma^{t+1}(r_t - c_t)`$; the claim is then $`\langle u, v \rangle = z`$ in each lane. Each helper holds its points of $`u`$, $`v`$ and $`z`$.

A *fold* with $`K`$ chunks breaks $`u`$ and $`v`$ into $`K`$ chunks of length $`\lceil n' / K \rceil`$, where $`n'`$ is the current length of $`u`$ (at the first fold, the number of products; entry $`p`$ of chunk $`c`$ is entry $`pK + c - 1`$, or zero if there is no such entry). It interpolates the polynomials $`f`$ and $`g`$ of degree $`K - 1`$ through the chunks at the nodes $`1, \dots, K`$, and it shows $`H(c) = \langle f(c), g(c) \rangle`$ at the nodes $`c \in \lbrace 1, \dots, 2K - 1 \rbrace \setminus \lbrace K \rbrace`$, each by kept shows of its 16 coordinates, node by node in rising order. Each helper puts $`H(K) = z - \sum_{1 \le c \lt K} H(c)`$ on its points, and a coin $`\rho`$ then turns the claim into $`\langle f(\rho), g(\rho) \rangle = H(\rho)`$, where $`H`$ is interpolated through all $`2K - 1`$ nodes. The last fold attaches a random chunk at node 0 to each side, first one for $`u`$ and then one for $`v`$, both taken before the masks of its shows. Each is an element of $`\mathbb{F}_{q^{16}}`$ assembled from 16 random sharings of the check's dealing, so that neither side opens unmasked. This fold leaves one pair and shows $`H`$ at $`\lbrace 0, \dots, 2K \rbrace \setminus \lbrace K \rbrace`$. The sum for $`H(K)`$ still omits node 0, which is not part of the claim.

**Algorithm 4 (the check).**
1. Echo: all MACs on the digest must verify. Extract the check's dealings, and when that is done, echo again.
2. Open the first coin: every helper sends its points of $`\lceil 16/\kappa \rceil`$ unused random sharings of the check's dealing, and the coordinator sends all points to all. A helper refuses unless its own points stand as it sent them. Each sharing must fit degree $`D_0`$, and their lanes, with the digest, give $`\gamma`$. The next echo shows that all honest helpers saw one broadcast, so every honest point in it is true, and the $`M - h \ge D_0 + 1`$ honest points fix each polynomial. Without the test of its own points, a coordinator alone could replace an opening by points that fit, zeros for example. Zeros at the last opening give the key from one attempt, while zeros at a coin are taken and the check still refuses. Without the last echo, lists bent for each helper give the key as well.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/false_bits.rs)</sup>
3. For each fold: show $`H`$, then echo, then open the fold's coin $`\rho`$ as in step 2. A coin that equals a node is refused. After the coin of the last fold, echo once more before the last opening. Without this echo, a coordinator could give each helper a list of its own for that coin, through the helper's true points, and each helper would open $`f`$, $`g`$ and $`H`$ at a point of its own. In that way, one corrupt helper at 2 of 2 takes $`16\min(M - h - 1, K)`$ equations on $`\mathbf{s}_1`$ in key generation's batch of products, for a last fold of $`K`$ entries: 80 at 7 helpers and 256 at 82.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/split_coins.rs)</sup>
4. Open $`f(\rho)`$, $`g(\rho)`$ and $`H(\rho)`$ of the last fold, and a test of degree, subject to the same test of each helper's own points. The test of degree is $`\sum_u \delta^{u+1} R_u`$ over all random outputs $`R_u`$ of the program's dealing, with $`\delta`$ drawn from the degree stream, plus a random mask in $`\mathbb{F}_{q^{16}}`$ built from 16 random sharings of the check's dealing. All 64 coordinates must fit degree $`D_0`$, and $`f(\rho) g(\rho) = H(\rho)`$ is required in each lane.
5. The last echo.

Each broadcast of the check is added to the digest as soon as its tests pass. These broadcasts are the lanes of each fold, the lists of each coin and the lists of the last opening. A coin is drawn from the digest updated with its own lists, and $`\delta`$ from the digest updated with the lists of the last coin.

A helper verifies all $`M - 1`$ MACs of each echo on its own digest before sending anything more. Each echo's MAC is bound to its stage, so that no echo can substitute for another. The stage is 0 for the first echo, $`2^{32} - 3`$ after the check's dealings, $`1 + f`$ after fold $`f`$, $`2^{32} - 2`$ after the last coin, and $`2^{32} - 1`$ for the last.

Folds have 16 chunks until no more than 16 entries are left, and one last fold then runs over the rest. A false relation survives a fold in any one lane with chance at most $`2K/q^{16}`$. A false point of an opened sharing breaks its fit, since the $`M - h \ge D_0 + 1`$ honest points determine the polynomial.

## 7. The circuit

A signing batch runs as its program the circuit of [the proof file](../proofs/gyre-helped.md#1-the-circuit), with each lane carrying one attempt. Its layout:

| Part | Values for each lane |
|-|-|
| Nonce $`\xi`$ | 1,292 candidate slots of 23 bits; each lane takes the first 1,280 of them that pass the range test |
| $`R`$ | 1,550 candidate slots; each lane takes the first 1,536 that pass |
| $`\mathbf{m}`$, $`\mathbf{m}'`$, $`u`$ | per coefficient: 6 bits and 2 trits, 1 bit and 2 trits, 4 bits |
| Character tests | 3 for each of the 1,536 coefficients: two for wrap and one for the borrow $`B`$ |

A bit is $`(1 + a/\beta')/2`$, for a fresh $`a`$ whose square is opened and with $`\beta'`$ the root of that square in $`[0, (q-1)/2]`$. A trit is $`(a/s - a^2/s^2)/\sqrt{-3}`$, for a kept $`a^2`$ and an opened cube $`s^3`$. A lane is *void* if an opened square, cube, range product or character test in it is zero, if an opened square is not a square or an opened cube is not a cube, or if it has too few passing slots; the program continues for the other lanes. A spare serves once. The batch keeps $`\xi`$, $`\mathbf{y}_0 - \mathbf{m}`$ and $`R`$, opens $`D = \mathbf{x} - R`$ and keeps $`E`$, and it ends with $`\xi`$, $`\mathbf{x} = D + R`$, $`E`$ and the points of $`\mathbf{m}`$ (degree at most $`2D_0`$). The picks of a void lane, and the form and order of values, shows and products, are those of [circuit.rs](../code/gyre-helped/src/circuit.rs). A batch runs the circuit for each of its *groups* of $`\kappa`$ attempts side by side, taking the groups one after another within each round. Each group consumes 98,416 fresh values and makes 136,408 shows (36,456 kept) in 13 rounds when $`\kappa \ge 2`$, or 120,484 shows in 8 rounds when $`\kappa = 1`$ ([tests](../code/gyre-helped/src/circuit_tests.rs)).

## 8. Key generation

Key generation runs with one lane on all helpers and comes after pair keys. Each party sends each other party an ML-KEM-1024 encapsulation under its authentic key, and the pair key is a hash of the two shared secrets. In that same first pass each party also sends a fresh ML-KEM-1024 key. In the second pass it sends, under each fresh key it received, an encapsulation with a MAC under the pair key. The MAC covers the run's name, both names, both fresh keys and the ciphertext, and the receiver checks it before it decapsulates. The run keys that come out of this exchange serve key generation alone. Once the run keys are made, a party erases its fresh KEM seed and decapsulation key, its coins along with their seed, and the shared secrets of both passes. A holder in setting B erases its run keys at the end of its last step. The lasting key decapsulates in no other design. Suppose it also served a design that stores ML-KEM secrets as they are. A corrupt party in that design could then send recorded ciphertexts as its own, and two key files of that design would reveal the pair key. This was played with a stand-in for such a design: its two files gave the pair key, and where the stand-in stores a hash of the secret, or uses a key of its own, they gave nothing.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/keygen_seeds.rs)</sup> A party applies the input checks of FIPS 203 to each authentic or fresh key and to each ciphertext, and stops if one fails. It also refuses a key whose vector $`\hat{\mathbf{t}}`$ holds an aligned block of 32 zero coefficients, and a user refuses such a line in its own record. A line that was left blank passes the checks of FIPS 203 and hides nothing, since the secret vector 0 decapsulates under it, so anyone could play this party and hold its keys. A line counts as corrupt if anyone else can read under its key, which no test finds in general.<sup>[proof](../proofs/gyre-helped.md#10-blank-keys-test-signatures-and-records)</sup>

**Algorithm 5 (key generation).** The run's name is a hash of the task, the committee (the ordered lists of parties by authentic key, T, h, the lanes, the level and the setting) and the parties' authentic keys. Each party computes it itself, and refuses a committee that violates the bounds of section 1 or the bounds on the level in section 9, that names a key twice, or that does not put the party's own key at the party's number. Every MAC, pair key, run key and stream of key generation takes the run's name among its inputs. The two batches (steps 2 and 5) run sections 4 to 6, with run keys in place of pair keys and the run's name in place of kid; their tasks and nonce seeds come from keygen-batch and nonce-seed. A party's $`K_i`$, its blinds, its private seed, its fresh KEM seed and its coins are each a hash of its lasting decapsulation seed, its fresh seed and the run's name, and for the coins also of the peer's key. A party runs one process under a task, and a refusal ends the key generation, and with it that party's $`K_i`$, for good. Outside the batches, all replies except the empty last one begin with a byte that tells the coordinator what it is routing: 16 and 17 for the two passes of links, 18 for dealings, 19 for opened lists, 20 for lists under seals and 21 for the last message. A reply with byte 18 holds the number of all parties in four bytes, least byte first, before one list for each party. In a row of $`M`$ MACs under seal, the 32 bytes in the sender's own place are zeros, and no party reads them.
1. Holder $`i`$ deals its uniform $`K_i \in \mathbb{F}_{q^{11}}^{284}`$ to the helpers twice, under pads from run keys: once as a sharing of degree $`h`$, and once as a *level* polynomial of degree $`\kappa' + h - 1`$ equal to $`K_i`$ at the lanes $`0, \dots, \kappa' - 1`$ of the signing batches. Each helper deals one blind in both forms, a uniform element of $`\mathbb{F}_{q^{16}}`$ given as 16 values. In setting A a party puts $`K_i`$ and then its blind into one dealing, so that no value of a stream is used twice. A dealing takes the points of $`h`$ helpers from streams (the $`h`$ helpers after the dealer if the dealer is a helper, and for holder $`i`$ in setting B those starting at helper $`i \bmod M`$, modulo $`M`$), treats the share and the level of each value in turn, and sends each other helper its point plus the next value of the stream (forms, their run key, pad use). A helper collects all dealings before step 2 begins, and so before the echo that frees the coin of step 3.
2. A batch runs a circuit that makes $`\mathbf{s}_1`$ and $`\mathbf{s}_2`$ (each coefficient $`3t + t'`$ from two trits) and the 256 bits of $`\rho`$, and it keeps 16 fresh sharings for the coin of the test of form. It draws 8 spares for the bits and 8 for the trits, and uses the first 256 and the first 5,632 draws whose opened value is not zero (in section 7, by contrast, an opened zero makes the lane void). If the spares run out, an opened square is not a square or an opened cube is not a cube, the batch is void and key generation ends. Before its first reply in this batch, a helper draws the nonce seeds for both batches of key generation and then erases its fresh seed; a holder in setting B erases its fresh seed once its links are made. The caller wipes its own copies of each fresh seed as soon as the call that takes it returns.
3. The test of form. After the batch's last echo, the helpers open the 16 kept sharings; each must fit degree $`h`$. The run's digest, which starts at the run's name and has taken in the batch's digest, takes in their lists, and their lanes, with that digest, give the coin. An echo on the coin follows: each helper sends each other a MAC (seal) on the run's name, the sender, the receiver, stage 4, that digest and an empty list of points, and it tests all $`M - 1`$. This seal is made under the pair key of the two helpers, not under a run key. The batches of key generation make their MACs under run keys, so the echo after their fold 3, which also has stage 4, cannot stand for this seal. Every MAC of key generation also takes the run's name, so no echo of a signing batch can stand for it either. Only then do the helpers open the coin's combination of all $`K`$ sharings and blinds, and of all levels and blinds. Both take the powers $`\gamma, \gamma^2, \dots`$ of the coin $`\gamma`$, in one run over the values of all $`K`$ sharings by rising dealer, and 1 on each blind. Each coordinate must fit its degree, and each lane of the level combination must equal lane 0 of the other. At the coin and at the combination, each helper refuses a broadcast that does not hold exactly $`M`$ lists with its own as it sent it; the MACs of step 4 then bind every honest list. Without the test of lanes, without the test of its own list at the two combinations, or with their lists left out of the digest under the MACs of step 4, one corrupt holder reads $`\mathbf{s}_1`$ in 117 attempts or fewer.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/keygen_two_keys.rs) at level 1</sup>
4. $`\rho`$ (as 32 values, each the byte of eight bits in turn, lowest first, and refused at 256 or more), then $`\mathbf{t} = \mathbf{A}\mathbf{s}_1 + \mathbf{s}_2`$, open as the points of all $`M`$ helpers, each under a MAC to each other helper on the point and the run's digest, which has taken in each opened list (after the echo of step 3 also the empty string, for its $`M`$ empty lists); each helper tests its own point and every MAC, and all $`M`$ points must fit degree $`h`$.
5. One batch keeps $`\sigma_i = K_i \ast \Sigma`$ for each holder $`i`$, from the points at degree $`h`$ of $`K_i`$ (its last 256 elements) and of $`\Sigma = (8\mathbf{s}_1, 16\mathbf{A}\mathbf{s}_1)`$ in NTT form.
6. The run's digest takes in the digest of the batch of step 5, and kid hashes the name, this digest, the shape and the public key. A helper makes its keys, then its last message, then erases its run keys, its dealt points, its drawn values, its masks, the states of both batches and its points of $`\mathbf{s}_1`$, $`\mathbf{s}_2`$ and $`\sigma_i`$, and only then sends that message, which holds its echo on kid; it gives out its keys once every other helper's echo holds. In setting A each party's points are its Shamir shares of degree $`T - 1`$. In setting B each helper $`a`$ deals the holders a mask of degree $`T - 1`$ for each value of its points of $`\mathbf{s}_1`$ and then of each $`\sigma_i`$ (the $`T`$ holders from number $`a`$ on, modulo $`N`$, draw their points from the stream forms on their run key with use 3, and the others get theirs under pads of use 4), and puts each value less its own mask at 0 into its last message, so that these values, like its echo, leave only after the erasures above. The echo on kid also covers the image of the key (section 12), and so does its message to each holder, whose MAC under their pair key covers the image, kid, $`\rho`$, all of $`\mathbf{t}`$, its masked points and the points of its mask. The image is not sent: sender and receiver each form it, a holder from the $`\rho`$ and $`\mathbf{t}`$ that it is sent. The message shows $`\rho`$, $`\mathbf{t}`$ and the run's last digest, and not kid. A holder forms kid from these, its own name of the run and its own shape, tests these MACs on it, interpolates over all helpers, and accepts on the MACs of all of them. The holder must not take kid from the message. If it did, a run whose helpers are all corrupt could give it the kid, $`\rho`$ and $`\mathbf{t}`$ of another key beside another shape. If the calling program then also looked up public data by kid, against the rule of section 9, that public data beside the other key would give away 1,280 values of the holder's share in one attempt. With that rule in place, the take is refused and the plant overwrites the record under kid, role and number.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/keygen_planted_kid.rs)</sup> Each party keeps a key and the public data of its own run (the shape, $`\rho`$, $`\mathbf{t}`$ and kid) as one string (section 12), and the list of parties beside it.

Key generation signs nothing for outsiders. A user takes the key from $`T`$ holders over authentic channels that do not pass the coordinator and are not keyed from the list alone. Each holder names the key with the shape and the digest of all parties, helpers among them, and the user compares these with its own record. Without this comparison, holders may report in good faith a key that the unfit helpers of another run chose. When only the key and the shape were compared, the user took such a key and a forgery passed; with the digest of the parties compared as well, the user refused it.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/keygen_records.rs)</sup> Unfit helpers that follow every step know the key, and it passes its test signature. A refusal at a holder's last step erases its key too, so a user that counts on $`N`$ holders waits for all $`N`$ reports.

## 9. The hand-off

A key carries one level $`\kappa'`$, at which the helpers hold their points of each $`K_i`$, with $`\kappa \le \kappa' \le M - 2h - \kappa + 1`$. At a level below $`\kappa`$, a corrupt holder's lock can read the key without any false claim. At level 1 with two lanes, lane 0 shows nothing, and the key comes in 117 attempts or fewer at 2 of 5.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/level.rs)</sup> In a ring of degree 8 at the same level and lanes, one group gives 22 equations on 8 unknowns.<sup>[computed](../code/calc/variants/gyre_variants_inputs.py)</sup> Above the upper bound no set of senders is legal, since even all $`M`$ helpers are too few for the first rule on $`\lvert H' \rvert`$ below, so such a key never signs. At 2 of 5 with two lanes, a key of level 3 is made and the list of all five senders is refused.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/level.rs)</sup>

A sender is built only from a batch that it passed under the same kid, because a batch under another key computed its attempts with another matrix. Without this rule, 12 passes in 54 attempts give the key to the coordinator alone.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/other_key.rs)</sup> Each passed batch gives out its outputs once, carrying the kid, and makes one sender. Each sender tests that the batch ran on the key's geometry (its $`M`$, $`h`$ and $`\kappa`$). It takes rid and the public part from its own batch, not from the request.

The coordinator names a *request*: groups of a passed batch, $`T`$ holders $`S`$ with a fresh nonce of each, the level $`\kappa'`$ and senders $`H'`$. Senders and signers take public data from their key's own record (section 8), never by a look-up of kid, and refuse any public data other than their key's (section 12). Every party tests these rules:

- the request names at least one group and none twice;
- it names $`T`$ distinct holders;
- its level equals the key's level $`\kappa'`$;
- its senders are distinct, all lie among the batch's helpers, and satisfy $`\lvert H' \rvert \gt D_0 + h + \kappa' - 1`$ and $`2\lvert H' \rvert \gt M + h`$.

If any one of four of these rules is dropped, that omission alone gives the key. The four are the rules against a group named twice, a sender named twice (given the reference code's zero weights at a repeated place), a holder among the senders, and senders with no majority.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/hand_off.rs)</sup>

The size rules read the key's level from the party's own record. If a lower level were taken from the request, too few senders could pass. Then $`h`$ corrupt helpers, a corrupt holder (in setting A one of them) and the coordinator could read the key. With both the rule on the level and the record's level in the size rules dropped, they read it in 117 attempts or fewer at 2 of 5.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/level.rs)</sup>

The label is $`\mathsf{lab} = \mathsf{Hash}(\mathsf{kid}, \mathsf{rid}, \text{request}, \text{public part})`$. A lane's public part is one byte (1 if the lane is void, else 0) followed by $`D \bmod 1024`$ for each coefficient, in two bytes with the low byte first. The groups stand in the order of the request.

**Algorithm 6 (sender $`a`$).** Refuse a request that leaves $`a`$ out of $`H'`$, or that names a group outside the batch or already marked spent. Mark the named groups spent before any byte leaves. Without the mark, two hand-offs of one group give the key to the coordinator alone.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/hand_off.rs)</sup>

For each named group, take each output $`v`$ in this order:

- $`\xi`$;
- $`\mathbf{x}`$;
- $`E`$, five digits to an element: $`\sum_{t \lt 5} 16^t E_{5g+t}`$, with zeros past the end;
- $`\mathbf{m}`$, two values to an element: $`m_{2g} + 1024\, m_{2g+1}`$;
- the tags $`\tau_i = \langle K_i, V_0 \rangle`$ for $`i \in S`$.

For each, send $`v(x_a) - \sum_{j \in S} \mathsf{PRF}(k_{aj}; a, j, \mathsf{lab}, \text{group})`$. Each value of these outputs, in this order, takes the next value of each stream. Then send a MAC on $`\mathsf{lab}`$ for each signer. Where sender and signer are one party, $`k_{aa}`$ is its private seed.

The coordinator also needs rid and the public part. The reference code takes both as arguments. In its measured runs, helper $`a`$ adds to its message the $`a`$-th of $`M`$ near-equal pieces of them. A false piece gives a label on which no MAC holds.

The coordinator interpolates each lane over $`H'`$ and keeps the result as its share. It gives each signer the request, rid, the public part and the XOR of its MACs.

A nonce is *live* in the process that gave it out, from its issue to its strike (or its drop, section 10). After a restart a process holds no live nonce, no attempt and no key generation under way. A restarted helper also holds no batch, passed or under way, and no sender.

Signer $`j`$ tests the rules, that it stands in $`S`$, the form of the public part and that the nonce at its place is live. It strikes the nonce at once, so that each nonce admits one try at a MAC, whether that MAC then holds or not. Without the strike, one take repeated gives the key to the coordinator alone.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/hand_off.rs)</sup> It then tests the MAC; without this test, the key is read at 2 of 8 with two lanes.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/hand_off.rs)</sup> It drops void lanes, and holds $`\sum_{a} L_{s,a}\, \mathsf{PRF}(k_{aj}; a, j, \mathsf{lab}, \text{group})`$ for lane $`s`$.

## 10. Signing

Each message of a signer carries a pad that sums to zero over $`S`$. For each other $`j'`$ the pad holds the term $`\mathsf{PRF}(k_{jj'}; \min, \max, d_r)`$, added by the lower number of the pair and taken away by the higher.

The chain starts at $`d_1 = \mathsf{Hash}(\mathsf{lab}, \text{group}, \text{lane}, M')`$ for the formatted message $`M'`$, and continues as $`d_{r+1} = \mathsf{Hash}(d_r, \text{reply})`$. Key shares enter with the signer's Lagrange weight $`\lambda_j`$ over $`S`$.

A signer's nonce is a digest of its private seed, its number, the caller's seed and a count of the nonces it has given out. The count is lasting state beside the key:

- it goes up by one with each nonce, and no nonce is given once it has reached $`2^{64} - 1`$;
- the raised count is stored before the nonce leaves;
- a restart goes on from the last stored count, with no live nonce and no attempt (section 9);
- a signer runs one process on a key at a time.

The reference code keeps the count in memory. The storing, the restart and the rule of one process are duties of its caller (`Signer::issued`, `Signer::resume`). [Section 12](#records-beside-the-key) says how the count is written, and how a signer goes on after its loss.

Put $`\mu = H(\mathsf{tr} \Vert M')`$ as in FIPS 204, from the $`M'`$ that the signer's caller approves.

A task of a signing batch is never reused within an epoch, and a task of key generation never under one lasting key (section 12). Before a helper's nonce leaves, that helper's caller tests that the task is new and notes it durably, in one step, under kid and number. In key generation, each party's caller does the same under the party's authentic key before the party's first message leaves. Without this rule, a helper restarted on a stuck source becomes a second sender and reveals the key. At 2 of 4 it sends a second time, and among three helpers, where all must send, the key comes through false lanes.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/helper_repeats.rs)</sup>

**Algorithm 7 (signer $`j`$, one attempt).**
1. On the $`M'`$ and the set of signers that its caller approved, and a request that names the same $`M'`$, send $`[E]`$. The attempt leaves the list of fresh ones. The request names the attempt by label, group and lane alone, so the signer compares the approved set with the $`S`$ under which it took this attempt, in any order, and refuses with no change where the two differ. This round takes any bytes as $`M'`$, so the caller forms $`M'`$ itself from context and message, as [the interface to ML-DSA](mldsa-interface.md) says, and approves it for this set and for the kid that its own note gives (section 12).
2. On the claimed $`E^\ast`$ (the five low digits of each element), refuse unless it has 308 elements, each below $`q`$. The range rule is needed because $`E + q`$ reads another digit and opens the same lock. With this rule dropped, the mask opens on a false $`\mathbf{w}_1`$, while a claim of another digit below $`q`$ leaves it shut.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/range.rs)</sup> Put $`\mathbf{w}_1 = (-D - E^\ast) \bmod 16`$ and $`c = \mathsf{SampleInBall}(H(\mu, \mathbf{w}_1))`$, and send $`[\psi] = [\xi] + 8c\lambda_j[\mathbf{s}_1]`$ and $`[\psi' + 16c\mathbf{t}] = [\mathbf{x}] + 16c\mathbf{A}\lambda_j[\mathbf{s}_1]`$.
3. On the claimed $`\psi^\ast, \psi'^\ast`$: if Test fails, end the attempt and send nothing. Else put $`d_3 = \mathsf{Hash}(d_2, \psi^\ast \Vert \psi'^\ast)`$ and $`g_j = \mathsf{PRF}(s_j; d_3, j) \in \mathbb{F}_{q^{11}}`$ for the signer's private seed $`s_j`$ (no fresh byte, so a stuck or known random source cannot show it; with a fresh byte, or a seed from the caller, it does<sup>[measured](../code/experiments/attacks-gyre-helped/tests/lock_seed.rs)</sup>), and send $`[\mathbf{m}] + G(d_3, j, g_j)`$ and, for each $`i \in S`$, $`[\tau_i] + \lambda_j \langle \hat{c}, [\sigma_i] \rangle`$, with $`g_j + \langle K_j, P(c) - V^\ast \rangle`$ added at $`i = j`$.

Test is T1 to T4 of section 1 of the proof file, and $`Y_0`$ is as that section defines it. $`V(c) = V_0 + \hat{c} \ast \Sigma + P(c)`$, with $`V_0`$ and $`P(c)`$ as section 2 of the proof file defines them. $`V^\ast`$ is the view $`(E^\ast, \psi^\ast, \psi'^\ast)`$ that the coordinator claims.

$`\mathsf{SampleInBall}`$ reads at most 256 bytes here. If they run out, which has chance $`2^{-425}`$ for a random hash, the parties go on with the entries placed so far. This is safe: all parties on one $`M'`$ and one claim $`E^\ast`$ hold the same $`c`$, it has at most 49 nonzero entries, and the Lean bounds hold for every hash, against a stock signer and verifier under the same rule. Only the signature may then fail to verify. Each round of an attempt is answered once, in the order of Algorithm 7. A signer may drop an attempt or an unused nonce at any time, by a choice that reads no secret value, and then answers on it no more.

**Algorithm 8 (the coordinator)** proceeds as follows:

- it adds its shares and adds $`-16c\mathbf{t}`$ to $`\psi'`$;
- it runs Test;
- it reads each lock as $`g_i`$ and removes $`G(d_3, i, g_i)`$ from $`\mathbf{m}`$;
- it forms $`\mathbf{z} = \lfloor \psi/8 \rfloor - Y_0 - \mathbf{m}`$, and then the hints and the signature by Assemble of [the interface](mldsa-interface.md), which fails if $`\mathbf{z}`$ lies outside FIPS 204's bound, a hint cannot reach $`\mathbf{w}_1`$ or more than 55 hints are needed.

A false claim leaves the lock of each honest signer wrong, so $`\mathbf{m}`$ stays hidden.

## 11. Sizes

Values travel in 23 bits, low bits first. Each list is preceded by the count of its values in four bytes, least byte first, and its last byte is filled with zero bits. A party refuses a list of another length, or one with a value of $`q`$ or more.

A request is, in order:

- the list of groups;
- the list of signers;
- their nonces of 64 bytes;
- the level in four bytes;
- the list of senders.

At $`T`$ signers, one attempt costs a signer:

- 890 bytes in round 1;
- 8,100 bytes in round 2;
- $`4 + \lceil 23 (640 + 11T)/8 \rceil`$ bytes in round 3.

A sender's hand-off of $`n`$ groups costs $`4 + \lceil 23 n (3{,}764 + 11T)/8 \rceil + 32T`$ bytes. Over all senders, the pieces add $`3{,}073\,\kappa`$ bytes for each group and 64 bytes for the hand-off. Measured totals are in [the benchmarks](../benchmarks/rows) under the design gyre-helped.

## 12. Limits

### The stored key

A key comes from the party's own key generation alone. It is stored as one string, in this order:

- a byte 1, and a byte for the role (1 holder, 2 helper);
- the party's number among the holders or among the helpers, counted from 0;
- kid, the shape ($`N`$, $`T`$, $`M`$, $`h`$, $`\kappa`$, $`\kappa'`$), $`\rho`$ and $`\mathbf{t}`$;
- for a holder: its share of $`\mathbf{s}_1`$, its shares of each $`\sigma_i`$, its $`K_j`$, and its pair keys with holders and helpers;
- for a helper: its points, and its pair keys with holders and helpers;
- the mark of the image: 32 bytes, the hash *image* (section 3) of the *image of the key*, which each party forms from $`\rho`$ and $`\mathbf{t}`$ as [store.rs](../code/gyre-helped/src/store.rs) does;
- last, the MAC *stored* under a *guard*.

The guard is 32 uniform secret bytes that the calling program keeps apart from the string. The own entry in a list of pair keys is the private seed. Numbers take four bytes and values three, low byte first.

A load tests the MAC first, and refuses the string unless the MAC, the length and all ranges hold, unless role, number and kid are those of the party's record, and unless the mark is the hash *image* of the image that it forms from the string's $`\rho`$ and $`\mathbf{t}`$. The calling program keeps the string secret, and never forms or seals a string itself.

Nobody else writes the store. A writer who sees whether loads pass can read the string byte by byte even with the guard in place: a pair key of 32 bytes takes at most 256 loads for each byte, and gives the key beside one corrupted party.<sup>[computed](../code/calc/variants/helped_quantum_inputs.py)</sup> With one holder and the coordinator corrupt, a run read 96 bytes in 10,666 loads, with and without the guard, and then the key from one recorded attempt at 2 of 3.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/stored_key.rs)</sup>

Before a party reports the key, it loads its string back and runs the test signatures on the loaded key. It keeps a backup of string, guard and the note of kid. The backup holds no count of nonces and no list of noted tasks, and a start from it follows rule W2 below.

Without the test of the MAC at a load, or under a new seal, a stored key can hold false parts beside true ones, and such a mixed key reveals the secret. Each of the following gives the key after 117 attempts or fewer:<sup>[measured](../code/experiments/attacks-gyre-helped/tests/stored_key.rs)</sup>

- a share of $`\mathbf{s}_1`$ overwritten by values that the adversary knows, such as zeros, with all else true: $`T - 1`$ corrupt holders and the coordinator claim values that pass Test and read 11 equations modulo $`q`$ from a corrupt holder's lock in each attempt, on dealt batches and one approved message (a simpler solver takes 262 attempts<sup>[measured](../code/gyre-helped/tests/false_share.rs) at 2 of 3 in setting B, on a dealt key and batch</sup>);
- one honest helper's points of the $`K_i`$ overwritten by zeros, in setting B too: a corrupt holder, a corrupt helper and the coordinator, at 2 of 3 on dealt batches;
- true points $`\sigma_i`$ beside a share and pair keys overwritten by values that the adversary knows: the coordinator and $`T - 1`$ holders, on hand-offs that no helper sent.

A key that is false in every part under a true kid holds no true secret and reveals nothing: after 117 attempts no key comes, and rounds 2 and 3 hold known values alone.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/stored_key.rs)</sup>

### One key for a batch and its hand-off

A batch and its hand-off must run on one helper's own key. Each of the following slips reveals the key in one attempt:<sup>[measured](../code/gyre-helped/tests/own_key.rs)</sup>

- A calling program runs two helpers of one key and gives the outputs of one to the other's sender. It then sends two replies under the same masks.
- Helpers run under the true kid on the pair keys of another, unfit key. They reveal their batch to that key's helpers.
- A batch runs on a geometry with a lower bound than the key's. It reveals its nonces to fewer helpers.

A helper therefore takes its number, pair keys and kid from one stored key and its geometry from that key, and a batch's outputs go to the sender of that same key alone. The reference code makes a sender only from a batch that took number, pair keys and kid from one key and its geometry from that key's public data.

Each key keeps kid, $`\rho`$, $`\mathbf{t}`$ and the shape of its key generation. Each step of a signer, a helper or a sender refuses other public data, since a false $`\mathbf{t}`$ or shape under the true kid also reveals the key once all honest helpers or signers take it. A false bound $`h = 0`$ at all honest helpers gives the key in one attempt.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/false_shape.rs)</sup> A $`\mathbf{t}`$ that the coordinator names in round 3 of each attempt gives it after 262,144 attempts on one message.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/false_t.rs)</sup> One fixed false $`\mathbf{t}`$ opens masks against the true test, 48 of 75 in 400 attempts,<sup>[measured](../code/experiments/attacks-gyre-helped/variants/pin-no-t.out)</sup> and gives the key at about 900,000 attempts: that run yields 35 inequalities on $`c\mathbf{s}_2`$, and the play with a named $`\mathbf{t}`$ needs [76,151](../code/experiments/attacks-gyre-helped/variants/pin-no-t-long.out).<sup>estimated</sup>

### One build of the matrix and the slots

The *image of a key* is a list of 542 elements of $`\mathbb{F}_{q^{11}}`$, at three bytes a value (17,886 bytes). With $`\mathbf{u}`$ the first 1,280 values of $`\mathbf{t}`$, it holds the vector $`V`$ that section 10 forms from a view, here on the view (the first 308 values of $`\mathbf{t}`$, $`\mathbf{u}`$, $`\mathbf{A}\mathbf{u}`$); then, with $`V`$ in place of a key $`K`$ and $`\mathbf{u}`$ in place of $`\mathbf{s}_1`$, the 256 products $`K \ast \Sigma`$ by slot as in step 5 of section 8; the tag $`\langle V, V \rangle`$; and the sum of these 256 elements against the transform of the first polynomial of $`\mathbf{t}`$. Each party forms it itself from $`\rho`$ and $`\mathbf{t}`$, as [image.rs](../code/gyre-helped/src/image.rs) does. The MACs of step 6 of section 8 cover it and the stored string holds its short hash, so parties whose builds expand $`\mathbf{A}`$ or order the slots otherwise end no key generation together, and such a build loads no key. The image is a test on one product: one changed value of $`\mathbf{A}`$ passes with chance $`1/q`$ for a key.

The plays below, whose tests build their keys from parts, show what the builds that the image catches give away. The last two take $`T \ge 2`$ and a corrupt holder that signs beside a corrupt coordinator.

- Helpers on another matrix. If the helpers of the batches expand $`\mathbf{A}`$ to an unrelated matrix $`\mathbf{A}'`$ and the signers do not, each lock opens, and each pass reveals $`c(\mathbf{A} - \mathbf{A}')\mathbf{s}_1`$ under the small $`\mathbf{m}'`$.
- One honest helper on another matrix. One honest helper on $`\mathbf{A}'`$ is enough at $`\kappa = 1`$ and $`M = 2h + 1`$, beside $`h`$ corrupt helpers at fitting places, which fit the last opening of the check to the honest points. By the equal weights, at $`h = 2`$ the places fit where the honest one is the sum of the two corrupt ones (1 and 2 against 3, at $`M = 5`$), and at $`M = 3`$ none fits.
- A signer on another matrix. A signer whose build expands $`\mathbf{A}`$ to an unrelated matrix reveals its share of $`\mathbf{s}_1`$ to the corrupt holder (and a part of it where only a part of $`\mathbf{A}`$ differs). One such signer gives the key to $`T - 1`$ corrupt holders, and one corrupt holder gets it once all honest signers of a set run this build.
- Another order of slots. A build that orders the slots otherwise reveals the transform of $`\mathbf{s}_1`$ at each slot that moves. Since $`\mathbf{s}_1`$ is short, that gives the key if all slots move, or all but a few: guesses of two coefficients fix two kept slots, and a small lattice fixes the 16 slots that bit reversal keeps. The transform reaches one corrupt holder from all honest signers of a set, from all honest senders of a hand-off, from an upgrade of all parties, or from one helper beside $`h`$ corrupt helpers, at the equations of one lock for each group; one signer on this build reveals it to $`T - 1`$ corrupt holders. The kept slots are played for an upgrade alone.

As built, a helper on another matrix loads no key,<sup>[measured](../code/experiments/attacks-gyre-helped/variants/load-image-one-helper.out)</sup> each of the other builds is refused at its load, and a holder on one is refused at its last step of key generation.<sup>[measured](../code/experiments/attacks-gyre-helped/variants/load-image.out)</sup> With the test of the image at a load dropped, the plays give the key as follows.

- Helpers on another matrix: in the test's run at 2 of 3 in setting B, on keys built from parts, dealt batches and one seed, 12 passes within 70 attempts gave the key to the coordinator alone.<sup>[measured](../code/gyre-helped/tests/other_helpers.rs)</sup> The count is that run's and not a bound, since the solver does not finish on every seed at 12 passes; other $`T`$ go alike, since a pass reveals the same opened sum whatever the number of signers.<sup>sketch</sup>
- One honest helper, at $`M = 5`$ and $`h = 2`$: 12 passes in 69 attempts.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/one_helper_matrix.rs)</sup>
- A signer on another matrix, or another order of slots: 117 attempts or fewer on one approved message (for one helper, 117 groups), since a lock gives 11 equations on 1,280 unknowns. Bit reversal takes 110 attempts and a lattice of dimension 29, and a build that differs in one column of $`\mathbf{A}`$ gives 256 values of a signer's share in 24 attempts.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/builds.rs), [also](../code/gyre-helped/tests/other_build.rs) from 262 attempts on keys built from parts; 2 of 3 and 3 of 5, setting B, $`h = 1`$, real key generation and loads, dealt batches</sup>

With the image left out of the MACs to holders, a holder on another matrix or order of slots ends key generation and shows the key in 117 attempts at 2 of 3, on a key that fails its test signature.<sup>[measured](../code/experiments/attacks-gyre-helped/variants/keygen-image.out)</sup>

A build that changes the order, form or places of other stored or sent values has the same image and can give the key away in the same way. At 2 of 3, a signer that reads its stored lists from their end passes the load and gives the key in 117 attempts, and another version byte stops it; a holder that reads the handed lists from their end ends key generation and gives the key in 117 attempts, on a key that fails its test signature.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/builds.rs), [run](../code/experiments/attacks-gyre-helped/variants/load-image.out)</sup> Such a change therefore takes another version byte and other labels, and all parties keep the expansion and the order of the build that made the key.

### Filing records

Another run, of an unfit committee, can end at the same public key under another kid, and one machine can run two parties of a key. Each calling program therefore files records, counts and approvals by kid, role and number. A store keyed by public key or by kid alone loses a record, and with a helper's record the key: in a run, a store that left out kid, role or number lost a record, and with all three each record loaded and a batch passed.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/keygen_records.rs)</sup> The run plays records alone. The caller notes kid under committee, task, role and number in the act that ends the party's own key generation. A load shows no committee, so after a loss the note comes from the backup or passes the test of rule W3. An approval for a committee takes kid from this note and from no report; otherwise $`T`$ corrupt holders of an unfit committee name a protected key as their own, and an approval for them signs under it.<sup>[proof](../proofs/second-committees-rime-nunatak.md#7-where-the-name-in-an-approval-comes-from)</sup>

### Records beside the key

The count of nonces, the two lists of tasks and the note of kid are *records*, which the calling program keeps. A MAC under the label *record* covers each field as an input of its own: kind, kid, role, number and value, for the list of batch tasks also its epoch, and for the note also task, shape, setting and digest of parties. The list of key generations holds the authentic key in place of kid, role and number. The MAC is under the guard, and for the list of key generations under a second guard of 32 uniform bytes, drawn apart from the lasting seed and never derived from it.

A MAC shows no age. The rules take places that nobody else writes, and that give back the last write reported durable, a later one, or bytes that fail the MAC. Older valid bytes come back only by a restore that the operator makes under W2. A restore that the operator does not know of, and a resumed snapshot, stay outside the claims. A store under the stop flag of [the definitions](definitions.md#stores) stops at a refused copy and does not repair it.

- **W1, writes and loads.** A record is made in the act that makes its key: count, list of batch tasks and note when key generation ends, at epoch 0, and the list of key generations with the lasting key. All processes of a party that use a record take one lock over a load with its repair, and over each test, raise or note with both writes, and each change starts from the stored value. A change goes to two places, the second only once the first is durable, and both are durable before the nonce or first message leaves. A copy is *valid* if its MAC holds and its epoch (for the list of key generations, its key) is the one in the operator's record, which each load reads. A load takes the valid copy with the higher count or the longer list, and writes the other again before the role goes on. With no valid copy, or no entry of the operator, the role stops: a missing or refused record is never read as zero or empty. Each signer starts from a loaded count, the signer of the test signatures too.
- **W2, after a loss, or before a start from a backup or an image.** The operator keeps an epoch of 16 bits for each kid, role and number, and the party's lasting public keys, old and current, in a record of its own that no restore or loss sets back. It raises the epoch durably before any byte is put back. Each value makes new records once, for one start, so a cut run of this rule raises again, and at $`2^{16} - 1`$ no raise is left. The epoch is the top 16 bits of the count: the signer resumes at the new epoch with the low bits zero, and the caller asks for no nonce once the low 48 bits are all ones. The list of batch tasks starts empty under the new epoch. In each epoch, 0 included, the seed that the caller gives for a batch is its drawn seed XOR the short hash *epoch* at the epoch of the loaded list. For the list of key generations, the operator first strikes the old key, which starts no further run, and the party takes a new lasting key that differs from all earlier ones in this record.
- **W3, the note.** The note also holds the last digest of the run, where the caller has it. After a loss it may be written from any source of kid and this digest under three tests. The string loads under kid, role and number. The hash *kid* of name, digest, shape and the public key of the string equals kid, where name and shape are formed from task, shape, setting and list in the operator's own record, for a valid shape and one key of 1,568 bytes for each party. And the key that the party held in this run stands at place $`p`$ of this list, where the number is $`p`$ for a helper, and for a holder $`p`$ in setting A and $`p - M`$ in setting B.

Under these rules no cut, loss or restore by the operator sets a count back, lets a task pass twice in one epoch or files a key under another committee.<sup>[proof](../proofs/gyre-helped.md#10-blank-keys-test-signatures-and-records)</sup> They are duties of the caller: `Signer::resume` takes any count, and `Signer::new`, which starts at zero, is not called. In setting A no call of the reference code gives the last digest, so there the note comes back from the backup alone, and a key whose note is lost before the backup is made is not reported.

### Randomness and state

All randomness of a batch and of a hand-off follows from lasting pair keys and rid, so the key files of $`h + 1`$ helpers, read at any later time, open every recorded batch and the nonces of its attempts. At $`M = 5`$, $`h = 1`$ and two lanes, where the points fix the bits through the opened squares, they give all 29,440 bits of a nonce and the key from one attempt.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/helpers_beyond_bound.rs)</sup>

A stuck or known random source reveals nothing that hashes the lasting decapsulation seed or the private seed beside it: $`K_i`$, the blinds, the KEM coins and fresh seeds of key generation, the private seed, the signers' nonces and each $`g_j`$. Under a repeated seed, only the count keeps a signer's nonces new. A count that lags, that a restored disk rolls back, or that two cloned processes each carry gives an old nonce again, and with it a second take of an old hand-off.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/signer_repeats.rs)</sup>

[The theorem](../proofs/gyre-helped.md#4-the-theorem) takes fresh hidden seeds; the paragraph on the count below it gives a further term for the case in which only the caller's seeds for signers' nonces are known or repeat. The bound grows with the key generations that honest parties start and with all lasting ML-KEM keys that they have made public, on a list or not. No step counts these.

Pair keys hash only secrets under the lasting ML-KEM keys, so the lasting seeds of both ends, kept for other keys, and a recording give an old key's pair key after its files are erased; one lasting seed alone does not.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/keygen_seeds.rs)</sup>

If a party's fresh seed of a key generation is known, then or later (a stuck source gives it again), its lasting seed alone and a recording give all that it drew there: its pair keys, its run keys and its points or shares. $`h + 1`$ such helpers therefore give $`\mathbf{s}_1`$. With five helpers and $`h = 2`$, both seeds of three helpers give $`\mathbf{s}_1`$ and a forgery, while two helpers, lasting seeds alone or fresh seeds alone give neither; in setting A both seeds give a party's two key files again.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/keygen_seeds.rs)</sup>

A cloned process is outside the model, and so is a resumed helper, whether it is fed a false dealt point or only replays a batch with the same seed and task, which makes a second sender of one batch. Each gives the key.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/helper_copy.rs)</sup>

### Keys that do not sign

Key generation can end with a key that does not sign, though nothing of the key is learned. Such a key arises in three ways.

- In setting B nothing tests the degree or the value of a helper's mask, so one corrupt helper can shift the holders' shares under true MACs; all parties end as done, and no pass signs.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/no_signature.rs)</sup>
- A helper may restart just before its last step, or refuse there on a repeated delivery or on one false byte from the coordinator. It then erases its keys after its echo on kid has left, so the others end as done, and $`T`$ holders can report a key that lacks a helper. Each of the three leaves 2 of 3 helper keys, and no batch passes.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/no_signature.rs)</sup> After a restart the loss rests on the erased fresh seed: on the same seed, a replay of the record ends with the key.
- Every batch needs all $`M`$ helpers, and resharing is not specified, so such a key never signs, and a key whose helper loses its file later signs only on batches that were run before the loss.

A party therefore stores its keys before it reports the key, and a user waits for the reports of all $`M`$ helpers and for test signatures that verify.

A test signs the message $`\mathsf{kid} \Vert S \Vert n`$ under the context gyre-helped/test in pure mode, with kid from the caller's note, $`S`$ as $`T`$ holders' numbers in rising order and $`n`$ a number, each in four bytes, least first. Each caller forms $`M'`$ itself, approves it for this kid and this $`S`$, and approves no other message as a test. It does so on the user's word alone, once for each $`n`$ and before its report. One approval serves all attempts on $`M'`$ and $`S`$, up to a cap fixed ahead. Test signatures stay valid under the stock verifier, so no application signs or accepts under this context, and applications sign and verify on an $`M'`$ of the interface, never on raw bytes. A caller that approved whatever a test names would sign any message beside $`T - 1`$ corrupt holders.<sup>[proof](../proofs/gyre-helped.md#10-blank-keys-test-signatures-and-records)</sup>

One test signature shows only that its set signs through its coordinator. The coordinator of key generation can move a holder's $`K_i`$ in both forms alike (alone in setting B, with one seeded corrupt helper in setting A), and sets with this holder then sign only where a party that knows the move coordinates, signs or changes a reply: 0 of 5 passes sign in setting B and 0 of 12 in setting A, and all sign once the move is taken back.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/no_signature.rs)</sup> The tests therefore run through another coordinator, which the user runs or trusts, on authentic links to the signers, not keyed from the list alone, that nobody else can change. Requests travel in the clear and replies carry no MAC, so whoever knows a move or a shift can take it back in transit: after a change of one reply, all passes sign.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/no_signature.rs)</sup>

A set reads the shares of $`\sigma_i`$ only for its own members $`i`$. For each holder $`i`$, the tests therefore run on $`N - T + 1`$ sets, which hold the same $`T - 1`$ holders, $`i`$ among them, and each other holder in turn; at $`T = 1`$, they run on each holder alone. This takes at least 67 sets at 9 of 25, 267 at 34 of 100 and 344 at 43 of 128, each of them new, and a party that helps and signs sends 81 to 82, 228 to 231 and 290 to 295 MB for them.<sup>[computed](../code/calc/gyre/helped_tests.py)</sup> These tests speak for all sets only if the shared holders are honest, and only for the challenges that they met. A lock reads a share of $`\sigma_i`$ through $`\langle \hat{c}, \cdot \rangle`$ alone, so a shift that reads one coefficient of $`c`$ passes a test with chance $`207/256`$, and one that reads eleven with chance 0.092. In a run, 57 of 72 and 3 of 72 passes signed, exactly those whose challenge is zero there.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/no_signature.rs)</sup>

An attempt that passes Test and gives no signature therefore fails the key, with no retry, and the tests bound only the rate of such failures. One corrupt holder among the shared holders can take back a shift of shares or a move of $`K_i`$ in each test, and where $`T \ge 3`$ it keeps a veto (at $`T = 2`$ the tests for holder $`i`$ share $`i`$ alone): at 3 of 4, all specified tests pass under a move of three lock keys or a shift of $`\mathbf{s}_1`$, and no set signs without the corrupt holder's help.<sup>[measured](../code/experiments/attacks-gyre-helped/tests/no_signature.rs)</sup> Such a key is replaced by a new key generation under a new task.

## 13. Test vectors

[code/gyre-helped/vectors/run.txt](../code/gyre-helped/vectors/run.txt) pins a whole run at 3 of 5 in setting A on fixed seeds. It holds:

- digests of the public key and of the signature;
- the counts of batches, attempts and online rounds;
- one digest over all messages of key generation, batches, hand-offs and signing, with their places and lengths.

[run-b.txt](../code/gyre-helped/vectors/run-b.txt) does the same at 2 of 3 in setting B with two lanes. [stored.txt](../code/gyre-helped/vectors/stored.txt) pins the lengths and digests of two stored keys of that run. The test that forms them is tests/vectors.rs.
