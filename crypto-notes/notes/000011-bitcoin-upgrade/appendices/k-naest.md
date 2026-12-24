# Appendix K. Security of the NAEST variant

[Chapter 16](../16-naest.md) makes two changes to the three-call version of [NAEST](https://delvingbitcoin.org/t/3139/1), in which a wallet's addresses are derived from a wallet value $X$. It puts a salt inside $X$ and uses a commitment to $X$ rather than its encryption. Here we define that variant, and prove it unforgeable and unlinkable. Symbols, games and lemma numbers that are not defined here are those of [note 000006's proof paper](../../000006-faest/faest-v3-security/paper.pdf). The results are:

- An attacker who knows every $X$ cannot forge, even at addresses that it derives itself by the construction below, and cannot link the addresses whose secrets it lacks. Both theorems reduce to four advantages, two against AES and two against the proof system.
- The soundness and simulation theorems of [note 000006](../../000006-faest/README.md#security-proof) extend to our three calls, many wallets and keys that the attacker chooses.
- For an ideal cipher, a search finds a key that spends from one of $2^{20}$ wallets in $2^{122.5}$ queries, and this is within 0.1 bit of the best possible with classical queries. With such values and $2^{64}$ signatures, the bound on forgery reaches 1 at $2^{117.6}$ queries for one wallet, and at $2^{116.5}$ for $2^{20}$.
- Both theorems hold against quantum attackers. With two more assumptions about AES, $2^{40}$ signatures and no message signed twice under one key, those two figures become $2^{57.3}$ and $2^{56.5}$ at addresses fixed in advance. For a forger who chooses the address we can show $2^{44.6}$.

Measurements and remarks on NAEST itself follow.

## Construction

The address key is a Naor-style commitment to $X$ under a per-output key $J$, of the form that FAEST uses at the leaves of its tree. It uses a hash function $H$, and arithmetic in $\mathrm{GF}(2^{128})$. The salt of $X$ is its first 20 bits, padded with zeros. We write $f(J, r)$ for $\mathrm{AES}_J(r)$, or for $\mathrm{AES}_r(J) + J$ in the EM form.

```
wallet        X = AES_k(salt(X))
output        z is a secret from a viewing seed, or shared with the payer
              (J, r1, r2, h1, h2) = H(X, z)
              y1 = f(J, r1) + h1 * X
              y2 = f(J, r2) + h2 * X
address key   (r1, r2, h1, h2, y1, y2)
signature     zero-knowledge proof that some k, X and J, with k and J beginning
              with two zero bits, satisfy the equations for X, y1 and y2,
              bound to the address key and the message
```

The secret $z$ has 256 bits, and the theorem on unlinkability takes it uniform and drawn afresh for each output. The keys $k$ and $J$ begin with two zero bits, so each has 126 free ones. This slack is what the proof's counting uses.

Call $(k, X)$ *valid* if $X = \mathrm{AES}_k(\mathrm{salt}(X))$. Key generation draws a fresh key $k$ and salt $s$ until $\mathrm{AES}_k(s)$ begins with $s$, so all valid pairs are equally likely, and the acceptance rate is their number over $2^{146}$. The proofs need there to be at most $2^{128}/3$ of them, which is a rate of at most $\frac43 2^{-20}$. A random permutation passes the same one-query test with probability $2^{-20}$, so the condition holds if the test has advantage at most $2^{-20}/3$ against AES under 126-bit keys. Over 4,000 keys we [measure](../scripts/faest/keygen.c) $1.01 \cdot 2^{20}$ tries each, which puts the number at about $2^{126}$. The theorems take the tries as independent. Our code draws them from AES in counter mode under a 256-bit seed, and the pseudorandomness of that generator is one more term.

The secret inputs of a proof are its *witness*. A witness for an address key is a valid pair $(k', X')$ and a key $J'$ with

$$y_b = f(J', r_b) + h_b \cdot X' \quad \text{for } b = 1, 2.$$

An implementation must follow three rules:

- Signing is randomized, with 128 fresh uniform bits for each signature. If they can repeat, two counters that both pass the signer's proof of work, or two parameter sets, can reveal $k$ ([Chapter 17](../17-faest-pitfalls.md#a-deterministic-signer-must-take-the-least-counter)).
- The committed witness begins with $k$, as in FAEST ([Chapter 17](../17-faest-pitfalls.md)).
- A recipient recomputes the whole address key from $z$, and so does a signer, with its own $X$ ([Chapter 17](../17-faest-pitfalls.md#a-deterministic-signer-must-take-the-least-counter)). A payer who could choose $h_1$ and $h_2$ could also spend.

In [our code](../scripts/naest/variant.py), bits are counted from the low end of the first byte, and the field is FAEST's. $H$ is 80 bytes of SHAKE128 of the label `xpub/address`, $X$, $z$ and a zero byte, with the first two bits of $J$ cleared. The zero byte is also the domain byte of FAEST's $H_0$, which hashes only 16-byte IVs, so the lengths of the inputs keep the two apart. The signer's message digest also covers the name of the form. $H$ does not, so a wallet uses one form only.

## Game and assumptions

There are any number of independent wallets, and the attacker is given every $X$. We model $H$ as a random oracle. Each input $(X, z)$ to it defines an *address* of the first wallet with that $X$. We fix one form of $f$ and one parameter set, for signers and verifiers alike.

The attacker may choose $z$, as a payer does, and adaptively request signatures on any message at any address. No $k$ is revealed. If the attacker could obtain the keys of wallets that it picks during the game, the proof of unforgeability could not replace their $X$. Guessing the attacked wallet among $W$ gives $W$ times the bound on forgery for one wallet, which with the ideal-cipher values below reaches 1 near $2^{98}$ classical queries for $W = 2^{20}$. Queries are classical, until the section on quantum attackers.

The theorems use four advantages, each for an algorithm that runs the attacker once. The first two concern AES, and the others the proof system. Random means uniform in 128 bits.

- $\epsilon_X$ bounds the advantage in distinguishing the wallets' values $X$ from random. The algorithm is given only the values under test, and runs key generation for the other wallets.
- $\epsilon_f$ does the same for the outputs of $f$, under independent keys with 126 free bits, each on two public random inputs. There is one key for each input at which $H$ is evaluated.
- $\epsilon_{\mathrm{zk}}$ bounds the advantage in distinguishing real proofs from simulated ones, given every $X$ and $J$ but no $k$.
- $\epsilon_{\mathrm{ss}}$ bounds the probability, given simulated proofs of any statements, of proving a new pair of address key and message when that key has no witness (simulation soundness).

## Unforgeability

**Theorem.** Suppose that there are at most $2^{128}/3$ valid pairs. The attacker outputs an address and a valid signature for it, on a message not signed under its key, with probability at most

$$\epsilon_{\mathrm{zk}} + 12 \epsilon_{\mathrm{ss}} + 16 \epsilon_X + 16 \epsilon_f.$$

The game follows [Balumuri, Eaton and Lamontagne](https://eprint.iacr.org/2024/945), who nest AES as NAEST does and prove their scheme secure by extracting a witness from the forger. The analysis in [FAEST's specification](https://faest.info/faest-spec-v3.0.pdf) has no efficient witness extractor. [Note 000006](../../000006-faest/README.md#security-proof) provides one for the key, though that extractor observes classical queries and is proved for FAEST's own relation. So, like the specification's Theorem 10.30, we argue from soundness, by making the attacked statement false. The difficulty is that a constant fraction of address keys still have witnesses. We show that an attacker cannot favor those.

*Proof.* Simulate all signatures, and let $p$ be the remaining probability of forgery. Toss a fair coin $\alpha$ for each wallet and $\beta$ for each address, and modify the game:

- If $\alpha = 0$, replace the wallet's $X$ with a uniform value.
- If $\beta = 1$, plant a second opening. Draw uniform $X'$ and $J'$, and have $H$ return $h_b = (f(J, r_b) + f(J', r_b)) / (X + X')$. If $X' = X$, leave $h_b$ uniform.

When both coins are 0, any witness is an accident. Let $p_{\alpha\beta}$ be the probability of a forgery at an address with coins $\alpha$ and $\beta$, and let

$$Z = p_{00} - (p_{10} + p_{01})/3.$$

We bound $Z$ from both sides. It is large because the attacker cannot see the coins, and small because each accident is at least three times as likely when one of the coins is 1.

*From below.* Two steps undo the modifications: make each $f(J', r_b)$ uniform, so that $h_b$ is too, and restore each $X$. Since $Z$ is the mean of an efficiently computable score in $[-1/3, 1]$, they change it by at most $4(\epsilon_f + \epsilon_X)/3$. The attacker's view is then independent of the coins, so every $p_{\alpha\beta}$ is $p/4$. Hence

$$Z \ge p/12 - 4(\epsilon_f + \epsilon_X)/3.$$

*From above.* Take a forgery at an address whose coins are both 0. Except with probability $\epsilon_{\mathrm{ss}}$, its key has a witness $(k', X', J')$.

1. If $X' = X$, then $X$ belongs to a valid pair. It has probability $2^{-128}$ when $\alpha = 0$, and at least three times that when $\alpha = 1$. Given $X$, the attacker's view does not depend on $\alpha$. Summed over wallets, this case has probability at most $p_{10}/3$.
2. Otherwise $(h_1, h_2)$ is exactly what planting $(X', J')$ produces. It has probability $2^{-256}$ when $\beta = 0$, and at least $2^{-254}$ when $\beta = 1$. Summed over addresses, this case has probability at most $p_{01}/4$.

So $Z \le \epsilon_{\mathrm{ss}}$, and the two bounds give the theorem. ∎

[`toy_checks.py`](../scripts/naest/toy_checks.py) checks the counting in the two cases exhaustively for a 4-bit cipher, and that it fails with too many valid pairs or without the zero bits of $J$.

## Unlinkability

**Theorem.** Let the game make $A$ further addresses, in wallets that the attacker chooses, each with a secret uniform $z$. A further address too belongs to the first wallet with its $X$. The attacker gets their keys, and requests signatures at them by index. It distinguishes this from a game with uniform strings as their keys, and all proofs simulated, with advantage at most

$$\epsilon_{\mathrm{zk}} + \epsilon_f + qA/2^{256} + A^2/2^{257}.$$

Here $\epsilon_f$ is for $A$ keys, and $q$ counts the attacker's queries to $H$ and its requests at addresses that it names by $(X, z)$.

*Proof.* Simulate the proofs. Then draw $H$'s outputs for the $A$ addresses afresh, which changes nothing unless the attacker names one of the secrets $z$ or two of them are equal. Then make each $f(J, r_b)$ uniform, which masks $y_b$. ∎

The second game does not depend on the wallets chosen, so two assignments of addresses to wallets are distinguished with at most twice this advantage.

In the unlinkability game of Balumuri, Eaton and Lamontagne the attacker chooses $z$ instead, and is not given $X$. Let it name $A$ addresses by wallet and $z$, among $W$ wallets, and make $q$ classical queries to $H$. Its advantage against the same second game is then at most $\epsilon_{\mathrm{zk}} + \epsilon_X + \epsilon_f + qW/2^{128} + W^2/2^{129}$. Simulate the proofs, make each $X$ uniform, and draw $H$'s outputs for the addresses afresh, which changes nothing unless a query contains some $X$ or two of them are equal. Then make the values of $f$ uniform, testing whether that event occurs or the attacker outputs 1. The view is now independent of every $X$, which gives the last two terms. The salt does not reduce the term $qW/2^{128}$: if wallets share a public $z$, such as an index, one guess of $X$ tests them all.

How $z$ is derived or sent is outside both theorems, and both take $k$, and the seed of key generation, to be used for nothing else. A viewing seed computed from $k$ alone would let a viewer test one guess against all the wallets that it watches, and so undo the salt. As in NAEST, stealth payments need a key encapsulation that hides its recipient.

## What stands behind the assumptions

We first bound the two advantages against the proof system, and then give all four their values for an ideal cipher.

### The proof system

[Note 000006's proof paper](../../000006-faest/faest-v3-security/paper.pdf) proves soundness and simulation for FAEST's relation and one key. Its arguments extend to our relation, many wallets and keys that the attacker chooses. We use its numbering and notation: FAEST's hashes are random oracles with $q_\ast$ queries, there are $q_s \le 2^{64}$ signatures, and the counts $\hat q_\ast$ are those of its Theorem 4.8. The digest $\mu$ is $H_2^0$ of the whole address key and the message, and $\hat q_H$ counts the inputs at which $H$ is evaluated.

**Proposition.** For either form, with FAEST's fast or small parameters and tables,

$$\epsilon_{\mathrm{ss}} \le \epsilon_{\mathrm{snd}} + \epsilon_{\mathrm{amb}} + \frac{\hat q_{20}^2/2 + \hat q_{20} \hat q_{21}}{2^{256}} + \frac{q_s \hat q_{21}}{2^{1088}} + \frac{q_s \hat q_{22}}{2^{448}},$$

with $\epsilon_{\mathrm{snd}}$ from Theorem 4.3 and $\epsilon_{\mathrm{amb}}$ from Lemma 4.4. Suppose also that there are at most $2^{128}/3$ valid pairs, and put

$$\epsilon' = \epsilon_{\mathrm{hyb}} + \epsilon_{\mathrm{bad}} + 4\epsilon_X + \frac{\hat q_{20}^2}{2^{257}} + \frac{\hat q_H^2}{2^{513}},$$

with $\Gamma$, $\epsilon_{\mathrm{hyb}}$ and $\epsilon_{\mathrm{bad}}$ from Lemma 4.6 at our witness length. An efficiently decidable event that has probability $p$ with simulated proofs has probability at most $\Gamma(p + \epsilon')$ with real ones. Hence $\epsilon_{\mathrm{zk}} \le \Gamma - 1 + \Gamma \epsilon'$. The algorithm behind this $\epsilon_X$ makes at most $q_3 + 6(q_5 + 312(q_s + 1))$ further AES calls.

*Proof.* *Constraints.* They are homogeneous of degree 7, as in Lemma 5.2, and the witness begins with $k$. The bit constraints force a solution into bits, and four linear constraints, lifted by 6, clear the first two bits of $k$ and $J$. Lemma 5.4 applies to the key schedules of $k$ and, in the AES form, of $J$. Lemma 5.5 holds for any bit lists as input, output and round keys. We apply it under $k$ with input $\mathrm{salt}(X)$ and output $X$, and under $J$ with input $r_b$ and output $y_b + h_b \cdot X$. In the EM form the last two calls have the round keys of $r_b$, input $J$ and output $y_b + h_b \cdot X + J$. These are bit lists, because the salt and the product with a public $h_b$ are linear in the bits of $X$. So the constraints vanish on the signer's values, and have no solution if the address key has no witness. The witness has at most 2,560 bits and there are at most 2,964 constraints ([`test.c`](../scripts/faest/test.c)), within the limits of Lemma 4.1.

*Soundness.* In the proof of Theorem 4.3, sample $H_2^0$ lazily too. Call a query to $H_2^2$ linked only if, in addition, the $\mu$ in its $z_1$ was at the time of $z_1$ the answer to exactly one query, and the key in that query has no witness. Rounds 2 and 3 use that key. The third term bounds a fresh answer of $H_2^0$ that equals an earlier one, or the $\mu$ of an earlier query to $H_2^1$. Outside that event the forgery's queries are linked, and its $\mu$ was not signed. The last two terms are the event *chain* of Theorem 4.8, outside which the verifier reads no programmed point. Lemma 4.4 does not depend on the key.

*Simulation.* The proof of Lemma 4.6 uses the witness only through the two facts above: it satisfies the constraints and begins with $k$. Three things change. The hidden points of two wallets coincide with the probability given there for *dup*, since $d$, the witness plus the pad, is uniform. A new flag is set if two requests that differ in key or message have the same $\mu$, or two addresses have the same key, which gives the last two terms of $\epsilon'$. And *Key* is the event that a candidate is a valid key for the wallet of a signature that its query points to, by the IV for $H_5$ and by $\mu$ for $H_3$. To bound its probability $p$, toss the coins $\alpha$, and score 1 or $-1/3$ as the wallet of the first valid candidate has $\alpha = 0$ or 1. The mean score is at most 0 by case 1 above, and is $p/3$ once each $X$ is restored. So $p \le 4\epsilon_X$. The bound on $\epsilon_{\mathrm{zk}}$ follows from an event and its complement. ∎

Soundness is statistical in the AES form, and uses almost-injectivity (Assumption 3.5) once in the EM form. The term $\epsilon_{\mathrm{hyb}}$ is the multi-key security of AES in the tree of seeds (Assumption 3.3). With $\eta = 0$, $\Gamma - 1 \le q_s/2^{114}$. Unlinkability pays that term. Unforgeability pays only the factor, since its first step gives the bound $\Gamma(\epsilon' + 12 \epsilon_{\mathrm{ss}} + 16 \epsilon_X + 16 \epsilon_f)$.

The term $4\epsilon_X$ is there because this proof system hides the witness only from someone who cannot guess its first 128 bits. Whoever learns a wallet's $k$ can recognize its signatures, even without $z$.

### Values for an ideal cipher

AES's pseudorandomness under 126-bit keys bounds $\epsilon_X$, since a reduction can run key generation on its samples. But that argument takes about $2^{20}$ keys for each wallet, each on one random salt, and shows no gain from the salt. About $W$ of the keys of $W \ge 2^{20}$ wallets share each salt, so for $q$ queries the assumption's value is about $qW/2^{126}$, and the bound on forgery below would reach 1 near $2^{100}$ queries for $2^{20}$ wallets. The gain can be proved for an ideal cipher.

**Lemma.** Let AES be an ideal cipher, with $q$ classical queries.

(a) Let there be $W$ wallets, with $q + W \le 2^{126}$, and let $d$ be the mean number on the most common salt among $W$ uniform values. Then $\epsilon_X \le (1.001 qd + 4W^2)/2^{126}$. Some query and its answer form a valid pair with a wallet's $X$ with probability at most $\epsilon_X + qd/(2^{128} - q)$.

(b) Let there be $A$ keys for $f$, with $q, A \le 2^{122}$, and let $m$ be the mean of the largest number of equal values among $2A$ uniform inputs or among $2A$ uniform outputs. Then $\epsilon_f \le (cqm + 2A)/2^{126}$, with $c = 1.04$, or $1.27$ in the EM form. This holds even if the algorithm is also given $A$ further independent keys, one for each pair of inputs, with their values of $f$. So the calls that planting makes under the addresses' own keys are not counted in $q$.

*Proof.* Put $n = 2^{128}$ and $K = 2^{126}$. Let $Q$ be the cipher entries queried, each query giving a new one. Reveal the hidden keys at the end, as independent dummies in the ideal world. If each good transcript is at least $1 - \phi$ times as likely in the real world, with $\phi \ge 0$, the advantage is at most $\Pr[\mathrm{bad}] + E[\phi]$ in the ideal world. This is the expectation method of [Hoang and Tessaro](https://eprint.iacr.org/2016/578).

(a) Only queries under keys with two zero bits matter. Let $s_i = \mathrm{salt}(X_i)$. A transcript is bad if two $k_i$ are equal, or $Q$ has an entry under $k_i$ with input $s_i$ or output $X_i$. An entry matches at most the wallets of one salt on the side that the attacker chose, and $W/(n - q)$ in expectation on the other. So $\Pr[\mathrm{bad}] \le (W^2/2 + qd + W/3)/K$.

Let $N$ be the number of valid pairs, and $V$ the event that every $(k_i, X_i)$ is valid. A good transcript has real probability $\Pr[Q] \Pr[V \mid Q]\, E[N^{-W} \mid Q, V]$ and ideal probability $\Pr[Q]\, (nK)^{-W}$. The middle factor is at least $n^{-W}$, and by Jensen's inequality the last is at least $E[N \mid Q, V]^{-W}$. A key with $j$ fixed entries, $a$ of them with a salt as input, has at most $1 - a/2^{20} + j/(n - j)$ further valid pairs in expectation. Hence $E[N \mid Q, V] \le K + u + W + 1/3$, where $u$ is the number of valid pairs in $Q$ less $2^{-20}$ times the number of forward queries at salts. Take $\phi = W(\max(u, 0) + W + 1/3)/K$.

In the ideal world a forward query at a salt is valid with probability at most $2^{-20}(1 + j/(n - j))$, a key has $2^{20}$ salts, and an inverse query is valid with probability at most $1/(n - q)$. So $u$ is at most $2/3$ plus a martingale of variance at most $q/2^{20} + 2/3$, and $E[\max(u, 0)] \le \sqrt{q}/2^{10} + 3/2$. Add the terms, with $W \sqrt{q} \le (q + W^2)/2$ and $d \ge 1$. For the last claim, a query in the ideal world gives a valid pair with probability at most $1/(n - q)$ for each wallet on one salt.

(b) Put the $2A$ calls under the further keys in $Q$ first. Each value under test fixes one cipher entry. A transcript is bad if such an entry shares its key, and its input or output, with another or with one in $Q$. Otherwise each entry has probability at least $1/n$ given the rest, so $\phi = 0$. Before the first query, a coincidence has probability at most $7/(4K)$ among the four entries on one pair of inputs, and $2/(nK)$ for each of fewer than $6A^2$ other pairs of entries, which is below $2A/K$ in all. In the AES form a query matches at most $m$ entries in expectation on the chosen side and $2A/(n - q - 2A)$ on the other, and then has the hidden key with probability $1/K$. In the EM form its key $r$ matches at most $m$ entries in expectation, and for each the chosen side agrees with probability at most $1/K$ and the other with at most $1/(n - q - 2A)$. ∎

Part (a) is tight when $qd$ is the larger term. A search at the most common salt finds a valid key at the rate $\frac54 d/2^{126}$, because each $X$ has its own key and a quarter of another on average, and either spends. Our [test](../scripts/naest/toy_checks.py) on a 20-bit cipher confirmed this rate. The rate for NAEST is $2W/2^{128}$. The table, computed by [`variant.py`](../scripts/naest/variant.py), lists the $q$ where the expected number of keys found hits 1. The lemma's bound on finding one, with the salt, reaches 1 less than 0.1 bit earlier.

| Wallets | $d$ | With the salt | NAEST |
|--|--:|--:|--:|
| $2^{20}$ | about 9 | $2^{122.5}$ | $2^{107}$ |
| $2^{30}$ | about 1,200 | $2^{115.5}$ | $2^{97}$ |

The gain is at most the work of key generation. A separate 128-bit salt would remove the remaining loss and the search at key generation, for a fourth AES call. The wallet value is then $(X, s)$, with $s$ uniform and $X = \mathrm{AES}_k(s)$. The address key has three commitments $y_b = f(J, r_b) + h_b \cdot X + g_b \cdot s$, and grows to 192 bytes. The proof carries over. The coin $\alpha$ replaces both $X$ and $s$, and there are exactly $2^{254}$ valid triples $(k, X, s)$, so case 1 has the ratio 4. Planting draws $(X', s', J')$, and takes each $(h_b, g_b)$ uniform on the line $h_b (X + X') + g_b (s + s') = f(J, r_b) + f(J', r_b)$, or uniform if $(X', s') = (X, s)$. Case 2 then compares $2^{-768}$ with $2^{-382} \cdot 2^{-384}$, again a ratio of 4. The argument of part (b) gives $\epsilon_X \le 1.01 (q + 1)/2^{126}$ for up to $2^{60}$ wallets and $q \le 2^{126}$. By the size formula a signature has 1,360 more bytes with the fast parameters. We have not implemented this version.

### Levels

Give each advantage its ideal-cipher value, from the lemma and from Theorems A.1 and A.5 of note 000006. These are heuristic values, since the reductions evaluate the AES circuit. Allow $2^{64}$ signatures and $q$ queries to each oracle and to AES, and count the reductions' own AES calls. With the fast parameters the bounds reach 1 at these $\log_2 q$ ([`variant.py`](../scripts/naest/variant.py)). The two forms differ by at most 0.1. In the first column $\epsilon_f$ is for $q + 2^{64} + 1$ keys. The reductions make about $2^{80}$ AES calls of their own, so the bounds have a floor: for $q$ up to $2^{76}$ the first stays near $2^{-40}$, $2^{-38}$ and $2^{-31}$ in the three rows, and the second about two bits lower.

| Wallets | Unforgeability | Unlinkability, $2^{40}$ addresses |
|--|--:|--:|
| 1 | 117.6 | 120.7 |
| $2^{20}$ | 116.5 | 117.8 |
| $2^{30}$ | 110.2 | 110.8 |

## Quantum attackers

Let the attacker query AES and all hash functions in superposition, and request signatures classically. Neither proof above rewinds the attacker or observes its queries. The counting in both cases of the first proof holds for each fixed table of $H$, and the coins are read only at the forged address. So both theorems hold, with each advantage taken against quantum algorithms that look up classical tables in superposition and have random oracles of their own, for $H$, FAEST's hashes and the coins of each address. As in note 000006, $2Q$-wise independent functions can replace these for $Q$ queries in all, the reduction's included, at $\tilde O(Q)$ work for each. In the theorem on unlinkability, the term $qA/2^{256}$ becomes $8q^2A/2^{256}$, by Lemma A.11 of note 000006.

The form of $\epsilon_f$ depends on who chooses $z$. Suppose that forgeries count only at $A$ addresses whose $z$ are fixed before any query to $H$, as in watch-only use when the owner draws the viewing seed and accepts only the first $A$ addresses from it. Then we plant only there, and $\epsilon_f$ is for $A$ keys. The same holds for unlinkability, whoever chooses the other $z$. For a forger who chooses $z$, it is the advantage given superposition access to a function that maps each $(X, z)$ to $(r_1, r_2, f(J', r_1), f(J', r_2))$, with independent $r_1$, $r_2$ and $J'$, against a uniform function.

### The proof system under quantum queries

We follow the proof of Theorem 7.2 of note 000006, and take its terms at our witness length. There are $W$ wallets, at most $q_{\mathrm{rep}}$ requests have the same key and message, and $M \ge 1$ is a parameter. That proof leaves a simulator that uses $k$ only to test candidate keys in queries to $H_5$. To remove the tests for all wallets at once we use a second block, as in its Remark 7.9. For each wallet let $a$ be uniform among the blocks that are not salts, and let $t = \mathrm{AES}_k(a)$. These values exist only in the proof.

- $\epsilon_t$ bounds the advantage in distinguishing the wallets' $(X, a, t)$ from the same with random $X$ and $t$.
- $\delta$ is the probability that, for some wallet, another key is valid for $X$ and maps $a$ to $t$. Like almost-injectivity, a bound on it is not efficiently falsifiable.
- $\epsilon_{\mathrm{mu}}$ bounds the absolute advantage against AES under many keys in one level of the tree of seeds (Assumption 3.3). The terms $r_2$ and $r_5$ below keep note 000006's names and are not blocks of the address key; $r_2$ assumes that one field of a signature is hard to guess (Definition 7.1).

**Proposition.** We have $\epsilon_{\mathrm{ss}} \le \epsilon'_{\mathrm{fs}} + \epsilon_{\mathrm{amb}} + \epsilon_{\mathrm{pre}}$, where $\epsilon'_{\mathrm{fs}}$ is $\epsilon_{\mathrm{fs}}$ with $q_{20} + q_s + 1$ added to $Q_1$, and so to $Q$. If signing is randomized and there are at most $2^{128}/3$ valid pairs, then

$$\epsilon_{\mathrm{zk}} \le \epsilon_{\mathrm{sim}} + \delta + \epsilon_t + \epsilon_X + W/2^{129},$$

$$\epsilon_{\mathrm{sim}} = \epsilon_\mu + \frac{10 q_H^3}{2^{512}} + \frac{8 q_{\mathrm{rep}} q_3^2 + q_s}{2^{128}} + \delta_M + \delta_\bot + 2 r_2 + 2 r_5 + n_{\mathrm{h}} \epsilon_{\mathrm{mu}} + \gamma - 1.$$

Here $\epsilon_\mu$ prices two different requests that share the digest $\mu$, $n_{\mathrm{h}}$ counts the levels of the tree that are replaced, and $q_H$ counts the game's queries to $H$ too. The algorithm behind $\epsilon_t$ makes $4M$ further AES calls for each query to $H_5$.

*Proof.* *Soundness.* Lemma 7.7 holds for each address key without a witness, by the constraints part of the first proposition. In Lemma 7.8, add $H_2^0$ to the compressed oracles. The property now also holds on a collision of $H_2^0$, and each chain starts at a point $\mu = H_2^0(\text{key}, \text{message})$ whose key has no witness. A new answer of $H_2^0$ completes the property only if it equals a stored answer or the $\mu$ of a stored input to $H_2^1$, which has probability at most $Q/2^{256}$. For the other oracles the stored chain is unique and fixes the key. A forgery whose $\mu$ was signed is a collision. The terms $\epsilon_{\mathrm{pre}}$ and $\epsilon_{\mathrm{amb}}$ do not depend on the key.

*Simulation.* Pass through the games $G_0$ to $G_5$ for all wallets together, and add up the changes in the probability of an event.

- Stop if two requests that differ in key or message share $\mu$. This costs $\epsilon_\mu$.
- Give the signers private coins. Draw the values $\rho$ in advance, $q_{\mathrm{rep}}$ for each $\mu$, and independent coins for each key, $\mu$ and distinct $\rho$. The signers read these, and in the real game $H_3$ returns them at those inputs, for every key. Given the coins and which $\rho$ are equal, an input has that form with probability at most $q_{\mathrm{rep}}/2^{128}$. Lemma A.11 prices making $H_3$ independent of the coins.
- Answer a repeated $(\mu, \rho)$ with the earlier signature. This changes nothing unless two addresses share a key, which is a collision in 512 bits of $H$ (Lemma 7.4).
- Stopping when $M + 1$ signatures share an IV costs $\delta_M$, and stopping when the counters run out costs $\delta_\bot$. The two resamplings move the square root of the probability by at most $r_2$ and $r_5$.
- Each level of the tree costs $\epsilon_{\mathrm{mu}}$, and the passages from distinct to independent blocks cost $\gamma - 1$ in all.
- $G_4$ and $G_5$ agree unless the pad on $k$ is zero in some signature, which has probability at most $q_s/2^{128}$.

In $G_5$ each $k$ occurs only in tests $k' = k$, for the wallet of a signature. A candidate that passes gives the witness, with the known $X$ and $J$. Test instead that $k'$ is valid for $X$ and maps $a$ to $t$, which costs $\delta$. Make every $X$ and $t$ random. Now some key passes with probability at most $W/(3 \cdot 2^{128})$, since a random $X$ has at most $1/3$ valid keys on average. Drop the tests, and restore each $X$. The simulator that remains uses only the address key and the message. ∎

### Quantum values for an ideal cipher

The notation is that of the first lemma, with $n = 2^{128}$ and $K = 2^{126}$.

**Lemma.** Let AES be an ideal cipher, with $p$ quantum and $c$ classical queries, and put $P = (16p^2 + 2c)/K$.

(a) For $W \le 2^{59}$ wallets, $\epsilon_X$ and $\epsilon_t$ are at most $(d + 1)P + W/2^{63}$, and $\delta \le W/2^{123}$.

(b) For $A$ keys, $\epsilon_f \le 2mP + A/2^{127} + A^2/2^{252}$.

(c) For $u$ superposition queries to the function above, $\epsilon_f \le 36 \sqrt{u^3 P/n} + 514 P$, with $p + u$ in place of $p$.

*Proof.* As in Theorem A.12 of note 000006, draw the ideal world and independent dummy keys, and program the cipher so that the values under test are right for those keys. Lemma A.11 compares this with the ideal world, and it remains to compare it with the real one. In (a) and (b), leave the cipher alone if the programmed entries clash.

(a) Call it a clash if two keys, two of the $a$, or two of the $X$ and $t$ are equal, which has probability at most $2W^2/K$. Otherwise an entry changes only under the key of a wallet that has its input as salt or $a$, or its output as $X$ or $t$. That is at most $d + 1$ wallets on average, each with probability $1/K$. A consistent tuple of cipher, keys and values is at least $(K/N)^W$ times as likely in the real world. Each key has one valid pair on average, with variance at most 1, so $E \max(N - K, 0) \le \sqrt{K}/2$, and programming adds at most $4W$ pairs. The distance is at most $2W^2/K + W(\sqrt{K}/2 + 4W)/K \le W/2^{63}$. For $\delta$, program only one wallet's $X$. Each other key then passes with probability $1/(n(n - 1))$. The real probability is at most twice that unless $N < K/2$, which has probability at most $4/K$.

(b) Two programmed entries with one cipher key and the same input or output occur with probability at most $2A/n + 4A^2/(Kn)$. Otherwise the real world is at least as likely, and an entry changes with probability at most $2m/K$ on average.

(c) Condition each value of the function on $r_1 \ne r_2$ in both worlds and, in the AES form, on distinct outputs in the ideal one. This costs at most $24u^2/n \le P$, by Lemma A.11. Then fix the cipher, and replace the function by one that sends each input to one of $A$ samples at random, in both worlds. By Corollary 7.5 of [Zhandry](https://eccc.weizmann.ac.il/report/2012/140/), the output distribution moves by less than $27u^3/A$ in the sum of absolute differences, so a probability moves by half of that each time.

Call one of the $2A$ entries *clear* if no other has its cipher key and its input or output. Program the clear entries, and recompute the other values from the programmed cipher. This is exactly the real world: permuting the outputs under one cipher key preserves their law and the set of clear entries, so the programmed cipher is uniform given the keys and inputs. Apply Lemma A.11 to the cipher and the table of samples as one function. Given both, a cipher entry or a sample changes with probability at most $\epsilon$, whose mean is at most $4m'/K$. Here $m'$ bounds the mean of the largest multiplicity among the $r_b$, and among the values. A block occurs $j$ times with $E e^{sj} \le \exp(2A(e^s - 1)/n)$, so $m' = 3A/n + 128$ serves, by $s = 3/4$. The sum is $27u^3/A + 12AP/n + 513P$. Round $\sqrt{27u^3n/(12P)}$ up to get $A$. ∎

### Quantum levels

Take these values, and those of Theorems A.14, A.15 and A.18 of note 000006 for the tree, almost-injectivity and the guessed field. They are heuristic in the same sense as above. Allow $q$ quantum queries to each oracle and to AES, count the reductions' AES calls but not their lookups, oracles or runs of the prover, and let no message be signed twice under one key. With $2^{40}$ signatures, $2^{40}$ addresses, and AES in the tree secure under many keys, the bounds reach 1 at these $\log_2 q$ ([`quantum.py`](../scripts/naest/quantum.py)). The forms and parameter sets differ by at most 0.1. For $q$ up to $2^{35}$ the bounds on forgery stay near $2^{-42}$, $2^{-39}$ and $2^{-29}$, from $\delta_M$ at $M = 1$ and the terms $W/2^{63}$.

| Wallets | Unforgeability, fixed $z$ | Unlinkability |
|--|--:|--:|
| 1 | 57.3 | 57.8 |
| $2^{20}$ | 56.5 | 56.9 |
| $2^{30}$ | 53.2 | 53.5 |

At $2^{64}$ signatures the entries fall by less than one. At $2^{40}$ signatures FAEST-128s has 57.4 with further blocks, by Remark 7.9, and 54.7 without them, the 55 of [Appendix J](j-measurements.md#tightening-faests-bounds). If the values for the tree and the guessed field come from security under one key, all entries are 48 at $2^{20}$ signatures and 38 at $2^{40}$, as for FAEST. If $\epsilon_X$, $\epsilon_t$ and $\epsilon_f$ also come from one wallet and one key, by hybrids over the wallets and the addresses, the two columns are 38.5 and 40.5 at $2^{20}$ signatures, and about 38 at $2^{40}$. If one message is signed $2^{40}$ times, the first entry is 42.5.

**Payers.** An answer of $H$ takes two queries to the function and four to AES. With $q$ also counting the addresses at which signatures are requested, part (c) gives 44.6 for a forger who chooses $z$. The entries would be 56 to 53 if $\epsilon_f$ had the value of a search for one key. A tight value is an open problem. [Balumuri, Eaton and Lamontagne](https://eprint.iacr.org/2024/945) treat a similar scheme by measuring and reprogramming a query, which loses a factor $(2q + 1)^2$.

**Without $\delta$.** For one wallet, let a candidate pass if it is valid for $X$ and selected at random, as in Lemma 7.6. Given $X$, the key is uniform among its valid keys, so forgery in $G_5$ is at most 258 times as likely as in this game. The coin argument applies to it, since the game depends on the wallet only through $X$, and no candidate passes if the forged address key has no witness. Forgery then has probability at most $\epsilon_{\mathrm{sim}} + 258(12 \epsilon_{\mathrm{ss}} + 16 \epsilon_X + 16 \epsilon_f)$, which gives 52.4 with fixed $z$.

For unlinkability, take $M = 1$, so that only the attacker's queries are tested. Apply Theorem 1 of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) to $H_5$, as a function of the query and the signatures so far, punctured where the candidate is valid. A valid key is found with probability at most $4\epsilon_X$, as in the first proposition. So $\epsilon_{\mathrm{zk}} \le \epsilon_{\mathrm{sim}} + 4\sqrt{(q_5 + 1)\epsilon_X}$, which gives 37.9 for one wallet.

## Measurements

Chapter 16's table uses FAEST's fast parameters (128f). The small ones (128s) give:

| NAEST version | Bytes | Sign (ms) | Verify (ms) |
|-----|--:|--:|--:|
| Two calls | 5,386 | 4.9 | 3.5 |
| Two calls, EM | 4,346 | 3.4 | 2.4 |
| Three calls | 6,266 | 5.5 | 4.0 |
| Three calls, EM | 5,666 | 4.3 | 3.0 |

In portable code, a full block of these signatures takes 20 to 25 seconds to verify, against 2.4 to 2.7 with the fast parameters. [`measure.py`](../scripts/faest/measure.py) produces the NAEST rows of both tables and these times, by the method of [Appendix J](j-measurements.md#how-we-measured), and times our variant.

The EM forms are ours. They use FAEST-EM's commitments and parameters, and EM for each call with a public input. In the three-call NAEST, that is the call under $k$. In our variant, the salt makes that call's input hidden, but the calls under $J$ have public inputs, and the sizes come out equal. The salt alone would enlarge NAEST's EM forms, though not its plain ones.

The estimate of a minute for key generation is for a 100 MHz microcontroller without AES hardware. A try takes three encryptions and one key schedule, which is about 5,600 cycles by the counts of [Adomnicai and Peyrin](https://eprint.iacr.org/2020/1123) for the Cortex-M4 ([`variant.py`](../scripts/naest/variant.py)).

## Two remarks on NAEST itself

**Linking.** In the three-call version, every payment to a stealth address encrypts the same public $X$. If $M$ of its address keys are on chain, one guess of $J$ tests them all, and an attacker links one of them in $2^{128}/M$ work. Our per-output inputs $r_b$ prevent this.

**Accounts.** The authors sketch a deeper form of the two-call version, in which each account has its own viewing key $\mathrm{AES}_X(x_i)$. If the input $x_i$ is public, it links the account's spends. If it is hidden and unconstrained, the account's viewer can pick any $k$, solve for $x_i$ with one decryption, and spend. Their three-call version gives each account its own seed for $J$, and has neither problem.

[`toy_checks.py`](../scripts/naest/toy_checks.py) runs both attacks on a 20-bit cipher.

---

[Contents](../README.md#contents)
