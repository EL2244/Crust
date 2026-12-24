# Lower bounds on seeds

The six lower bounds proved on this page are about producing a seed for each view of a chain when signatures, as with ML-DSA, are not unique. They are put to use in [What uniqueness buys](../../ideas/seeds/seeds.md), [Varve](../../ideas/seeds/varve.md) and [its rival forms](../../ideas/seeds/seed-forms.md). The numerical results come out of [one script](../../code/calc/bounds/seeds.py), and the Lean files are kept in [one folder](../../lean/LowerBounds/Seeds).

Under threshold BLS the signature on a view number is unique, and that is enough for one fixed key to give every view a seed. ML-DSA signatures are not unique, and a seed needs another source. Each bound below governs a class of simple replacements and identifies the premises by which a design can escape that class. The bounds make no hardness assumption. Corruption is taken to be static everywhere, in the prose and in Lean alike.

The setting has $`N`$ parties, at most $`f`$ of them corrupt, and the seed of a view is opened by any $`T`$ votes, where $`f \lt T \le N`$. Typically $`N = 3f + 1`$ and $`T = N - f`$. When numbers come in threes, they are for $`N = 25, 37, 100`$, and the values are taken to be 32 bytes. In the Lean files $`T`$ appears as `q` and a view is called a round, and Theorem 2 there uses `m`, `t`, `k` for $`V`$, $`m`$, $`\lambda`$. Other symbols have meaning only inside the section where they appear.

The table shows, bound by bound, how to leave each class and how the bound is checked.

| Section | Says | Way round | Evidence |
|-|-|-|-|
| [Low degree](#low-degree-runs-out) | polynomials of degree $`D`$ in a fixed state run out | rounding, hashing, a hard group | Lean |
| [Hashes alone](#hashes-alone-need-a-supply) | the set-up's states and hash answers hold about $`0.85\lambda`$ bits per view | exponentially many shared keys, algebra, dealing as the chain runs | Lean |
| [Pins](#when-every-share-needs-a-pin) | public data and $`T - f`$ shares fix the seed | hiding or binding against bounded attackers | Lean |
| [Set-up](#the-set-up-pays-for-each-view) | the set-up carries $`N - T`$ values per view | shared keys, a hard problem | Lean |
| [Left out](#a-set-up-leaves-f-honest-parties-out) | if silent parties are left out, so are $`f`$ honest ones, and one vote opens the seed | encrypted shares, late shares, waiting, a bound on delay | Lean |
| [Late vote](#a-late-vote-holds-f--1-values) | a late party's vote, judged alone, holds $`f + 1`$ values | proofs, vouchers, a check that waits | Lean |

## Low degree runs out

The first candidate imitates BLS. The parties hold one fixed shared state and, in each view, release a public function of it. For a function that is a polynomial of low degree, it does not take long before each release is a linear combination of earlier ones.

**Theorem 1.** Let the states of all parties together be $`L`$ elements of a field, and let each view release public polynomials of degree at most $`D`$ in them. Call a view *old* if each of its values is a fixed linear combination of values released before. Then at most $`\binom{L + D}{D}`$ views are not old.<sup>[Lean](../../lean/LowerBounds/Seeds/Statement/Short.lean)</sup>

*Proof.* Read each released value as a function of the state. All of them lie in the span of the monomials of degree at most $`D`$, of which there are $`\binom{L + D}{D}`$. A view that is not old raises the dimension of the span of the releases so far. $`\square`$

Linear algebra produces the values of an old view before that view is reached. Every exact linear scheme falls under the bound at $`D = 1`$, and none lasts beyond $`L + 1`$ views. The bound rises steeply with the degree, to $`2^{61.9}`$ views at $`L = 100{,}000`$ and $`D = 4`$.<sup>[computed](../../code/calc/bounds/seeds.py)</sup> Multiplying shared values, though, takes interaction or spare parties. In the rationals, one element's powers $`1, s, \dots, s^D`$ reach this count, and they never run out when the degree has no bound.<sup>[Lean](../../lean/LowerBounds/Seeds/Witness/Short.lean)</sup> Linear dependence is all the count sees: a view that is not old may still be predictable, as these powers are.

One exit from this class is high degree, obtained from rounding, from a hash, or, as BLS does, from exponentiation in a group. Fresh noise and a changing state are two more exits. Hashing is the topic of the next section.

## Hashes alone need a supply

Seeds may instead be computed by hashing. If few parties read a hash value, some quorum misses it and it can have no effect on the seed. If many parties read it, a random coalition probably contains one of its readers. The set-up's entropy is then the seed's only cover, and every view eats into it.

**The model.** A set-up leaves each party a state. Let $`\Sigma`$ be all states, together with the oracle points that the set-up read and their answers. In view $`u`$ each party reads points of a random oracle, from a part of the domain that no other view uses. Then the parties exchange messages, and the parties outside any set $`A`$ of $`f`$ parties compute a value $`\chi_u(A)`$ with no further call. A point is *wide* if more than $`f`$ parties read it. The conditions and their reasons:

- *Fixed readers.* The points that a party reads depend on its state, on earlier public outputs and on answers so far, and not on messages of the view. This excludes a hash evaluated in MPC, and hashes of values just received. All parties follow the protocol, so a check that honest runs pass can be left out, a hash of a shown key can move to the party that shows it, and a last hash of the opened value can be dropped.
- *One view for each point.* A point read in two views carries state: a dealer can publish shares for the next view under a pad that the receiver reads again.
- *No state between views* beyond the set-up's states and public outputs. Private coins count as points that one party reads.
- *The coalition* $`C`$ is a uniform set of $`f`$ parties. It follows the protocol, computes without bound and reads only the points that its own code reads. Unbounded computation excludes seeds that rest on a hard problem, BLS among them.

**Theorem 2.** Suppose that in each of $`V`$ views (a) the parties read at most $`m`$ points that the set-up did not read, and the values $`\chi_u(A)`$ differ with chance at most $`1/(40m)`$; (b) the mean number of wide points is at most $`\binom{N}{f} / (10 \binom{N - f - 1}{f})`$; (c) from its states, all it saw in earlier views and its reads in this view, $`C`$ guesses the seed with chance at most $`2^{-\lambda}`$, in the runs that delay a fixed set $`A_0`$ of $`f`$ parties, where what it saw includes each seed and public output. Then $`\Sigma`$ has at least $`V(0.85\lambda - 1.2)`$ bits of entropy.<sup>[Lean](../../lean/LowerBounds/Seeds/Statement/Stock.lean)</sup>

*Proof.* Delay the messages of a fixed set $`A_0`$ of $`f`$ parties, so that the seed is $`\chi_u = \chi_u(A_0)`$. Let $`W_u`$ be what $`C`$ knows when it guesses in view $`u`$.

*Step 1: $`\Sigma`$ and $`W_u`$ nearly fix the seed.* Fix both. The points of the view that neither the set-up nor $`C`$ read still have independent answers, and a decision tree that reads at most $`m`$ of them computes $`\chi_u`$. Redraw the answer at one point $`x`$, and suppose that all quorums agree before and after, on different seeds. If at most $`f`$ parties read $`x`$, put them in a set $`A`$. The parties outside $`A`$ read the same points with the same answers both times, so $`\chi_u(A)`$ does not change, which is a contradiction. So $`x`$ is wide, and no party of $`C`$ reads it. The influence of $`x`$ is therefore at most twice the chance $`\delta'`$ of disagreement, plus the chance that $`x`$ is wide and unread by $`C`$. The inequality of [O'Donnell, Saks, Schramm and Servedio, 2005](https://arxiv.org/abs/cs/0508071), Theorem 3.1, bounds the chance that two independent draws give different seeds by the sum of the influences, each weighted by the chance that the tree reads the point. This sum is at most $`2m\delta'`$ plus the mean number of wide points unread by $`C`$. A set of more than $`f`$ readers misses a uniform $`C`$ with chance at most $`\binom{N - f - 1}{f} / \binom{N}{f}`$. On average the sum is at most $`0.05 + 0.1`$. So the seed equals its likeliest value $`o(\Sigma, W_u)`$ with chance at least $`0.85`$.

*Step 2: one view costs information.* Let $`\gamma(W_u)`$ be the largest chance of a seed given $`W_u`$ alone. The coalition can guess that value, so $`\gamma`$ has mean at most $`2^{-\lambda}`$. Let $`a(W_u)`$ be the chance of the event $`\chi_u = o`$ given $`W_u`$. If $`\Sigma`$ and $`\chi_u`$ were independent given $`W_u`$, this event would have chance at most $`\gamma`$. Data processing for this one event, and then Jensen's inequality with the weights $`a`$, give the next line, where $`\bar{a} \ge 0.85`$ is the mean of $`a`$.

```math
I(\Sigma; \chi_u \mid W_u) \ge \mathbb{E}\left[a \log_2(1/\gamma)\right] - 1 \ge \bar{a}(\lambda + \log_2 \bar{a}) - 1 \ge 0.85\lambda - 1.2 .
```

*Step 3: views add.* What $`C`$ knows after view $`u`$ includes $`W_u`$ and $`\chi_u`$. The chain rule bounds the sum of these terms over all views by the entropy of $`\Sigma`$. $`\square`$

Each view uses up 107.6, 162.0 and 216.4 bits at $`\lambda = 128`$, $`192`$ and $`256`$.<sup>[computed](../../code/calc/bounds/seeds.py)</sup> The oracle answers the set-up read are counted in this entropy, so the bound is a limit on the set-up's work, not on what the parties store. Step 1 needs (b) only to bound by $`1/10`$ the mean number of wide points that $`C`$ does not read, and Lean proves the theorem under (b) and under this weaker premise. Under the weaker one, a public hash read by all parties costs nothing.<sup>[Lean](../../lean/LowerBounds/Seeds/Witness/PublicHash.lean)</sup> A supply of dealt values meets all the premises with four parties, however many views there are.<sup>[Lean](../../lean/LowerBounds/Seeds/Witness/Stock.lean)</sup>

Having many wide points is the chief exit from the class. Pseudorandom secret sharing ([Cramer, Damgård and Ishai, 2005](https://www.iacr.org/archive/tcc2005/3378_342/3378_342.pdf)) hands one key to each set of $`N - f`$ parties. Every coalition is missing one key, and a set-up done once covers all views. Within the model, four parties with four wide points in each view need zero entropy, because in it a coalition reads only what its code reads and keys cost nothing.<sup>[Lean](../../lean/LowerBounds/Seeds/Witness/Stock.lean)</sup> The ratio $`\binom{N}{f} / \binom{N - f - 1}{f}`$ takes the values 84, 685 and $`4.1 \cdot 10^7`$ and grows like $`(27/16)^f`$. The theorem applies to counts of wide points under a tenth of the ratio: 8.4, 68.5 and 4.0 million wide points, rounded down.<sup>[computed](../../code/calc/bounds/seeds.py)</sup> If the parties keep to the protocol, this threshold is tight to within a factor $`10 \ln \binom{N}{f}`$. When keys are assigned to random sets of $`f + 1`$ parties, every quorum holds all of them. A family of such sets, of size $`\ln \binom{N}{f}`$ times the ratio, exists that leaves each coalition short of a key: about 1,170, 14,600 and $`2.5 \cdot 10^9`$ keys.<sup>[computed](../../code/calc/bounds/seeds.py)</sup> This is the family of [Micali and Sidney, 1995](../../references.md#ms95). Taking complements gives a covering design, and the same ratio is a lower bound on the least size of such a design ([Benhamouda et al., 2021](https://eprint.iacr.org/2021/1223), Section 3.3).

Some other designs escape the class. A key-homomorphic PRF brings in a hardness assumption, and evaluating a hash inside MPC breaks the condition that readers are fixed. The model is also left by carrying state from view to view and by dealing while the chain runs (the approach of [dealers in turn](../seed-forms.md#dealers-in-turn)). A view that first agrees on its dealers leaves it too, for then its seed depends on which parties are late.

## When every share needs a pin

Dealing a supply of shared values is the other option. A quorum's shares must then determine one seed, even when up to $`f`$ of them are false.

**The model.** A *world* fixes public data, each party's share and the seed. A combiner reads the public data and the shares of $`T`$ parties, and returns a value or refuses. It is *correct* if true shares give the seed. It is *unique* if, with at most $`f`$ false shares of any kind, it returns the seed or refuses. This is perfect binding.

**Theorem 3.** In a correct and unique sharing, the public data and any $`T - f`$ shares fix the seed.<sup>[Lean](../../lean/LowerBounds/Seeds/Statement/Short.lean)</sup>

*Proof.* Take two worlds with the same public data that agree on the shares of a set $`A`$ of $`T - f`$ parties. Add $`f`$ other parties, and give the combiner the shares of the second world. By correctness it returns the second seed. In the first world these are true shares on $`A`$ and at most $`f`$ false ones, so by uniqueness the value is the first seed. $`\square`$

If $`N = 3f + 1`$, the set $`A`$ has $`f + 1`$ parties, the $`f`$ corrupt ones plus the first honest voter. Shamir sharing of degree $`f`$, with a check that the shares all lie on one polynomial, sits exactly on the bound. Raising the degree to $`2f`$ keeps the seed hidden longer, but the sharing is no longer unique, because a polynomial of that degree passes through any $`2f + 1`$ points. Lean checks both at 3 of 4: at degree two the sharing is correct and two shares leave its value open, so by Theorem 3 it is not unique.<sup>[Lean](../../lean/LowerBounds/Seeds/Witness/Short.lean)</sup>

Theorem 3 deals with what is fixed. What can be computed is another matter. The number of honest votes after which the corrupt parties can compute the seed is the *release point*, and it can be pushed later in two ways. One is for public data to fix the seed in combination with $`T - f`$ shares and to hide it only from bounded attackers. In BLS the public data fixes it with no share at all. At degree $`2f`$, hashes of $`f`$ further points of the polynomial fix it only with all $`T - f`$ shares (Lean checks 3 of 4).<sup>[Lean](../../lean/LowerBounds/Seeds/Witness/Release.lean)</sup> The other way is for the data to hide the seed and bind only bounded attackers, which is how Pedersen commitments behave. Varve's check values bind and hide only against bounded attackers, because the values in two rows of its table fix the 32-byte secret from which a party hashes its pads. One hash of the seed is enough for either way, the first if the hash is long enough to fix the seed and the second if it is short enough to hide it, and it binds no share (Lean checks an injective hash at 3 of 4).<sup>[Lean](../../lean/LowerBounds/Seeds/Witness/Short.lean)</sup> When a check fails, however, it does not say which vote was false, and at degree $`2f`$ a collector is reduced to trying subsets.

A stronger requirement is that each vote be judged independently of the others and that any $`T`$ votes that pass give the seed. At degree $`T - 1`$ every share must then be bound, because the seed changes whenever a share does. Two passing shares from one party, each taken with $`T - 1`$ true ones, would give two seeds.<sup>[Lean](../../lean/LowerBounds/Seeds/Statement/Short.lean)</sup> Under exact checks, the public data then fixes the seed with no share, since any shares that pass open it.<sup>proof</sup> For bounded attackers the requirement becomes that such a second share be hard to find. BLS gets this from the parties' public key shares. Data with this property is a *pin*. At a lower degree $`d`$, a pin can be missing for up to $`T - 1 - d`$ parties, because the remaining votes of any quorum then hold $`d + 1`$ pinned shares. If the check for such a party lets any share through, that party lowers the release point by one vote, the same effect that a left-out party has below. With $`k`$ such parties, $`k`$ made-up shares plus the shares of $`f`$ corrupt and $`T - f - k`$ honest parties among the others form $`T`$ votes that pass, and these give the seed.<sup>proof</sup>

## The set-up pays for each view

When parties draw their shares independently, any $`T`$ of them determine a seed, and the remaining $`N - T`$ shares must be adjusted to match it, at one correction apiece.

**The model.** Party $`i`$ draws its own randomness $`U_i`$, independently of the others. It may hold a random oracle's answers under keys that only $`i`$ uses for its share. The set-up publishes $`\Pi`$ and delivers $`D_i`$ to party $`i`$, with any joint distribution. Let $`Z_u`$ be $`\Pi`$ and all shares of views before $`u`$. The share $`x_{i,u}`$ is a function of $`U_i`$, $`D_i`$ and $`Z_u`$. Given $`Z_u`$, any $`T`$ shares fix the seed $`\chi_u`$, and any $`T - 1`$ leave it $`\lambda`$ bits of entropy. Nothing is assumed to be linear.

**Theorem 4.** For $`V`$ views, the entropies of $`\Pi`$ and of all $`D_i`$ sum to at least $`V(N - T)\lambda`$ bits.<sup>[Lean](../../lean/LowerBounds/Seeds/Statement/Setup.lean)</sup>

*Proof.* Write $`\mathbb{H}`$ for entropy. The *total correlation* of variables $`Y_i`$ given $`Z`$ is $`\mathrm{TC}(Y \mid Z) = \sum_i \mathbb{H}(Y_i \mid Z) - \mathbb{H}(Y \mid Z)`$. It is never negative.

1. *One view has correlation $`(N - T)\lambda`$.* Add the shares one at a time. A new share adds its mutual information with the earlier ones. Once $`T`$ shares are there, they fix $`\chi_u`$. Take $`T - 1`$ of them, $`S`$. The new share then adds at least its information on $`\chi_u`$ given $`S`$, and this is all the entropy of $`\chi_u`$ given $`S`$, since $`S`$ and the new share fix it.
2. *Views use it up.* Put $`Y_i = (U_i, D_i)`$. Then $`\mathbb{H}(Y_i \mid Z_u) \ge \mathbb{H}(x_{i,u} \mid Z_u) + \mathbb{H}(Y_i \mid Z_{u+1})`$, and the joint entropy splits in the same way with equality. So $`\mathrm{TC}(Y \mid Z_u) \ge \mathrm{TC}(x_u \mid Z_u) + \mathrm{TC}(Y \mid Z_{u+1})`$.
3. *Only the set-up makes it.* At the start the first sum is at most $`\sum_i \mathbb{H}(U_i) + \sum_i \mathbb{H}(D_i)`$. The joint entropy given $`\Pi`$ is at least $`\mathbb{H}(U) - \mathbb{H}(\Pi)`$, and $`\mathbb{H}(U) = \sum_i \mathbb{H}(U_i)`$ by independence. $`\square`$

At $`T = N - f`$ this is $`f`$ values per view: 256, 384 and 1,056 bytes at $`\lambda = 256`$.<sup>[computed](../../code/calc/bounds/seeds.py)</sup> Independent pads with public offsets meet the bound with equality, for an ideal set-up that sees all pads. Lean checks this at 3 of 4 for any number of views, and checks that the cost falls to zero if the $`U_i`$ may be correlated.<sup>[Lean](../../lean/LowerBounds/Seeds/Witness/Setup.lean)</sup>

Keys that several parties share make the $`U_i`$ dependent and fall outside the class; replicated keys are the extreme case, and [Hashes alone](#hashes-alone-need-a-supply) computes what they cost. The other escape is a hard problem: BLS lies outside the class, its public keys already fixing every seed. With hiding taken in Shannon's sense, pins that fix the shares must be removed from $`\Pi`$ before the theorem applies.

## A set-up leaves f honest parties out

A set-up must terminate even with $`f`$ parties crashed, yet it cannot tell them apart from honest parties whose messages are slow. The argument here is the scenario argument of [Dwork, Lynch and Stockmeyer, 1988](https://doi.org/10.1145/42282.42283), whose schedule also underlies the [bound on resharing](resharing.md).

**The model.** Processes are the parties, the dealers and the validators of a chain. They run code in steps, and all that leaves a process is a message, in any of its roles. Coins are part of the start states. The network orders the steps, picks which waiting messages a step receives, and drops none. Fix a set $`U`$ of honest parties and a time before their first message of the set-up. In a *crash run* no process of $`U`$ takes a step after that time. In a *hold run* for it, $`U`$ takes any steps and receives any messages, the others take the steps of the crash run, and what $`U`$ sends from that time on waits. A party is *left out* if it ends with no key, on no honest dealer's list, or with its share revealed.

**Lemma 5.** The processes outside $`U`$ end in the same states, at the same time, in a crash run and in each of its hold runs.<sup>[Lean](../../lean/LowerBounds/Seeds/Statement/LeftOut.lean)</sup>

*Proof.* By induction on the events of the hold run. A step in $`U`$ changes no state outside $`U`$, and its messages are held. A step outside $`U`$ has the same state and receives the same messages in both runs. $`\square`$

**Theorem 6.** Let completion, and who is left out, be read from the states outside $`U`$, such as the chain. Suppose the set-up completes in some run with $`U`$ crashed, and leaves $`U`$ out there. Then in each hold run it completes and leaves $`U`$ out, with nobody crashed.<sup>proof</sup>

Theorem 6 results from applying Lemma 5 to what is read. It holds choice of coins by choice of coins, which makes the probabilities equal. An outcome is *final* when no later event changes it. If the outcome is final, the held messages can come in just after the set-up ends, so that a delay matching the set-up in length suffices. The class includes a dealer who waits for three of four acknowledgements before revealing the remaining share on a chain. If one acknowledgement is held, a corrupt party opens its sharing of degree two at the first honest vote; if that acknowledgement arrives, it needs two votes.<sup>[Lean](../../lean/LowerBounds/Seeds/Witness/LeftOut.lean)</sup>

Theorem 6 takes as a premise that a given set-up is in the class, and in particular that a real set-up on a chain completes even with $`f`$ parties crashed. Varve completes in this way in a timely attempt, by [its theorem on progress](../varve.md#5-completeness-and-progress), but helpers fix the points of its late parties, so it leaves the class by late shares (below). Neither the text nor Lean models the safety and liveness of the chain in the hold run.

**Corollary 7.** Call what a vote carries for the seed its *contribution*. Let the contributions in any $`T`$ votes open the seed, let each follow from its party's secret and public data, let the votes of parties that were left out count, and let their contributions follow from public data and the secrets of the corrupt parties $`C`$. Then public data, these secrets and the contributions of any $`T - \lvert C \rvert - \lvert U \rvert`$ other parties open it, by the same computation.<sup>[Lean](../../lean/LowerBounds/Seeds/Statement/Short.lean)</sup>

*Proof.* These parties, $`C`$ and $`U`$ make up a quorum whose contributions are all known. $`\square`$

Lean also states both together. Let the states outside $`U`$ fix completion, the seed and the contribution that a verifier accepts from each voter, let the set-up complete in the crash run, and let the outcome be final. In the crash run, let one program open the seed from any $`T`$ contributions, and another compute those of $`U`$ from the states of the chain and the corrupt parties. Both programs are fixed before the coins. Then the seed opens in the hold run at this count, also after the held messages arrive.<sup>[Lean](../../lean/LowerBounds/Seeds/Statement/LeftOut.lean)</sup>

When no party is left out, the seed opens no later than the 9th, 13th or 34th honest vote; when $`f`$ are left out, it opens at the first.<sup>[computed](../../code/calc/bounds/seeds.py)</sup> The interactive key generation in Commonware (release 2026.10.0, `bls12381::dkg::feldman_desmedt`) reveals the dealings that a party did not acknowledge, and [its documentation](https://docs.rs/crate/commonware-cryptography/2026.10.0/source/src/bls12381/dkg/feldman_desmedt.rs#162-178) is explicit about this case: under asynchrony the corrupt parties may hold their own $`f`$ shares and $`f`$ revealed shares of honest parties, which leaves them one share short of the secret.

The alternative of dropping the late parties is worse. Start from $`3f + 1`$ candidates, $`f`$ of them corrupt, and drop $`k`$ honest ones, $`1 \le k \le f`$, whose keys came late. The reduced committee has $`N' = 3f + 1 - k`$ parties and quorum $`N' - \lfloor (N' - 1)/3 \rfloor`$. That quorum is larger than the $`2f + 1 - k`$ honest parties that remain, which lets the corrupt ones halt the committee. When $`k = 3`$ or $`k \ge 5`$, two quorums can fail to share any honest party.<sup>[Lean](../../lean/LowerBounds/Seeds/Statement/LeftOut.lean)</sup> A different quorum size would not help, given that $`N' \lt 3f + 1`$.

Four kinds of set-up leave the class.

- Encrypted shares. Keys are registered once beforehand, and each dealing includes a share for every party that anyone can check without a reply. This keeps silent parties from being left out. The Commonware module for [Golden](https://eprint.iacr.org/2025/1924) takes this form.
- Late shares. The share of a late party is fixed by other parties and delivered later, as in asynchronous verifiable secret sharing ([Kokoris-Kogias et al., 2020](https://eprint.iacr.org/2019/1015); [Abraham et al., 2022](https://eprint.iacr.org/2022/1759), Section 1.1). The next section computes what this costs with hash checks.
- Waiting. The set-up ends only once all parties have answered, so even one silent party halts it.
- A known bound on delay. With such a bound, a timeout leaves out faulty parties only. The interactive protocol of Commonware works under this assumption.

## A late vote holds f + 1 values

If helpers fix the share of a party $`j`$ that slept through the set-up, its vote has to be checked against pins that other parties made, each knowing the value it pinned.

**The model** is [linear sharing with hash checks](../seed-forms.md#the-linear-model). All coins form one vector, and each value is a linear function of it. $`\Pi`$ is the space of public values, $`K_i`$ what party $`i`$ knows, $`F_i \subseteq K_i`$ the values in its vote, and $`\chi`$ the seed. Here a pin is a value whose hash is public.

- *Hiding.* $`\chi \notin \Pi + \sum_C K_i + \sum_R F_i`$ for at most $`f`$ corrupt parties $`C`$ and at most $`T - f - 1`$ voters $`R`$.
- *Pins.* The vote of $`j`$ is judged alone, on arrival. So each pin for it lies in $`\Pi + F_j`$, and in $`K_i`$ for some $`i \ne j`$, since $`j`$ slept. This is narrower than the linked model, where a check may read a whole certificate.
- *Sound opening.* With any $`T - 1`$ other votes, $`\chi`$ is the sum of a public value, values of these votes and a part $`\chi_j \in F_j`$. A corrupt $`j`$ can shift its vote by any vector that keeps $`\Pi`$ and the pins, so each such shift must keep $`\chi_j`$.

**Theorem 8.** No $`f`$ parties other than $`j`$ know all pins for its vote, and the space $`F_j`$ has dimension at least $`f + 1`$.<sup>[Lean](../../lean/LowerBounds/Seeds/Statement/Short.lean)</sup>

*Proof.* By soundness and duality, $`\chi_j`$ lies in the span of $`\Pi`$ and the pins. Suppose $`F_j`$ has dimension at most $`f`$. Then at most $`f`$ pins span all pins modulo $`\Pi`$, and they have at most $`f`$ makers, none of them $`j`$. Corrupt these makers, and further parties up to $`f`$. Let $`T - f - 1`$ others vote. These $`T - 1`$ parties give their part of $`\chi`$, and the makers give $`\chi_j`$, against hiding. $`\square`$

Values belong to the field of the seed. The vote occupies 288, 416 and 1,088 bytes when the field has 256 bits.<sup>[computed](../../code/calc/bounds/seeds.py)</sup> A hash of a small value hides nothing, so if each hash covers only one value, the field has to be large. Alternatively, one hash may cover several values from a small field; the theorem still counts $`f + 1`$ values then, but says nothing about bytes. Helpers match the bound: $`f + 1`$ of them hold points on a polynomial of degree $`f`$ passing through the share of $`j`$, and the vote opens that polynomial. (Varve appoints $`2f + 1`$ helpers because $`f`$ may fail.) Lean checks this at 3 of 4, and also that one value suffices if $`j`$ pins its own share.<sup>[Lean](../../lean/LowerBounds/Seeds/Witness/Short.lean)</sup>

The model no longer applies if parties vouch for the vote after $`j`$ wakes, if a check may answer "wait", or if a pairing, a zero-knowledge proof or a hash inside MPC is used.

## What Lean covers

[Main.lean](../../lean/LowerBounds/Seeds/Main.lean) proves the theorems above as stated, with Theorem 6 stated jointly with Corollary 7. Probabilities, wherever they occur, are over a finite probability space. Also proved are the OSSS inequality and the facts about entropy. Each of Theorems 1 to 4, 6 and 8, Corollary 7 and the step on votes judged alone is accompanied by two checks: an instance with four parties or one state that fulfils its premises, and a control that drops one premise. The Lean model and the text differ as follows:

- Lean does not place any design in a class. For Theorem 6, this is the premise given after the theorem.
- The hold run goes through the events of the crash run. A network that picks these events from what it sees keeps that ability, because outside $`U`$ the traffic it sees is the same. Lean fixes the lists of events and leaves this choice unmodelled.
- In its joint form, Theorem 6 treats the states that the attacker reads as a given set. It is non-vacuous when this set is the chain together with the corrupt parties and the seed varies with the coins. Here and in Corollary 7 the cost of the programs is not counted, and one that inverts pins or ciphertexts meets the premises, so a bounded attack follows only if the programs are efficient.
- Theorem 8 interprets hashes as pins, which bind exactly and disclose nothing. Passing from a random oracle to this linear model is a choice of modelling.
- The family of random $`(f+1)`$-sets is cited without proof. Without further measures it does not resist false values, as [Micali and Sidney](../../references.md#ms95) note; their answer is larger sets with a majority vote, or zero-knowledge proofs (Section 3.4).

Step 1 of Theorem 2 hinges on the inequality of [O'Donnell, Saks, Schramm and Servedio, 2005](https://arxiv.org/abs/cs/0508071), which bounds the disagreement of a decision tree in terms of its influences. Pseudorandom secret sharing, introduced by [Cramer, Damgård and Ishai, 2005](https://www.iacr.org/archive/tcc2005/3378_342/3378_342.pdf), gets around Theorem 2 through many wide points, and the smaller family of random $`(f+1)`$-sets is the one in [Micali and Sidney (1995)](../../references.md#ms95); the lower bound on covering designs in [Benhamouda et al., 2021](https://eprint.iacr.org/2021/1223), Section 3.3, shows the ratio to be the right one. Theorem 6 applies the scenario argument of [Dwork, Lynch and Stockmeyer, 1988](https://doi.org/10.1145/42282.42283) to a set-up. The late shares costed in the last section are those of asynchronous verifiable secret sharing ([Kokoris-Kogias et al., 2020](https://eprint.iacr.org/2019/1015); [Abraham et al., 2022](https://eprint.iacr.org/2022/1759)), and [Golden](https://eprint.iacr.org/2025/1924) exhibits the encrypted shares that keep silent parties in.
