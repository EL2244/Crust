# Glaze on a menu

We present a variant of Glaze with one key, generated without a dealer, under which any 17 or more of 25 parties can sign even when up to sixteen of them are corrupt. The key has parameter sets for a list of signer counts: the more signers take part, the cheaper a signature becomes. The variant starts from [the form of Glaze limited to 2<sup>44</sup> attempts](glaze-sized.md) and [commitments by one sample](glaze-lasting-samples.md). The sections that follow explain how key shares are built for every size of signing set, give six changes that shorten messages or raise the pass rate, and state [a lower bound](../../proofs/glaze-menu.md#10-a-lower-bound) that covers one class of proofs. The number of attempts the design needs is several times what this bound allows.

## Glaze and its rejection test

A Glaze signer holds a short secret vector, the *effective share*, which is the signer's part of the key for the current signing set. The partial response is the signer's nonce plus a *shift*, the product of the challenge and the effective share. Releasing the response is allowed only when the nonce hides the shift, and to decide this the group first runs one joint rejection test.

The joint test is the single-scalar test. The local value of $`\theta`$ that each signer computes reads its nonce along its shift, and the group sums these local values. Whether the attempt (one nonce paired with one challenge) passes then turns on one hidden exponential variable. The preprocessing MPC generates that variable, operating under [a long-lived key](glaze-lasting-pool.md) that all 25 parties set up once.

The test passes in about one attempt out of every $`e^\Lambda`$, and bytes are spent on each attempt. The threshold $`\Lambda`$ becomes larger as the effective shares get longer: a longer shift is harder to hide and draws more rejections. Signing is cheaper when the effective shares are shorter.

## Parameters by signer-set size

The number of signers sets how long an effective share must be. Where sixteen parties are corrupt, a set of 17 signers may include just one honest party, whose share must then contain all of the key that is unknown to the corrupt parties. With 18 signers, two or more are honest, and it is enough for each share to carry half.

To account for this, one key is equipped with a *menu* of parameter sets, indexed by the number of signers present, and each signing set uses the entry for its size.

With the menu, the key lifetime is bounded. [The proof](../../proofs/glaze-menu.md#2-the-menu) extends to $`2^{44}`$ attempts from each party (no party keeps this count), not to the $`2^{60}`$ or more attempts of a long-term key.

## Constructing the effective shares

Look first at 2-of-3 with party 3 corrupt. Party $`i`$ draws a random vector $`n_i`$, and each pair of parties draws a vector $`n_{ij}`$. The key in this setting is defined as the sum of the $`n_i`$, halved. Thanks to the pair vectors, an honest signer can work with vectors that its partner does not have.

Party 3 knows $`n_3`$, $`n_{13}`$ and $`n_{23}`$. Hidden from it is the part $`h = (n_1 + n_2)/2`$ of the key. In the proof, all the adversary learns about $`n_1`$, $`n_2`$ and $`n_{12}`$ is how each differs from $`h`$: each of these vectors is $`h`$ plus a known value.

When parties 1 and 3 sign, party 1 has as its effective share the mean $`(n_1 + n_{12})/2`$ of two such vectors, neither held by party 3, and $`h`$ occurs in it once. With all three signing, the honest effective shares are $`n_1/2`$ and $`n_2/2`$, and each holds half of $`h`$.

For 17 of 25, the same construction is run on seeds. Parties that share a seed and derive such vectors from it form a *group*. Sixteen corrupt parties leave nine others, and nine is the largest size a group can have. A signer weights the vectors it holds and adds them to get its effective share. The weights change with the parameter set, but the seeds are common to all parameter sets. The key's description fixes the weights of each size, and a request never gives them. [On such seeds](glaze-group-keys.md#separating-the-test-from-the-response) only the test reads the effective share. The response carries a Shamir share of the key, under the Lagrange weight and the pairwise masks of the signing set. With weights from a request, or with the Lagrange weight and masks of another set, releases [reveal the key](../../proofs/glaze-menu.md#2-the-menu).

With larger groups come shorter effective shares. If no group has more than five members, then no seed is held by all of a set of six or more parties that are to hold a vector in common. The set then takes a vector from each of several groups inside it, and every additional vector lowers the variance that $`h`$ keeps, which makes the effective share longer against it. Yet a separate seed is needed for every group.

Chaining the seeds makes a large number of groups affordable. The seed of a group is the hash of the seed of the same group without one member, and the only party it must be sent to is that member.

In key generation a party checks its effective shares, of which there is one for each signer set it may join. To make one key usable with signer sets of every size, the key check examines the shares for all sizes and returns one verdict. Signing messages differ only by the length of the parameter set's name, and a signer will not take part with a set whose size differs from that of the named parameter set.

## Six optimizations

Whenever a signer prepares an attempt, it sends a commitment and its share of an exponential variable. Whenever the coordinator calls an attempt that has passed, the signer gets proofs of the other signers' local values of $`\theta`$. The six changes below make these messages shorter, lower $`\Lambda`$, or do both.

### Shorter exponential variables, tests and proofs

[Commitments by one sample](glaze-lasting-samples.md) commit to a mask with one sample. The sample is a position on a line cut into cells, and each unit of committed value moves the position one cell along. When all that is asked of a mask is uniformity, the mask can be chosen after its sample has been observed. Suppose cells are 100 long and the sample stands at 127 before it carries any value. The prover picks the value $`-1`$, cancelling one complete cell, and transmits just the offset 27 inside it.

The change has a second part, about the exponential variable. Preprocessing outputs it as a remainder added to a multiple of $`\ln 2`$, and a sequence of secret bits determines the multiple. Here the multiple is obtained as a polynomial in one weighted sum of the bits, a sum with only a few dozen possible values. The method calls for fewer masks and more multiplications of shared values, which add few bytes. It is worthwhile only in sessions that generate many exponential variables.

### Opened sums

An effective share is allowed to subtract any vector the adversary knows already. With threshold 2 of 3, party 1 can compute $`n_1 - n_{12} - n_{13}`$ on its own. The $`h`$ terms cancel between $`n_1`$ and $`n_{12}`$, and a corrupt party 3 already knows $`n_{13}`$. More generally, a few parties can sum the vectors held by all of them, and may publish a sum in which $`h`$ cancels. Such a sum predicts some of any effective share with which it has vectors in common. Subtracting the sum with a fitted weight makes that share shorter.

### Wider challenge search

The ML-DSA verifier tolerates only a few dozen hints, and this limits how wide the nonce's second part can be. A search moves the summed commitment by one of many offsets, away from the boundaries at which its high bits flip, then chooses among many candidate challenges. With fewer hints left, the second part can be wider, and $`\Lambda`$ goes down. Only one exact public rule may govern the search, because any freedom of choice would let corrupt parties increase the total of their local values of $`\theta`$.

### Finer constants

A local value of $`\theta`$ is computed from only part of the nonce. For a smoothing lemma to hide the key, the nonce must still have some variance in every direction after that part is fixed. The share of variance set aside for this is fitted to the shape of the nonce. A local value's proof also operates on rounded values. These leave a corrupt signer some room on its value, and reading them with a few more bits of precision narrows that room.

Because corrupt parties send their opened sums once $`\mathbf{A}`$ is known, an effective share can depend on $`\mathbf{A}`$. The reserved variance must therefore be large enough for all effective shares.

### Commitments on a grid

[The nonce on a grid](glaze-grid-nonce.md) is sampled such that its commitment is a point of a coarse public grid. A short index into the grid takes over from the rounding of each coefficient. This makes the commitment shorter and does away with the rounding noise.

### A signer beside the coordinator

One signer runs alongside the coordinator. None of its steps adds a round, and its local test means one term fewer in the summed test. It sees the other commitments before it settles on a nonce. So that it cannot choose among challenges, it binds two things before the joint coin toss and before it sees any of those commitments: the tests of a list of nonces, and the differences of their commitments. It goes on to [test its nonces in sequence](../test-split/kept-pieces.md#first-protocol-a-host-that-tests-first) and prove its verdicts. As with any signer, it may be corrupt, or it may be the only honest one.

## Padding and the lower bound

No bound we have excludes a much cheaper construction of this type. One class of proofs does have [a lower bound on attempts](../../proofs/glaze-menu.md#10-a-lower-bound), and that bound constrains those proofs rather than attackers. A proof belongs to the class when:

- the simulator runs without a key, and the loss of the proof is at most the key's security margin above the level of ML-DSA-65, split evenly among the attempts of all nine honest parties;
- the tests read a signer's nonce only along multiples of that signer's effective share;
- the nonces are fresh Gaussians, with the same widths at all signers, that do not read the key, and each nonce answers one challenge;
- signers hold their effective shares, and however the sixteen corrupt parties are chosen, the honest effective shares add up to exactly the key plus known values;
- no effective share's variance exceeds $`2^{24}`$ times the variance that $`h`$ keeps.

The menu falls outside this class. Its challenge search and its key check are two of the features that place it there. Even so, it needs [several times as many attempts](../../proofs/glaze-menu.md#10-a-lower-bound) as the bound allows. On the parameter set that the menu starts from, [the padding of the shift](glaze.md#the-latent-vector) accounts for most of the gap ([step by step](../../code/calc/variants/glaze_menu_bound.py)).

The length of the shift sets the spread of a local value of $`\theta`$. No opened value may reveal that length. To hide it, each signer extends its shift by one coordinate, padding it to the greatest length over all effective shares and all challenges that a public filter admits. Bringing every signer up to this worst case raises the number of attempts.

Each of three ways to shorten the padding runs into an obstacle:

- *Stop the padding at a length that almost all challenges stay under.* We know no way for the key check to certify that fraction for each effective share.
- *Skip testing part of the shift of a long effective share.* A lone honest signer's effective share may be used in so many released attempts that almost nothing can be left untested.
- *Share one secret padding value on the sum of all squared lengths.* Nothing ties a signer's input to its effective share, so each attempt would need checked inputs and a secret square root.

## Comparison with other designs

[Glaze with commitments by one sample](glaze-lasting-samples.md) is preferable for a long-term key, the menu's bound covering only $`2^{44}`$ attempts by each party. On the menu's side is a cost that drops as signers are added.

[Graupel](graupel.md) transmits considerably fewer bytes. It assumes a problem from rung 4b, the bottom rung of the ladder that ranks the assumptions of these designs. Rung 1, at the top, holds the standards proper. At the foot, 4b collects problems that have no known reduction. Graupel further requires that an encrypted evaluation be correct. The menu does not stray from lattice problems. The argument for its signature distribution appeals to MLWE with continuous errors (rung 3, MLWE at other distributions) and to SelfTargetMSIS. Preprocessing sessions rest on module-LWE (rung 3). The preprocessing key is set up under ring-LWE (rung 4a) or under module-LWE (rung 3).

## Limits

- *The design does not reach [kilobytes and milliseconds under one key](../across/open.md#cheap-signing-with-a-dishonest-majority).* Each signature takes many attempts, each with its bytes and proofs, after a set-up among all 25.
- *The worst case is the parameter set for 17 signers.* Eight absent parties force it, and a single corrupt party spoils each session it joins.
- *The security margin is thin.* The key's lattice instance is [estimated](../../security/margins.md#instances) to lie just under a bit above ML-DSA-65's level, and whatever bits the proof loses are subtracted from this margin. The number of runs of key generation enters the bound as a factor, and every doubling of the runs loses one bit ([proof](../../proofs/glaze-menu.md#2-the-menu)). A run can be ended by a crash, by one corrupt party, or by the coordinator acting without the others, and it fails its check with [an estimated chance of 3% at most](../../proofs/glaze-menu.md#2-the-menu). After one run and one set-up about 0.4 bit is left (0.08 on the ML-DSA-65 menu with the lowest $`\Lambda`$ at 17 signers), so a second run falls under the level. The reduction's own work grows with the search and with the signer beside the coordinator: with both, [the bound says nothing](../../proofs/glaze-menu.md#9-the-join) under an estimated advantage of about $`2^{-77}`$ ($`2^{-73}`$ on that menu).
- *ML-DSA-87's verifier requires the narrower key.* The menu supports that verifier with a key that appears to it as a category 5 key but is estimated at ML-DSA-65's level, for one run of key generation and one set-up.
- *The signer's records must never roll back.* The signer keeps on disk its counts of key generations, set-ups and started sessions, and a record of each party whose proof or claim on committed values failed a test, which it refuses from then on. Other lies end the session and show no sender.
- *A single party can hold a veto.* If it cheats in key generation or in the set-up of the preprocessing key, one party can leave sessions unable to sign without its help. The set-up's coordinator can do this by itself.
- *With chained seeds, a long-lived seed weighs more.* Should it leak together with a recording of key generation and the stores of sixteen parties, it reveals the key for 495 of the 735,471 sets of corrupt parties (a forgery at 3 of 6), and otherwise leaves 0.8 of the hidden variance, or none once the means of many releases are taken ([count](../../code/calc/security/attacks-glaze-menu-seeds.py)).
- *An honest party can be refused without being at fault,* as [with commitments by one sample](glaze-lasting-samples.md#limits), and a corrupt party can refuse any party at will. The remaining limits of that form, of [the lasting engine key](glaze-lasting-pool.md#limits) and of [the key on small groups](glaze-group-keys.md#limitations) are inherited here.
- *The signer beside the coordinator needs a separate process,* unreadable by the coordinator, or else it is treated as corrupt. Should that process be cloned, the copy can reveal its share. [Its proof](../../proofs/glaze-menu.md#8-a-host-tests-first) takes a premise on the random draws of its test, which [a program](../../code/calc/variants/glaze_menu_host_integers.py) meets.
- *Adaptive corruption costs a guess.* The proof is static and classical, and it uses a single description (the menu and the keys of the parties) for every run of key generation. At 17 of 25, [the general guess](../../proofs/adaptive-tools.md#3-guessing-the-set) of the corrupt set loses 21 bits. The count of attempts is kept by no step, so it is bounded only by a caller's count of starts.

## Credits

Choosing the parameter set by the size of the signer set is taken from [Glaze with more signers](glaze-more-signers.md), on replicated pieces. [Earned responses on a menu](../test-split/rime-earned-nearer.md) is the source of the menu's name, chained seeds and the challenge search. Commitments on a grid and the signer beside the coordinator each originate in a separate page, linked above, and the opened sums originate in [the proof on group keys](../../proofs/glaze-group-keys.md#8-other-measures-seeds-draws-opened-sums-and-dealt-vectors). [The sources of the shorter exponential variable](../../proofs/glaze-menu.md#6-shorter-coins-tests-and-proofs) are listed in the proof of the menu.

Related pages: [the form of Glaze limited to 2<sup>44</sup> attempts](glaze-sized.md), [the menu in fewer rounds](glaze-menu-rounds.md).
