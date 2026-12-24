# Frazil in one round

Below are three ways to let [Frazil](frazil.md)'s signers respond in a single round once the message is known. Each gets around [the lower bound on rounds](../walls/rounds.md) differently, and a comparison with two-round Frazil comes at the end.

## Setting

Frazil outputs signatures for the unmodified ML-DSA-65 verifier of FIPS 204 if an honest majority of the key holders follow the protocol. At most 25 holders take part, and at most $`f`$ of them may be corrupt. Among the holders, $`M \ge 2f + 1`$ *preparers* generate material before the message arrives. Any $`T \ge 2f + 1`$ preparers can sign if $`2T - M \gt f`$. In the 17-of-25 case with all 25 holders preparing, $`f = 8`$. Shared values in Frazil are derived from seeds, a separate seed per set of $`f`$ holders, and each pair of holders additionally shares a *pair key*. The coordinator may be malicious. The arguments below assume static corruption and classical queries; late approval also has [a proof for adaptive corruption and quantum queries](../../proofs/resets-lift-seeds-options.md#4-late-approval-for-frazil). An abort does not reveal which party caused it.

By an *attempt* we mean a single nonce paired with a single challenge. The rejection test discards some attempts, and if none of the first attempts results in a signature, another round follows.

In two-round Frazil, signers start by opening a shared random value, the *coin*, which ensures that the challenge is fresh once the message is fixed. After that they send their responses. Simply dropping the coin does not work. As the lower bound on rounds shows, a single round fails whenever a corrupt signer is able to compute the challenge before the honest signers have responded, unless the request binds roughly 155 additional bits. The three constructions below escape this bound by different means.

- Late approval. In a blockchain, blocks are announced before they are approved. The coin is opened when the block is announced, and only the final message is held back until approval. The reduction is still to the standards themselves, but the announcement must precede approval by one or two rounds.
- Two nonces. Following FROST, the request shifts the commitment by a hashed multiple of a second commitment, which removes the need for a coin. Security relies on a premise that has no known reduction.
- Garbled tail. The final part of the hash is evaluated inside a garbled circuit, so that no party sees the challenge in the clear. This construction, too, relies on a premise without a known reduction.

## Late approval of an announced message

In a blockchain, a block is often known one round before consensus approves it. This allows the signers to open the coin for a *list* of attempts on the announced block, holding back only their final message, the responses, until approval. For Frazil's two-round form, one round of notice is enough. Its three-round form, which sends less data and can also open its masked values early, is served by two rounds of notice. No message of Frazil is altered.

The security argument, by contrast, changes. In Frazil's argument, the simulator *programs* the hash, setting its output, at the point fixed by the opening of a coin. The reduction cannot use a forgery at a programmed point. With late approval, a coin may be opened for a message that is never approved, which lets a forger target precisely such a point.

When the coin is opened, however, the *verdict*, i.e. whether an attempt passes the rejection test, is still hidden. As a result, the simulator programs the hash only for attempts that might pass. The same technique as for [other late releases](../across/conditional-release.md#other-release-conditions-and-the-effect-on-the-proof) shows that a forger hits an unprogrammed point with probability at least 0.41. That factor costs 1.28 bits against Frazil's bound, and it is the only loss ([the theorem](../../proofs/one-round-on-seeds.md#1-approval-at-the-last-message), [its proof](../../proofs/resets-lift-seeds-options.md#4-late-approval-for-frazil)). The argument still reduces to key-only forgery of ML-DSA-65 and relies on nothing beyond the standards.

Soundness requires three rules:

- Each approval identifies the key, the list and its message, and a signer counts only the approval of its own application. Until then it sends no response and no part of a key that opens one ([the tests](../../specs/frazil.md#10-option-late-approval)).
- The verdict must never be opened early, because revealing a pass exposes a point at which the hash was programmed.
- A list that is never approved counts as having used up its attempts.

## Two nonces

Every FROST signer ([Komlo and Goldberg, 2020](https://eprint.iacr.org/2020/852)) commits to two nonces, which a hash of the request merges into one. [Two nonces](two-nonces.md) adapts this to ML-DSA. Each attempt has a second commitment. Hashing the request yields a short factor $`d`$. The commitment actually used is the first commitment shifted by $`d`$ times the second. A further hash of the request gives a small public shift of the nonce, which makes the challenge a function of the entire request. Because $`d`$ cannot be defined before the request exists, there is no need for a coin. The signers evaluate the hash in the clear, and Frazil keeps only its second round, which becomes its sole round.

The second nonce involves no products of secrets. It is produced by the procedure used for the noise of the first nonce. At least $`f + 1`$ parties add Gaussian contributions, deposit them with the coordinator under a shared mask, and erase them. The noise of the second commitment is added the same way. Without it the commitment [gives the second nonce away](open-commitment.md#why-the-standard-signer-keeps-the-low-bits-secret), and the coordinator can match challenges and forge. The mask, the pads and the noise of the second nonce are drawn under labels of their own, since labels shared with the first nonce can cancel this noise. Each signer computes $`d`$ and the shift on its own, from a hash over the message, the signers and the two commitments of each attempt. If the coordinator could choose either one, or alter a commitment after the fact, it would [match challenges and forge](two-nonces.md#protocol). For the same reason the weight of $`d`$ and the form itself are read from the profile of the key, never from a request, and a key serves one form only. As no coin is available, the responses are sent under [tags from pair keys](#inputs-from-seeds), so that they open only if all honest signers answered the same request. An attempt allows one response. Two responses under the same $`d`$ would differ by the key times a difference of challenges.

For the argument to go through, the response must leave the second nonce hidden. Conditioned on the response, the second nonce has to stay wide enough for its commitment to be close to uniform, on average over $`\mathbf{A}`$. This step is only sketched for Moulin, whose first nonce, built from signs, is only approximately Gaussian. For Frazil the argument has three steps, and [a program](../../code/calc/variants/one_round_widths.py) checks their inequalities and evaluates the bound.

1. Because an ideal response is a value from Frazil's nonce tables plus Gaussian noise, the table value may be fixed.
2. The conditional distribution of the second nonce, given the response, is a Gaussian with covariance depending on $`d`$.
3. Hadamard's inequality on determinants shows that the required bounds hold as in the case of a spherical Gaussian.

The remainder of the argument is the sketch given for Moulin. That sketch ends in [two coset samples](two-nonces.md#the-assumption), a one-more game we defined, with no known reduction. The bound becomes trivial long before an attacker runs out of hash calls, so it establishes no security level, and the level is set by [the best known attacks](two-nonces.md#the-assumption).

## Garbled tail

The third construction hides part of the hash input to prevent anyone from computing the challenge early. The challenge is a hash of $`\mu`$ followed by $`\mathbf{w}_1`$, spanning seven blocks of the permutation. As a result, each permutation call depends on the message, and none of them can be evaluated until the message is known.

A design picks the point at which the hidden part of the input starts. From there onward, each permutation call is evaluated inside a garbled circuit. The reduction must guess the hidden bits. The final block contains only 128 bits of $`\mathbf{w}_1`$, not enough for NIST category 3, the level of ML-DSA-65. Hence the hidden part consists of the last 224 bits of $`\mathbf{w}_1`$, the *tail*. The circuit computes two permutations, then SampleInBall with a third, and outputs the challenge $`c`$.

A party that constructs such a circuit is a *garbler*. Because a single honest garbler suffices to keep the challenge hidden, $`f + 1`$ parties each garble a circuit per attempt, which means nine parties at a 17-of-25 threshold.

In a garbled circuit, every bit is represented by a *label*. When a wire carries the bit $`x`$, its label is $`Z + x\Delta`$. Here $`Z`$ is that wire's *zero label* and $`\Delta`$ is the garbler's *offset*, which is common to all of the garbler's wires.

### Inputs from seeds

In the Moulin version, the garblers double as signers. After the message, each garbler sends the labels for the public input bits of its circuit, a step it can take only while online. Seeds let the signers send these labels in the garblers' place:

- The offset is a shared value that its garbler knows, and a fresh one is drawn whenever a batch of attempts is prepared together.
- The zero labels of the input wires are values of polynomials. The evaluations of these polynomials are derived from pair keys, the keys that the garbler shares with each party, and from them each party can compute its evaluation.

Once the message is known, the hash state where the tail begins is public. This way the label $`Z + x\Delta`$ of a public bit $`x`$ becomes linear in shared values. From the evaluations of any $`T`$ signers, the coordinator interpolates it. Within an attempt a signer sends its evaluations only once. They are encrypted under tags that the other signers derive from pair keys, the name of the key, the message, the signer set and the digest of each listed attempt, one tag for each sender and receiver, and they open only if all honest signers answered the same request. Absent the tags, a split request opens the tail, and a second answer discloses a garbler's share of the key. A request lists several attempts in order. As in [two-round Frazil](frazil.md#signing-in-two-rounds), a signer's message on an attempt also lies under its reject keys of the attempts before, and the signer frees the later attempts only when shown its own accept key of the attempt that passed. Without either rule a freed attempt can open twice and give the key, here and on two nonces. A garbler may be offline and need not sign. That frees the garbler role to rotate across all $`M`$ preparers, nine of the 25 in any given attempt, and a party sends close to a third of a circuit within one attempt.

### Hiding the tail

Hiding the tail adds almost nothing to the cost. Every coefficient of $`\mathbf{w}_1`$ (the high bits of the commitment) picks one of 16 intervals. The opening of the commitment carries noise. The batch draws 224 shared bits, four for each of the last 56 coefficients, and each set of four moves the centre of the noise by 0 to 15 intervals. The true high bits are those of the opened value with a hidden digit added, modulo 16. The commitment is left unchecked, as it is in Frazil, and the coordinator could report one and the same commitment in every attempt. Each attempt, however, shifts its nonce by a hashed amount. Its high bits thereby differ from those of every other attempt, so a hash call tests only one tail.

### Releasing products with the challenge

None of the signers knows $`c`$, but the response cannot be formed without a secret value multiplied by each coefficient $`c_k`$. The circuit therefore releases these products, each through one ciphertext. The circuit gives a coefficient $`c_k`$ three output wires, for 0, 1 and $`-1`$, and one and only one of them carries a 1.

1. The garbler sends the secret plus the hashes of the zero labels of the three wires.
2. The coordinator's labels for the two wires that carry 0 are their zero labels, and it subtracts the hashes of these.
3. The result is the third hash plus the secret. In other words, for every wire the coordinator has a hash plus that wire's bit times the secret.
4. Subtracting the value for the wire for $`-1`$ from the value for the wire for 1 gives a mask plus $`c_k`$ times the secret.

### Packed masks

Several products can be hidden under one mask. A garbler shares a stream with each of the $`M`$ parties. The streams are interpreted as the evaluations of a polynomial of degree $`M - 1`$, known completely to the garbler only. Masks built like this hide a packed product of shares: every [slot](../across/seed-engine.md#packing-with-spare-parties) carries one product. When 8 of 25 parties are corrupt, nine products go into one message. The labels of the tail's wires, each of which is a hidden bit times an offset, are sent in advance with such packed masks and unmasked along with the circuits. Every garbler of the attempt contributes a mask, and it sends its circuit and the keys of its masks under a key that opens only with the signers' evaluations. Otherwise the tail shows before the signers have answered.

### Consistency of the commitment

A garbler bases its circuit on the commitment it receives from the coordinator. Two garblers handed different commitments would build circuits that produce two challenges for one nonce. The streams guard against this by each taking a digest of the commitment as input. A circuit and the signers' labels match only when the garbler and the signers agree on the commitment.

### Rules that guard the offsets and the key

Anyone who learns a garbler's offset has both labels of each wire, and from the releases that garbler's share of the key follows. [A toy at 3 of 4](../../code/calc/variants/one_round_tail_toy.py) acts out the first two rules below and, from the last, the case of a second answer ([output](../../code/calc/variants/one_round_tail_toy.out)).

- In each one-hot vector exactly one wire carries a 1, for all inputs. To keep it so, a step of SampleInBall that finds no byte in the part of the stream the circuit reads falls back on a default place. If no default were set, a ciphertext would reveal the offset on a stream that runs out.
- Offsets, including those for the labels of the tested value, are derived from the seeds, so that their evaluations lie on polynomials of degree $`f`$. If a cheater could deal them off such a polynomial, it would mix the slots of a packed product and read sums of the values being tested with no mask.
- A polynomial of zero labels has degree $`T - 1`$, is determined by the streams of $`T`$ distinct preparers, and has $`T - f`$ labels at points that differ from those of all holders. Each other preparer takes from the garbler, once for an attempt, a correction that brings its stream onto this polynomial. If just $`T - 1`$ streams fix it, the top coefficient of the signers' evaluations depends on the offset alone, and an honest request reveals it. Give it more labels, and the $`f`$ evaluations that cheaters know no longer keep them hidden.
- Any hash in a circuit names the key, the digest of the attempt, the garbler, the gate and the wire, and any stream names its use, its owner and its holder, for a repeated name repeats a mask. Masks on residues are uniform over their ring: 23 bits reduced modulo $`q`$ are biased, and that bias accumulates across attempts.
- A signer builds the hash state from the message it approved and from the record of the attempt that it keeps itself, and looks up the garblers and the circuit in the profile of the key. If the state came from the request, the coordinator could sign another message.
- A party prepares an attempt once and then erases what is no longer needed, and of its answers on that attempt at most one opens. Spent attempts, and attempts lost in a restart, are never rebuilt from seeds and pair keys, because two answers that open would present two labels of the same wire.

## Rejection test with a padded nonce

Each value released by the circuit is a product of secrets with coefficients of $`c`$, and as such is linear in $`c`$. The rejection test departs from this in one term, the squared norm of $`c\mathbf{s}`$.

Under the *flat spectrum* of [the garbled tail](garbled-hash.md#releasing-the-final-message-from-the-circuit), this term is a constant. In terms of the roots of unity, the squared norm is the sum, over all roots, of the key's weight at each root times the challenge's weight at the same root. A key whose weight sat at the same public cap at every root would make this sum the cap times the total weight of the challenge. That total is the same for all challenges, each of them having a fixed number of nonzero coefficients. The flat spectrum brings this about by appending a *pad* of 256 hidden coefficients to the nonce and shifting them by $`c`$ times a secret polynomial whose weight tops the key's weight up to the cap at every root.

The rejection theorem for the padded nonce is the claim that padding leaves the nonce passing the test with the correct distribution. For Moulin it is open, and the difficulty lies in Moulin's nonce, which is generated in blocks that share signs. It does hold for Frazil. Frazil draws its nonce coefficients from a table independently of one another. That independence factors every expectation over the nonce in its argument into a product of independent terms, and the pad is one term more. Never revealed, the pad is averaged over in the argument, and its mean moves the pass rate by no more than $`2^{-52}`$.<sup>[proof](../../proofs/one-round-on-seeds.md#2-the-padded-test)</sup> The pad lengthens the nonce and the shift, so somewhat fewer attempts pass.

Key generation bears the cost. At a given root the magnitude of the secret polynomial is a square root, and with the roots of unity coming in conjugate pairs, key generation must, as a circuit, compute 128 square roots and convert them into coefficients with 34 binary places. The test for the pad rejects half of all keys.<sup>[computed](../../code/calc/variants/one_round_constants.py)</sup> The argument idealises this step, and it is an open question whether the proof of the preprocessing mechanism can encompass the circuit.

As for Moulin, the argument for the garbled tail is a sketch in two parts, of which only the step on the pad is proved.

- In the first, the hash is a circuit. For any fixed hash function, the messages leak no more than an ideal signer that, once handed the message, reveals the tail, the test value and, on a pass, the response. The hashes of the garbling are random oracles here, and if they come from Keccak, the garbled permutation lies under them too.
- In the second, the hash is a random oracle. There the ideal signer reduces to key-only forgery of ML-DSA-65, with each call contributing a term of $`2^{-224}`$ for guessing the tail.

The parts have no model in common, which leaves the garbled tail resting on a premise for which no reduction is known.

## Comparison with Frazil

Late approval is the one to prefer in any setting where notice comes at no cost. It sends the same messages as Frazil and assumes nothing beyond the standards. Its losses are 1.28 bits in the argument and the attempts spent on lists that are never approved.

Two nonces is small and simple, but the game it relies on is new and establishes no security level.

With the garbled tail, signing by any $`T`$ of the preparers is over in one round. We would claim no saving in bytes over the Moulin version if it, too, rotated its nine garblers among all 25 holders and had attempts prepared for each set of nine. Where the seed-based version comes out ahead is that any 17 of the preparers can sign, under a key drawn from the standard's distribution, and that the padding step is proved. Its traffic greatly exceeds that of two-round Frazil, with three quarters of it taken up by the circuit ([count](../../code/calc/variants/one_round_costs.py)). On most networks the coordinator, evaluating the circuits after the message, can be busy for longer than a network round.

All the seed-based forms take more work than the alternatives built on pair keys, since a party expands a seed for each set of $`f`$ holders. A party holds 495 seeds among 13 parties with four corrupt, and [735,471](../across/seed-engine.md#limits) among 25 with eight.

The alternatives to the garbled tail send more bytes or run longer. By [rough counts](../../code/calc/variants/one_round_costs.py), joint garbling of a single circuit under LPN sends about three times as much per gate among 25 parties and starts to compete only at about 100. Homomorphic tags spend minutes of computation per circuit by the same counts, and their assumptions are circular. For designs that evaluate the hash as a circuit, we have no lower bound.

## Limitations

- As with Frazil, assume that a party that is cloned or reset before the message reveals the key. For the garbled tail and for two nonces, the attack through a second set of signers has to copy $`2T - M - f`$ signers besides the $`f`$ corrupt ones, $`M`$ being the number of preparers. If $`2f + 1`$ of $`3f + 1`$ sign, that number is one: at 17 of 25, $`34 - 25 - 8 = 1`$.
- In the garbled tail a pair key is, for all time, as valuable as a share. Since the labels are made from pair keys, an attacker who at any later time obtains the pair key of an honest garbler and another honest holder, together with $`f`$ corrupt parties, learns the key from one recorded attempt that opened. The ML-KEM keys from which a pair key comes are worth as much, so a move to new keys must erase the old pair keys and the ML-KEM keys behind them.
- Frazil's [limitations](frazil.md#limits) are inherited. Even one corrupt party can spoil attempts without being identified, and in the garbled tail the circuits of a spoiled attempt go to waste.
- All $`T`$ named signers must take part in late approval. A signer that has responded cannot take its approval back, so the approvals behind a signature need not all be in force at the same moment. [Freshet on a lasting key](../chain/freshet.md#extension-to-a-long-term-key), a sketch, accepts any $`T`$ votes and tolerates false ones.
- It is [an open problem](../across/open.md) whether any design meets all these conditions: signing at 17 of 25, one long-term key, no outside party, one round after the message, traffic in kilobytes, a practical amount of work, and a proof from standard problems at the full level.

## Credits

The two-nonce technique belongs to FROST, the scheme of Komlo and Goldberg. The garbled tail and the flat spectrum are worked out in [the garbled tail](garbled-hash.md), the second commitment on lattices and its game in [two nonces](two-nonces.md), and the late programming in [other late releases](../across/conditional-release.md).
