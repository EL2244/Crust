# Packed responses, grid commitments and second listings for small groups

This page describes three changes that shorten the two long messages of a threshold ML-DSA signer with local nonces when most participants are honest. The base designs are [Rime in turns](rime-in-turns.md), [Rime on a ramp](rime-wider.md) and [Pingo](../test-hidden/pingo.md).

In Rime and Pingo each working signer draws its own nonce. It sends a commitment for every attempt and a response for every attempt that it accepts. Since most attempts end without a signature, these two messages make up the bulk of the traffic. The longer of the two is the response, with 1,280 coefficients of 20 bits each (3.2 kB). The following changes shorten these messages when most participants are honest, and none of them adds a hardness assumption:

1. *Packed responses.* Most of each response is sent once for the group, in shares, and not once by every signer.
2. *Grid commitments.* A signer rounds its commitment to a coarse grid and sends a shorter index.
3. *Second listings.* Prepared attempts that go unused for one message are put on offer for the next.

Rime in turns and Rime on a ramp take up all three changes; Pingo takes up the first and the third, as sketches.

## Setting

The key is split among $`N`$ *holders*, of which $`T`$ sign. Each holder has a *piece*, a short part of the key that it knows. The designs tolerate $`f`$ statically corrupted parties, fewer than half of the participants, and the coordinator may also be corrupt. They are intended for groups of up to about 17 holders. The verifier is stock ML-DSA-65, that is, unmodified FIPS 204, under one long-term key. Any deviation aborts the session, and the cheaters are not identified.

A signer that draws nonces is a *worker*. The three base designs differ in which signers work:

- in Rime in turns, $`f + 1`$ of the signers work, and the others are *idle*;
- in Rime on a ramp, every signer works;
- in Pingo, the signers that Pingo makes active work.

The holders share seeds as well. Each set of $`f`$ holders is assigned a seed, held by all holders not in that set. No matter which $`f`$ parties are corrupt, there is a seed that none of them holds. That seed keeps a value derived from all the seeds hidden from them, whereas each honest group can reconstruct its part. It matters where the seeds come from. In Rime in turns, a set-up among all $`N`$ holders creates them. Cutting them down to the signer set, or hashing them from pieces of the key, makes it possible for corrupt holders to know all of them, and then the key is lost.<sup>[measured](../../code/calc/variants/packed_responses_inputs.py) on a toy</sup>

## Packed responses

A coefficient of the summed response has 20 bits. We represent it by its residues modulo a prime $`p_1`$ near 50,000 and a small number $`p_2`$ near 23. The two residues determine the coefficient, because their product covers the range. The residue modulo $`p_1`$, the *low part*, holds most of the bits, and the aim is to send it once on behalf of the group. For that, the low part must be a value that the group already holds in shares, and this is arranged by fixing each worker's nonce modulo $`p_1`$ in advance.

The seeds give each worker a vector modulo $`p_1`$, with one residue for each coefficient of its nonce. The worker knows this vector, and all other signers hold shares of it, as with [a mask in Pingo](../test-hidden/pingo.md#sharing-with-pseudorandom-secret-sharing). This vector is the *class* of the nonce: the worker must draw a nonce whose residues modulo $`p_1`$ are exactly these. A class sums streams of all the seeds that the worker holds and is new for each attempt. One signature reveals the key if its class reads only one set of seeds, and two answered attempts of one session do if they share a class.<sup>[measured](../../code/calc/variants/packed_responses_toy.py)</sup> As an example, with $`p_1 = 53{,}831`$ and a coefficient of class 5, the worker draws that coefficient from 5, 5 ± 53,831, 5 ± 107,662 and so on, with Gaussian weights. The residue of a Gaussian 1.37 times as wide as $`p_1`$ is nearly uniform, so fixing it does little to the distribution of the nonce.

The sum of all responses modulo $`p_1`$ is then the sum of the classes plus the challenge times the key. The classes are already shared. For the key there is one preliminary step: the workers open $`\mathbf{s}_1`$ modulo $`p_1`$ to the coordinator under a mask derived from the same seeds. The coordinator sees only a masked value, and since the mask itself is shared, the whole low part is a shared value.

Shared values can be packed. The shares derived from the seeds lie on polynomials of degree $`f`$. With five signers and $`f = 2`$, three coefficients are shared at three public points, each sharing is multiplied by the Lagrange polynomial of degree two for its point, and the products are summed. The result is a single polynomial of degree four that carries three coefficients and is determined by five evaluations. Each signer, worker or not, therefore sends only a third of the vector. Each worker adds its own residue modulo $`p_2`$, which is short.

The saving is largest where there are many responses, as on a ramp in two rounds, with each signer answering every attempt that it accepts.

### Encryption of the shares

A class must never be revealed alongside a commitment whose response remains hidden. The class has 17,800 to 20,100 bits, while the nonce retains at most 12,700 bits of entropy given its commitment.<sup>[computed](../../code/calc/variants/packed_responses_costs.py)</sup> Class and commitment together are then far from uniform, and a simulator could not present them as random.

Accordingly, each share of the low part is encrypted under one *encryption seed* from each worker, and a worker's encryption seed goes out with that worker's response. No honest share is readable before the last honest worker has answered, and by then the responses are public.

The rule is not optional. If the shares went out in the clear, the key would be recovered after three requests to each of two signers: three challenges on one class reveal the mask under which $`\mathbf{s}_1`$ was opened. The same follows after one true request if an encryption seed does not name the request that it answers.<sup>[measured](../../code/calc/variants/packed_responses_toy.py)</sup>

## Grid commitments

Rime adds a second nonce $`\mathbf{y}'`$ to $`\mathbf{A}\mathbf{y}`$, then rounds each coefficient of the sum to ten bits. The step takes up room in the hints, which are the bits of an ML-DSA signature by which the verifier recovers the rounded commitment.

[Rime under two counts](rime-capped.md) has a different step: the second nonce there is the rounding of the commitment itself. Coefficient by coefficient, the signer rounds $`\mathbf{A}\mathbf{y}`$ at random, with Gaussian weights, to one of the nearby points of a grid of a few hundred points, and sends the index of the point drawn. Near a grid point the weights sum to slightly more than between two grid points, and the signer evens this out by redrawing with a suitable probability.

That design uses two counters to limit how much a key is used, but the grid step consults neither counter and can be adopted separately. Conditional on its commitment lying on the grid, a kept nonce has the usual Gaussian distribution, and the arguments for local tests hold up to changes in small terms. On grids of 352 to 768 points an index comes to 8.5 to 9.6 bits rather than ten, and the rounding no longer takes up room in the hints.

The uneven narrowing of its second nonce bars Pingo from using this step as it stands. For Glaze, [a draw along a tree](../test-hidden/glaze-grid-nonce.md) gets around that obstacle. Whether the tree draw is compatible with Pingo's other steps is an unanswered question.

## Helpers and teams

If the $`N`$ holders all take part, the key can be spread across *teams*. It is divided into $`f + 1`$ pieces, with each team holding one, and a session enlists one worker from each team, so that the $`f + 1`$ workers of Rime in turns collectively hold all of the key. As an example, seven holders with two cheaters form three teams.

In Rime in turns, working is how a worker approves the message. When the key is split over teams, a fixed set of approvers might include nobody from some team, and would then lack that team's piece of the key. For this reason a *helper* may work without approving, but only if the session hashes the set of approvers.

The hash is essential. Leave it out, and two honest workers can sign with one honest approval too few, and with no honest approval where $`f + 1`$ parties must approve: the coordinator tells each of the two that it is merely helping and that the other one approves.

Helpers are already built into Pingo, and its own key generation distributes keys over teams. [Pingo for helpers and larger groups](../test-hidden/pingo-wider-check.md) takes up both. Pingo could also import [Glaze's centred row](../test-hidden/glaze-centred.md), where a public file places one row of the commitment at the middle of its rounding intervals, which permits wider nonces. The borrowing is given as a sketch. The file must be fixed by the name of the *pool* (the batch of prepared material the file is meant for), and each signer must steer by the file it has retained. A coordinator that is free to name the file later gets to choose the challenge.<sup>[measured](../../code/calc/variants/packed_responses_inputs.py) on a toy</sup>

## Second listings

If a signature is to finish in three rounds after the message, a session needs enough attempts for one to pass immediately. For this purpose the coordinator prepares a *block* of attempts, and each worker sends an *accept bit* for each attempt, stating whether its test passes on that attempt. Second listings reclaim the attempts that come after the first success, which would otherwise be wasted.

The construction begins with [a late shift](../test-hidden/moulin-two-rounds.md#public-commitment-with-a-random-shift). Commitments are opened while the message is still unknown. A *late coin*, opened with the message, picks out a small public vector $`\mathbf{y}^+`$ that is added to the nonce. The challenge is fresh even though the commitment $`\mathbf{w}`$ was made public earlier, because it is computed on $`\mathbf{w} + \mathbf{A}\mathbf{y}^+`$.

We say that a block is *listed* when it is offered for one message under one coin. The coordinator lists two blocks under one coin and asks for the accept bits of the first. If the first block fails, the second, or *spare block*, is ready one round later. If a signature comes out of the first block, the spare block is returned unused, to be listed again for the next message under a new coin.

### Simulation

A block listed twice gives the coordinator a choice: it learns the challenges under a listing before it decides whether to test an attempt there. A simulator, however, can answer only one challenge for each commitment.

The simulator owes an answer only where all $`h`$ honest workers accept. Each accepts with probability $`p`$, and the probability that all accept is $`p^h`$. It prepares the first listing with probability $`p^h`$, the second with probability $`p^h`$, and the two events are disjoint. A nonce is tested at only one listing, and at any listing the coordinator might pick, all honest workers accept with probability $`p^h`$, the same as in a real run.

The simulation extends to $`J`$ listings whenever $`Jp^h \le 1`$. On this basis the protocol sets a cap $`J`$: no attempt is listed more than $`J`$ times. Two listings stay within the cap for the ramp's tests at 7 of 10 and at 9 of 13, for which $`2p^h`$ is 0.74 and 0.62. Since in Rime in turns a single worker may be honest, two listings require $`p \le 1/2`$, and parameter sets that pass more often, including most with Gaussian pieces, must lower their pass rate first.<sup>[computed](../../code/calc/variants/packed_responses_costs.py)</sup> Beyond the cap, a simulator constructed this way would hold two responses for one commitment. The two responses produce a short vector with $`c - c'`$ times the key, from which such a simulator would solve Module-SIS or Module-LWE.<sup>[proof](../../proofs/packed-responses.md#4-second-listings)</sup> For small $`J`$, no attack in that regime is known to us.

### Protocol

By a *supply* we mean a set of commitments opened before any message.

1. **Supply,** before the message. Workers commit and open the way they do in Rime, but with no message.
2. **List.** The signer set contains every worker, since a worker outside it would send no term of the coin and lists would open with no count. Every signer either approves or, as a helper, answers on request without approving, and the list hashes the set of approvers. Each worker takes only attempts that are free and under the cap, each once, and in the same act marks them listed and raises their counts.
3. **Stage.** Workers send accept bits for the requested block. Before sending the bit, a worker marks the attempt spent, and the attempt is never freed: the key is revealed by any nonce that answers under two coins.<sup>[measured](../../code/calc/variants/packed_responses_toy.py)</sup> A restart throws away supplies and, with them, their marks and counts.
4. **Respond,** on an attempt that every worker accepted, with packed responses.
5. **Close.** A worker releases whatever attempts on the list were not requested, and erases the spent nonces.

The coin is a polynomial shared from the seeds, each signer holding its evaluation of it. In the list step each signer sends a term, and under pads that cancel pairwise these terms add up to the coin. At the stage step each signer checks its evaluation against the opened coin. The idle signers *vouch* for the coin, confirming it with tags before anyone responds.

Several supplies may feed one list, and an index may appear in two or more of them. With that in mind, masks and encryption seeds name the position in the list. If they named the index within a supply, a single request could reveal the key.<sup>[measured](../../code/calc/variants/packed_responses_toy.py)</sup>

There is one spare block for each pair of a signer set and a set of workers, and it does not survive a restart. In consequence, second listings pay for the spare block only after about five signatures that one signer set makes with one set of workers.<sup>[estimated](../../code/calc/variants/packed_responses_costs.py)</sup>

## Security

Each change modifies a few games in the base design's argument. The reductions end at the problems underlying the base design, namely the lattice problems of ML-DSA-65 itself with stock pieces, and MLWE at other distributions with Gaussian pieces. The machinery depends on nothing but the standards. The changes bring in these terms:

- fixing a nonce's class adds a small Rényi term per nonce;
- the encryption seeds add a guess of a 256-bit seed; after the seeds are sent, the shares are determined by the summed response, which the simulator already holds;
- second listings add a guess of the coin, while the late shift keeps challenges fresh, the job that a pad on commitments does in Rime.

Draws on a class and on a grid are treated as exact in the argument, whose oracles are classical. Adaptive corruption is covered only in Rime in turns, for helpers and packed responses, by [Theorem 1](../../proofs/packed-responses.md#2-the-packed-response). In Rime in turns, second listings are covered only for forgery with too few approvals.

## Comparison

The changes are most useful when responses dominate the traffic, that is, in small groups with Gaussian pieces and few rounds, where only the signers take part. [Two-round Pingo](../test-hidden/pingo-two-rounds.md) already uses the same packing for its responses, with a prime close to 2,000.

The comparison with [Frazil](../test-hidden/frazil.md) turns on the size of the group. In Frazil all holders must take part, but only before the message. Its bytes per signer [fall as the group grows](../../proofs/frazil.md), whereas each added worker raises the number of attempts that local tests need. For this reason the changes are a better fit for the smaller groups, and for Gaussian pieces than for stock ones.

Under a long-term key, not much is gained from three optimisations used in other designs, namely a fixed coefficient in the challenge, a ranked choice among challenges, and a commitment refined in stages.

## Limitations

- The seeds of any $`f + 1`$ holders reveal the key, since between them they hold all seeds and therefore all classes. With unpacked responses, a ramp stays secure for longer.
- Every party that sends shares must respond to every call; a false share cannot be attributed to its sender.
- Both seeds and work grow fast as the group gets larger. Each holder keeps a seed per set of $`f`$ of the other holders, which comes to 15 seeds for 7 holders with two cheaters, 84 for 10 with three, and 495 for 13 with four. Every seed is a stream that has to be expanded.

## Related work

[Hoffstein et al.](https://eprint.iacr.org/2014/457) draw a signer's vector in a public class modulo $`p`$ (section 2.6); our classes are based on this idea. [SPRINT](../../references.md#sprint) packs Schnorr responses across signatures, while our design packs coefficients. The late shift originates with [Groth and Shoup](../../references.md#gs21-presig), in [Shoup's](../../references.md#shoup23) form for Schnorr. [ML-DSaaS](../../references.md#ml-dsaas) opens commitments of local tests beforehand, with a fresh salt supplied by an honest client or relayer. [Fischlin's](https://doi.org/10.1007/11535218_10) simulator puts the winning challenge among many, similar to the way ours picks its listing.
