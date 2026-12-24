# Frazil on the votes of a view

The construction below lets the validators of a consensus protocol share one long-term ML-DSA-65 key and sign a block with it either at the moment the block becomes final or one network delay after finality. To do this, the signers attach the messages of [Frazil](../test-hidden/frazil.md) to the consensus votes. The ingredients are Frazil, [robust Frazil](../test-hidden/frazil-robust.md) and the quorum lock of [Freshet](freshet.md).

## Setting

The protocol has $`N = 3f + 1 \le 25`$ validators, a limit set by the number of seeds, one for each set of $`f`$ parties. The adversary statically corrupts $`f`$ of them and also controls the network. Verifiers run ML-DSA-65 exactly as FIPS 204 specifies it, under one long-term key whose $`\mathbf{t}_0`$ is public. The heart of the security argument is key-only forgery against ML-DSA-65 with the hash programmed. The machinery rests on ML-KEM, on ML-DSA-87 and on hashes modelled as oracles, and a key serves this form only.

## Frazil after the message

When the message is known, Frazil opens three small values in sequence:

- a *coin*, from which the challenges follow;
- a *masked number* for each attempt (an attempt pairs one nonce with one challenge), which cannot be computed without the challenge;
- a *response*, opened only for an attempt that passes ML-DSA's rejection test.

Every value needs the one before it. When Frazil runs through a coordinator, the signature is ready five network delays after the block is final. A delay is the time one message takes to cross the network.

## Mapping the steps onto the votes

Consensus protocols like Simplex, which Commonware uses, already have each validator send messages to all validators. Within a view, the leader proposes a block and the validators answer with notarize votes. Those prompt finalize votes, and once enough finalize votes are in, the block is final. Each of Frazil's values can travel with a vote:

1. the coin accompanies the notarize vote;
2. a party holding the coin knows the challenges, so its finalize vote carries its points of the masked numbers;
3. the response is sent to the leader at finality.

One delay after finality, the leader has the signature. None of these steps holds up a vote, and consensus never inspects any of them.

## Quorum locks

When a coordinator is used, every request lists its signers. On the votes there is no such list, and each step must succeed with any $`T = 2f + 1`$ messages. Freshet handles this with a [quorum lock](freshet.md#the-salt-and-the-first-lock), a value that opens as soon as any $`T`$ parties reveal their parts and remains hidden while fewer have done so.

The lock is a polynomial $`\Phi(X, Y)`$ with degree $`2f`$ in $`X`$ and degree $`f`$ in $`Y`$. Party $`i`$ has the row $`\Phi(i, Y)`$ and the column $`\Phi(X, i)`$. The hidden row $`\Phi(0, Y)`$ is the locked value, and interpolation in $`X`$ through any $`T`$ revealed rows recovers it. From its column, party $`i`$ also learns $`\Phi(0, i)`$, one value of the hidden row, and it uses this value later to check what it receives.

Freshet deals fresh polynomials in every view. Here the polynomials are computed from seeds, so no messages are spent on them.

## Lock polynomials from seeds

Each set $`U`$ of $`f`$ parties has a seed, and every party not in $`U`$ holds it. The seed expands to a polynomial $`g_U`$ of degree $`f`$, and $`\phi_U`$ is the fixed polynomial of degree $`f`$ vanishing at the parties of $`U`$. With these, the polynomial

```math
\Phi(X, Y) = \sum_U \phi_U(X)\,\phi_U(Y)\,g_U(X)
```

has the degrees of a quorum lock. Polynomials of this form are called lock polynomials here, and each lock below is assembled from a few of them. The term for $`U`$ is zero on the row and on the column of any member of $`U`$. This lets each party compute its row and column using only the seeds it holds.

The $`f`$ corrupt parties are themselves one of the sets $`U`$, and none of them holds its seed. From their side, a lock polynomial keeps hidden the $`f + 1`$ coefficients of that one $`g_U`$, and every honest row shows one value of it. In a small example, four parties with one corrupt give $`T = 3`$, and the hidden $`g_U`$ is then a line. One honest row shows the corrupt party a single point of that line. A second opens the polynomial, because the corrupt party's row and the two honest rows form a quorum of three.

**The coin** is $`\Phi(0, 0)`$ for a linear combination of three lock polynomials. The coefficients of that combination are hashes of the digest of the list, which covers the block and all that the leader names for it (below). Because of this, rows revealed for different blocks or lists cannot be put together.

**The verdict** of an attempt is a hidden bit $`b`$, either pass or refuse. Frazil's test leaves every party $`i`$ with a share $`b(i)`$ of it. The test of an attempt uses up a *kit*, Frazil's comparison material. Every kit has two more lock polynomials, $`\mathsf{S}`$ and $`\mathsf{D}`$, and party $`j`$ reads two seeds off its columns of them:

- a reject seed $`\mathsf{S}(0, j)`$;
- an accept seed $`\mathsf{S}(0, j) + \mathsf{D}(0, j)`$.

The $`g_U`$ in $`\mathsf{D}`$ are all constants. This keeps the degree of $`\mathsf{D}`$ in $`X`$ at $`f`$. Party $`i`$ reveals the row $`\mathsf{S}(i, Y) + b(i)\mathsf{D}(i, Y)`$. Multiplying by the share lifts the degree in $`X`$ back to $`2f`$. Any $`T`$ such rows interpolate to $`\mathsf{S}(0, Y) + b\mathsf{D}(0, Y)`$. At $`Y = j`$ its value is party $`j`$'s accept seed if the attempt passed and party $`j`$'s reject seed if the attempt was refused. The points of the response travel encrypted, each under the accept seed of the party it belongs to, and the response stays shut unless the attempt passed. The shares $`b(i)`$ go out unpadded in the repair step below. A party accepts the verdict they encode only if $`T`$ of them lie on one polynomial of degree $`f`$. A false share can otherwise make a refused response open. [Moulin on a quorum](../test-hidden/moulin-quorum.md) assembles such keys from pair keys for groups of up to 128 parties, and its messages are longer.

## Signing within a view

A leader names attempts out of its own supply of prepared attempts, and the other parties refill that supply at a fixed rate. Batches, audits and commitments are those of robust Frazil, with this leader as the coordinator. As there, a party joins a batch only on a request that holds its own fresh salt, and takes the commitment of an attempt once, since one nonce can otherwise be answered under two challenges. It counts the attempts and the batches that it joins under the key, over all leaders and restarts, and refuses past $`2^{64}`$. A view proceeds in three steps, List, Mask and Release.

1. *List*, with the notarize vote. A party writes to memory the attempts, the kits and the coin that the leader has named for this block. It accepts a list only if the coin is not yet used, since a used coin lets the leader know the challenges ahead, and if the attempts and kits on it are distinct and not yet used. Otherwise a leader names an attempt twice, in one list or again later, and in this way gets one nonce answered under two challenges, which betrays the key. All items must come from the supply of the leader that names them. The party forms the message representative $`\mu`$ itself, from the header and the context string of the key, since its response could otherwise sign another message. The *digest of the list* covers the key, the leader, the view, the form, $`\mu`$, the coin, each attempt with its commitment and each kit. If it leaves out $`\mu`$ or an item, a corrupt leader learns about the secret test. The party sends its row of the coin, and a hash of this digest and $`\Phi(0, i)`$ as a check.
2. *Mask*, with the finalize vote. After confirming the coin, a party computes the challenges and sends out its points of the masked numbers.
3. *Release*, when the party's node regards the block as final. The party sends the leader one message for every attempt, made up of its row for the verdict and its point of the response under its accept seed. Chaining the messages as Frazil does means that the first passing attempt opens while all later ones stay closed.

A party frees the attempts behind a pass in two cases only: it is shown a hash of its own accept seed for the passing attempt and of its reject seeds for all earlier ones, or it takes the verdict *pass* in the repair step below. Freed attempts leave the list for good, and a list frees or spends only the attempts that it still holds. A list that closes spends all that it holds. Dropping any of these rules lets one nonce be answered under two challenges. Kits and coins that a list has named are never freed.

## Validating unpadded values

When a coordinator is used, pads and keys that open solely on true values neutralise a false coin or a false number. Here points go from party to party unpadded, which means a party has to be sure of each value before it moves on. Both of its checks are built from MACs under pairwise keys, which the parties set up through ML-KEM and never take from seeds. A MAC covers the step, the digest of the list, the position and both ends. All counts are of distinct senders, and a party counts its own message only from the step that sent it, never from the network. Without these rules a corrupt party picks a challenge, learns about the secret test or has a true response refused.

- *The coin.* Any candidate for the hidden row of the coin that passes $`T`$ checks has passed $`f + 1`$ honest ones. The hidden row is of degree $`f`$, and those honest checks fix it.
- *One challenge per attempt.* These $`T`$ messages also show that $`f + 1`$ honest parties have recorded the attempts listed for this block. The $`f`$ corrupt parties leave $`2f + 1`$ others, too few to hold two disjoint sets of $`f + 1`$ honest parties. Hence an attempt is answered under one challenge at most.
- *The masked numbers* use sharings of degree $`f`$. A party releases on numbers only if their $`T`$ points fall on a single polynomial of that degree: $`f + 1`$ of those points are honest, and they determine it.

A leader that shows two blocks on one attempt therefore gets a quorum for no more than one of them, and no block is released unless it is final. Both branches of a fork can end up signed without the key being revealed.

## Recovery from false messages

In $`X`$ the rows are of degree $`2f`$, too high for correcting $`f`$ false rows out of $`3f + 1`$. This sends the parties back to values of degree $`f`$, which can be decoded. Should the coin's rows fail, the parties send their values of the hidden row, and a party takes the coin from them only if $`T`$ lie on one polynomial of degree $`f`$. A party sends its value only once it holds List messages on its own list from $`T`$ parties. Otherwise a corrupt leader that shows two blocks on one coin learns both challenges early and picks one. If the rows of a release fail, a repair step goes through the list one attempt at a time, and no party joins it before its node regards the block as final and it has accepted the masked numbers up to the attempt at hand. It opens the verdict, and the response only on a pass, where it stops. A party joins the repair of an attempt only once it knows each earlier attempt of the list as refused: it has taken the verdict itself, or it was shown its own reject seed. Otherwise an attempt behind a pass is answered in the repair and again in a later list, which gives the key. Short tags computed from the columns point to the sender of a false row, and the receiver shuts that sender out from then on. In sum, within the steps of a view a false message either acts like silence or costs a few delays and lets its receiver identify a corrupt party. A lie before the message can cost a batch, and false noise comes to light only by chance.

## Skipped views

Here the coin opens on blocks that may never be final, and a signature on such a block has to be treated as a forgery. The reduction programs the hash at the challenge of an attempt that will pass, and a forgery at that point would solve nothing. Yet the verdict remains closed. The attempt was a refusal with probability at least 0.412, since [Frazil's test](../../proofs/frazil.md#5-the-theorem) passes with probability under 0.588, and in that case the hash was not programmed. The argument used for [early sessions](every-block-keys.md#latency-after-finality) applies, as it does to [late approval in Frazil](../../proofs/resets-lift-seeds-options.md#4-late-approval-for-frazil), and the bound is weaker by a factor of $`1/0.412 \approx 2.43`$, or 1.28 bits.

The verdicts of a skipped view must never be opened, and its attempts are lost as a result. A leader that lets its view fail spends its own supply, and should its block reach the chain anyway, the next signature covers it through the parent's digest.

## Signing at finality

If no vote carries a share, the delay [cannot always stay under one](every-block-keys.md#latency-after-finality) once timeouts reach three delays and $`f \ge 2`$. Two other forms deal with this by sending Release with the finalize vote itself. In these forms the verdict and the response have to be kept closed until $`f + 1`$ honest validators have voted to finalize, since after that many votes the view can no longer be skipped.

- *Early announcement.* The next leader builds its block the moment it sees the preceding proposal, and sends the header immediately. All three steps come one delay earlier, and Release is guarded by another lock polynomial. The content of a block is decided one delay sooner. Leaders have to come in a fixed order, and on a chain that votes on early proposals straight away the form has no room. A corrupt leader can, moreover, cause the following block to be dropped, which wastes that list.
- *Garbled tables.* [Frazil in two rounds](../test-hidden/frazil.md#signing-in-two-rounds) evaluates the test on garbled tables, and this lets the masked number and the verdict travel together. Here the labels of those tables become rows of lock polynomials, the way they do in [Freshet on a long-term key](freshet.md#extension-to-a-long-term-key), and the lock polynomials lock them. Frazil's third round reappears as the repair step. That step works without a table and, once a step for terms is added, points out whose label, table or term was false. This form exists only as a sketch.

In the three-step form the leader decides, list by list, whether it may release on the finalize vote, and the public parameters of a key accordingly name the forms it admits. A party refuses a list in any other form. It releases on its finalize vote only in a list under the further lock, only if it has cast this vote for this block in this view, and only if the key serves the committee of the view. Without the lock one such release shows the verdict. The repair step waits for finality in all forms.

## Comparison

The gain is latency. The signature is available at finality or one delay after, where [robust Frazil](../test-hidden/frazil-robust.md) through a coordinator takes five delays. [Freshet on a long-term key](freshet.md#extension-to-a-long-term-key) also rides on the votes. It is a sketch over ideal preprocessing, with its core resting on ML-DSA-65's lattice problems, whereas this design rests on the standards and does far more work. Most of the bytes go into preparing nonces, and most signers through a coordinator send less. Short-lived keys, such as [Freshet](freshet.md)'s, remain far cheaper.

## Limitations

- **The key can be recovered from the stores of any $`f + 1`$ validators.** A store contains seeds, shares and pairwise keys on disk. The key is also exposed to one cloned signer process acting with $`f`$ corrupt parties. With BLS it takes $`2f + 1`$ shares.
- **The two forms without delay couple the signer to the votes.** An attacker who has read the stores of $`k \ge 1`$ signers and holds the vote keys of $`f + 1 - k`$ other validators can sign a block that is later skipped.
- **Attempts are lost to skipped views and restarts.** Prepared attempts, kits and coins live in memory only, beside the records of their use, and a restart spends them all. A party that reloaded an attempt without its record could join a second quorum on it, and two responses on one nonce give the key. So one restart, with $`f`$ parties silent, voids the supply.
- **Identification of corrupt parties is local**, and each honest party has to identify all of them independently. With 25 validators, eight corrupt parties can hold up $`8 \cdot 17 = 136`$ lists at the coin and the same number at the release, and more if several lists are running concurrently.
- **A fault in an unpadded point** shows up as an error that is a function of its party's shares, which puts that party among the $`f`$.
- A block whose first list of attempts all fail is signed a few delays later. Corrupt leaders' blocks may go unsigned. A block may end up with several signatures, and strong unforgeability is not addressed.
- Corruption is assumed static, and the setting classical. The security argument follows Frazil's and is a sketch, as are the garbled form, progress and [the move of the key](../test-hidden/seed-key-moves.md) across committees.

**Related:** [Frazil on a chain](frazil-on-a-chain.md) and [the bounds on two votes](../../proofs/lower-bounds/two-votes.md).
