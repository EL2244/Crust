# Leakage budgets under a long-term key

A flooding signer's key is good for a fixed number of signatures, because every signature leaks a little of it. This page outlines two designs that draw down the resulting leakage budget more slowly. In the first, a signer that ordinarily runs the rejection test resorts to flooding only when it has no preprocessed nonces. In the second, a helper that holds no share of the key injects noise into each session, leaving the corrupt parties a noisier view of the key. Both start from [flooding](flooding.md) and [unaided Moulin](../test-hidden/moulin-unaided.md).

## Background

[Whiteout](flooding.md) uses *flooding*. Each signer masks its share of the key with a wide nonce and, running no rejection test, needs no preprocessing. A small amount of the key leaks with each response, and the key can sign only a limited number of times. The limit can be regarded as a budget. A key that spends its budget rarely, or spends it under more noise than the corrupt parties can remove, lasts a great deal longer than the limit suggests. Of the two designs below, the first does the former and the second the latter.

## Flooding when no batch is ready

Unaided Moulin tolerates $`f = T - 1`$ corrupt parties, and its rejection test removes any cap on the number of signatures. It preprocesses its nonces in *batches*, and each batch is bound to one signer set. When a party drops out, the next signature is held up until a batch has been prepared for the changed set. Nothing else in the design is as expensive as this wait.

While they wait, the parties can sign the message with Whiteout at its wide set instead, reusing Moulin's shares of $`\mathbf{s}_1`$. This fallback goes by the name *cold start by flooding*. A few commitments are sent one round early, after which a session completes in two rounds. Each request states whether its *mode* is batch or flood, and masks and commitments are labelled differently in the two modes.

### Leakage budget

To absorb what flooding leaks, the key must be drawn wider than its security level dictates. In a [lopsided](../test-hidden/moulin-keys.md) key, $`\mathbf{s}_1`$ is wide and $`\mathbf{s}_2`$ narrow. The difference is invisible to the verifier, and the surplus makes up the leakage budget. The wider the key, the higher the price of each signature from a batch, and the more floods the key can afford.

### Accounting

Each party tracks its own leakage in a *ledger* and floods only while its *allowance*, the part of the budget that it may have spent by now, has room for the charge. The ledger lives in memory and runs on a clock: a counter on disk would roll back when the disk is restored. When a process starts, its allowance is zero. The allowance accrues at a fixed rate for as long as the party's committee (the set of parties that holds the key for a period) is certified, up until the key's end date. As in Whiteout, the rate gives each party at most $`1/(N - T + 1)`$ of the budget over the key's life, since $`T - 1`$ corrupt signers can sign with each honest party in turn. A replacement process cannot learn what its predecessor spent and begins again at zero. A restart can thus only lose allowance, never gain it, so long as the old process has ended.

Restarts thereby govern how often flooding is possible. A fixed set of signers can flood only as often as its most recently restarted party allows, while a coordinator that is free to choose takes the 17 of 25 with the largest allowance.

### Security

In the sketch, the flooded sessions are treated as side information on the key. At the end, all their answers are simulated from one [noisy copy](../across/patterns.md#4-the-attack-is-the-simulator) of $`\mathbf{s}`$ (the key plus Gaussian noise). Then, for static corruption and classical queries, the combined signer retains unaided Moulin's bound except for what flooding contributes. This signer signs from batches and floods when no batch is ready. Flooding contributes in two places: the final MLWE problem is given the noisy copy, and Whiteout's terms and factors are added to the bound. At 25 parties [the commitment term](../../proofs/whiteout.md#4-the-proof) $`(Q+1)^2(2N+3)/2^{384}`$ outgrows unaided Moulin's [statistical error](../../proofs/moulin-unaided.md#3-the-theorem) of $`2^{-65.6}`$ at $`2^{156}`$ hash queries or so. The argument goes through only if unaided Moulin's proof has three properties:

1. The proof ends with a game in which honest shares of $`\mathbf{s}_1`$ occur only within sums over a set's honest signers.
2. In that game, $`\mathbf{s}`$ enters only through $`\mathbf{t}`$.
3. Its steps are valid for each fixed key and for any side information about it.

It is open whether unaided Moulin's share conversion and resharing satisfy these conditions. To estimate how much of the key is still hidden after a given number of floods, one can run the primal attack at the variance that the noisy copy leaves and model the key as Gaussian. [Dachman-Soled et al., 2020](../../references.md#ddgr20) (section 4.3) make estimates of this kind.

### Benefits and costs

Signing need not stall when a party drops out, but only within the allowance. Cold starts are rationed: none in the first days after a restart, and almost none for a fixed set whose parties restart often and at different times. The assumption shifts one rung farther from ML-DSA, to MLWE with a Gaussian hint (the noisy copy) on a non-Gaussian secret. Signing is also a weaker notion here. With the coordinator picking the mode, one honest approval counts as signing. Whiteout has the same rule.

Two other designs cut the wait for a new batch without removing it. Both presuppose a setup among all parties. [A lasting engine key](../test-hidden/moulin-lasting.md) trims bytes without saving a round. [Glaze on a menu in fewer rounds](../test-hidden/glaze-menu-rounds.md) is ready for a new set within a few rounds, but it tolerates only one corrupt signer other than the coordinator, its core is secure under lattice problems at parameters unlike ML-DSA's, and it is a variant whose lifetime is limited, with a proof for $`2^{44}`$ attempts by each party.

[Luo et al., 2021](https://arxiv.org/abs/2106.15335) (section 5.1) take the same approach to a privacy budget, releasing it over time. A related allowance appears in [RFC 10033](https://www.rfc-editor.org/rfc/rfc10033) (section 5.8). There, a finite supply of signatures is split across time windows, and a device that has lost its state waits for the next window.

## A helper that adds noise

Whiteout's budget [divides twice](flooding.md#division-of-the-budget-among-signers). Here $`\sigma^2`$ is the variance of the summed nonce. First, an honest signer holds only $`1/T`$ of it. Second, the $`N - T + 1`$ honest parties draw on one budget, as $`T - 1`$ corrupt signers can sign with each of them one after another.

A *noise helper* targets the first division. It holds no part of the key. It coordinates the sessions and adds one more nonce, drawn by the helper, carrying a fraction $`\varrho`$ of $`\sigma^2`$, while the signers' nonces account for the rest. Responses arrive at the helper encrypted under keys that it erases after each session, and the only thing it releases is their sum. With an honest helper, the $`T - 1`$ corrupt signers view the key through noise of variance $`\varrho\sigma^2 + (1-\varrho)\sigma^2/T`$. For $`T = 17`$ and $`\varrho = 0.5`$ that comes to 53% of $`\sigma^2`$, whereas without the helper it is 6%. The leakage is tracked in one ledger at the helper, which records the charge of a session before it forwards the openings.

A fixed set of signers working with the helper reaches a key lifetime comparable to the one that Whiteout, without it, attains only when all parties sign. The helper never counts toward the threshold or in the weights of the parties' ledgers. If it did, an adversary acting as the helper could run a session of $`T - 1`$ parties, whose Lagrange weights interpolate at a degree one too low, and see a multiple of the key (for instance $`N - 1`$ times it, when party $`N`$ is honest and signs in place of party 1) at the charge for the key itself. The signers' nonces get narrower, and Whiteout's proof imposes a minimum width on each nonce, which on [its wide set](../../specs/whiteout.md#2-parameters) allows 157 signers. When the helper is used, slightly fewer than $`157(1-\varrho)`$ parties can sign together.

### Compromise of the helper

An adversary that reads the helper's memory holds the keys it finds there, and can act as the helper from then on. The time during which it can do so is the *compromised period*. Over that period the corrupt signers see the variance reduced to $`(1-\varrho)\sigma^2/T`$, 3% in the example. Three rules bound the loss.

1. The helper's keys expire at the end of a *term*, such as an hour by each party's clock, and successor keys, made at most one term ahead, arrive over a channel outside the compromise's control. A notice of compromise cannot end the compromised period; the network may withhold such a notice from an honest party.
2. Parties track leakage at all times. A party cannot tell the compromised period apart from any other, and so it maintains Whiteout's ledger without a break. It does not suffice to count answers: a false helper can request the narrower nonces sized for a session of all $`N`$ parties, then complete only those sessions whose challenges weigh most on one root of the ring. This way, one answer leaks many times the mean.
3. Allowance starts at zero with the process and accrues at a fixed rate until it reaches a bound. Unbounded, a party's unused allowance could be drained during one compromise. Before it opens a nonce, a party earmarks the largest charge the session may incur; that amount is a *reservation*, and the bound is counted in reservations.

As a result, the key's budget is divided in two. One part is spent through the helper's ledger, and the other is set aside for compromised periods. We expect Whiteout's bound, plus terms for the links to the helper, to hold on the same MLWE instance if these periods do not overrun their part. The setting is static corruption, with reads that leave the helper unchanged and betray none of its later draws, and one smoothing step is open.

[Passelègue and Stehlé, 2024](https://eprint.iacr.org/2024/1984) let a server with no key add the flooding noise in threshold decryption. In [Ganesh, Magri and Venturi, 2020](https://eprint.iacr.org/2020/204) (section 1.2) a party with no witness adds its nonce to commitment and response, and [Wang et al., 2020](https://arxiv.org/abs/1908.11515) treat the two regimes for differential privacy.

## Limitations

Signing proceeds even when compromised periods overrun their share of the budget. An intruder that lingers on the helper's machine, or controls the channel over which the helper's new keys arrive, compromises every later term, and, helped by $`T - 1`$ corrupt parties, draws a second full budget. After a read, an honest party can also be blamed for cheating, and a restart of the helper halts signing for up to two terms.

Each party must run as a single process. A disk restored while the live process still runs holds the same share and accrues a second allowance, and [no local rule](../walls/leaks-and-counts.md#restored-copies-of-one-party) detects such a copy. Copied memory and false clocks also break the accounting, and in a flooded session a repeated nonce reveals the key.

Allowance, once spent, is gone for good. A coordinator can squander a party's allowance, and a corrupt signer can squander the helper's; such waste costs speed or lifetime but leaves security intact. One source that all honest parties trust certifies each key's committees and their periods. No two committees may accumulate allowance concurrently, or the ledgers multiply, and none of it passes to the next committee. The helper's ledger must reach each restarted or replacement helper intact; otherwise it must grow by the clock, with only one helper running at a time. An intruder able to lower that ledger leaves each party's own rate as the only limit, and those rates permit far more leakage than the helper's budget.
