# 6. The cost of validation

Every node runs every script, so Bitcoin limits how slow a block can be to check. The scripts of the [proposed output type](01-output.md#terms) are "Tapscript-like", but Taproot's limits were set for 64-byte signatures. [roconnor](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/93) asks what the new checks will cost, and [reardencode](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/135) what the new limits will be.

Our baseline, *today's worst*, is the slowest block of Taproot scripts. Older kinds of script can be slower still, but [like Antoine Poinsot](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/200) we assume the proposed fix for those, BIP 54.

Two things could make the worst block slower. One is the new signature checks. The other is the mere size of a SHRINCS signature: making room for it in the obvious way lets a script do ten times as much hashing. Both can be prevented.

## What a check costs

Take one Taproot signature check as the unit of time. The SHRINCS [specification](https://github.com/SHRINCS/shrincs-bip/blob/9a04e765197b8699ba694a9e4be7e29d257aae34/SHRINCS.md) gives the worst case for its checks. For P-521 we use 7.4 units, which follows from [instagibbs's early measurement](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/98). Our own verifier, in plain C, takes about 6 to 7, depending on its method, or 4 with the shorter challenge below.

A block holds fewer of the heavier inputs. So the table also gives the time for all the checks in a block full of one-key inputs, with a block of Taproot inputs as 1. SHRINCS's figures are for its smallest signature, and in parentheses for a stateless one.

| Key type | One check | A full block |
|-------|---:|---:|
| P-521 | 7.4 | 4.2 |
| P-521 + secp256k1 | 8.4 | 3.9 |
| SHRINCS | 2.0 (22) | 0.6 (0.8) |
| SHRINCS + P-521 | 9.4 (29) | 2.2 (1.1) |
| SHRINCS + P-521 + secp256k1 | 10.4 (30) | 2.2 (1.1) |

SHRINCS is large but quick for its size, as its authors intended. A block of it takes less checking than a block of Taproot inputs.

## Paying for checks

A hostile miner can do worse than that table, because a script can copy one signature and check it again and again.

Taproot limits this with a *budget*. Each input gets the size of its witness in bytes, plus 50, and each check is charged 50. So a block has at most 80,000 such checks. An honest spender never notices, since a 64-byte signature brings more budget than it uses.

To keep that worst case, the new leaves can charge 50 for each unit of time. SHRINCS signatures pay this easily, with a fifth of their bytes, and have enough left for the other parts of a hybrid.

A P-521 signature brings less budget than it uses, as reardencode points out. Its charge would be 370, and an input with one key has a budget of 288. Even the simplest spend would need padding.

There is room to spare, though. Besides its witness, every input weighs 164 WU, of which Taproot credits only 50. We suggest that the budget be the input's whole weight. The budgets in a block still add up to at most 4 million, so the bound on checking time is the same. Signatures shared among inputs ([Chapter 10](10-shared-signatures.md)) can add a fifth to it ([Appendix E](appendices/e-validation.md#charges)). The one-key input now has 402, and needs no padding.

Multisig can still fall short, a 2-of-3 by 64 bytes. A faster check would close that gap. Faster code is one way to it, if it is also fast on its slowest inputs ([Appendix E](appendices/e-validation.md#the-time-of-a-p-521-check)), and the signature's format offers another. Most of a Schnorr check goes into multiplying the key by a hash, the *challenge*. A well-known variant halves its length, here to 256 bits, which is still as long as the transaction hash that is being signed. This saves 28 to 42% of our verifier's time. At that speed, even Taproot's budget covers a 2-of-3.

## One input runs on one core

[Poinsot](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/200) has a neat alternative, which scales Taproot's charge of 50 by the signature's size instead of its time. That gives 103 in place of 370. Nodes check different inputs in parallel, so the worst block puts all its work in a single input, by repeating one check. If nodes remember each check that passed, the repeats cost almost nothing.

Can one input make many different checks? A bad signature ends the script, and a script cannot contain good ones, since they sign the script itself. So every new check needs a new signature from the witness, which can give a script at most 1,000 items. Beyond 1,000 checks, the work must spread over inputs, and so over cores. In Poinsot's test, with a pessimistic time for P-521, this cache cuts the worst block from 20 seconds to 2.

That argument is delicate. [Poinsot notes](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/201) that it would fail under proposed upgrades whose signatures do not sign the script. Poinsot also considers ECDSA, but there a spender who chooses the keys can make one signature pass several different checks. That gave us an input with 2,772 checks, still far fewer than without the cache.

New kinds of leaf can simply state the limit: *an input may check at most 1,000 signatures*. This holds whatever the signatures sign.

The limit bounds one input, and the charge bounds the block. A charge of 370 keeps a block within today's worst case, on nodes whose slowest check takes 7.4 units, and makes some multisigs pad. A charge of 103 spares them, but allows 3.6 times today's checking, or 2.7 with the cache, and so relies on nodes having several cores.

## Making room for large signatures

A script handles items of at most 520 bytes. The smallest SHRINCS signature has 548, and the largest hybrid nearly 6,000. The proposal does not say how they will fit, a question with [a thread of its own](https://delvingbitcoin.org/t/handling-pq-signatures-on-the-stack). The obvious way is to raise the limit.

But that limit is also what bounds a script's other work, as [BIP 342](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki) notes. The worst block that Poinsot describes fills its spare space with a short pattern: copy the largest item allowed, hash the copy, and drop the result. A block has room for 1.7 million such hashes. No signature is checked, so neither the budget nor the cache sees them.

On our machine that hashing takes 3.1 seconds. With the limit raised to fit the largest hybrid, it takes 33, all on one core.

Restricting the hash operations is not enough. Repeatedly testing whether a large item is zero took 7 seconds. It is safer to list what a script may do:

> **Large items.** The items that a witness gives a script may be as long as the largest signature, counting the [shared ones](10-shared-signatures.md) of Chapter 10. If one has more than 520 bytes, the script may move it, drop it, take its length, or check it as a signature. Any other use, including copying it, fails.

That is enough for multisig, and it allows the length checks that contracts need ([Appendix D](appendices/d-hybrids.md#bounding-the-size-in-script)). Every other operation keeps today's worst case.

The rule brings a second benefit. A signature that cannot be copied is verified only once, even if inputs share it, so every SHRINCS signature that nodes verify has been paid for in block space.

[Appendix E](appendices/e-validation.md) has the charges for other speeds, the ECDSA input and the measurements.

---

[Contents](README.md#contents) · Next: [What is left to specify](07-rules.md)
