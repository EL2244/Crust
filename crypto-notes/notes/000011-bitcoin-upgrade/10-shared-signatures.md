# 10. One signature for many inputs

A wallet with the proposal's [static backup key](04-backup.md) has the same SHRINCS key in all its outputs. Consider one transaction in which it spends 20 of them through their [backup leaves](01-output.md#terms). Signed statelessly, the transaction carries 20 signatures of 5,777 bytes, and little else. They all come from one owner, approving one payment.

Greg Maxwell suggested that [one signature could sweep inputs](https://delvingbitcoin.org/t/2158/15) if their keys share a stateless part. [Faycal](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/196) sets that idea beside designs by billymcbip, Tadge Dryja and conduition, and finds that each makes this spend about 90% smaller. We give an exact rule for inputs under one key, with the same saving, and prove that it authorizes only what separate signatures would.

## Sign the list

The 20 signatures are on 20 different messages. Each input has its own *sighash*, a hash of the transaction that also names that input and the leaf being used. This lets a signer approve one input without approving another, and we want to keep that.

So the wallet puts the sighashes in a list, and signs the list once. This is a simple form of the batch signatures studied by [Aguilar-Melchor et al.](https://eprint.iacr.org/2023/492), who refine a draft for TLS by David Benjamin. They sign the root of a Merkle tree, and need only target collision resistance of its hash. Our messages travel together, so a list serves, and it rests on collision resistance, as sighashes already do.

One input carries a *record*, which holds the key, the list and the signature. Each of the others carries a *reference*, five bytes that say where in the transaction to find the record.

![Three inputs, signed in two ways. In the first, each carries a long signature on its own sighash. In the second, input 1 carries a record with the key, all three sighashes and one signature, and inputs 2 and 3 carry short references to it.](figures/shared-signature.svg)

When a script checks a signature, the node computes that input's sighash as usual and goes to the record. The check passes if the record is validly signed, under the key that the script asked for, and the sighash is on its list. Each further input then weighs 307 WU instead of about 6,000. The weights in this chapter are from [`check.py`](scripts/sharing/check.py).

One price is privacy. The saving goes to wallets that reuse a key, and spends that show the same key can be linked.

## Two details that matter

It is tempting to leave the list out, since a node could collect the sighashes as it runs the scripts. But nodes of different ages do not run the same scripts. To leave room for upgrades, a script that contains an undefined opcode (`OP_SUCCESS`) passes without being run, or under [our rule](07-rules.md#a-key-in-the-wrong-leaf) one that begins with a reserved one. Once a soft fork defines that opcode, a new node would collect a sighash that an old node skips. The old node would find the signature invalid for its shorter list, and the chain could split. In 2018 [Anthony Towns](https://gnusha.org/pi/bitcoindev/20180321040618.GA4494@erisian.com.au/) described this hazard of signature aggregation. Publishing the list avoids it.

The second detail is that each sighash says whether its input carries the record or a reference. Otherwise anyone relaying the transaction could replace every reference with a copy of the record. A ten-input spend would become seven times heavier, with the same fee.

[Appendix F](appendices/f-sharing.md) has the encoding, the proof, and the rule's effects on nodes and signers.

## Can this be added later?

Could sharing be added later, for SHRINCS outputs that exist by then? [Faycal](https://delvingbitcoin.org/t/3454/1) raises this question for a smaller signature scheme, and it also applies to [a lower weight](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/202) for signature bytes.

A soft fork cannot make an existing leaf cheaper. Old nodes must still accept every spend, and they demand that leaf's full signature at its full weight. An ordinary leaf gets only the savings that were in its rules from the start.

A wallet can prepare, though, if the rules reserve a type of key for future use, as Taproot's do. Old nodes accept anything within their size limit as a signature for such a key, even five bytes, so a soft fork is free to say what the signature must be. The wallet adds a *spare leaf* to each output, a second PQC leaf holding its SHRINCS key marked with the reserved type.

Until that soft fork, this signature check protects nothing. So the spare leaf also has a *hash lock*: the spender must reveal a secret whose hash is in the script. The owner guards that secret like a key, and does not use the leaf before the fork. Afterward, the signature is enforced and the secret can be revealed. Since [a thief picks the leaf](05-hybrids.md#a-thief-picks-the-leaf), a wallet whose backup needs both a SHRINCS and an EC signature should require both here. Even so, only the hash lock guards this leaf until the fork.

If the fork brings in our rule, each further input through a spare leaf weighs 407 WU, against 307 had the rule been there from the start. [Appendix F](appendices/f-sharing.md#a-spare-leaf) covers multisig, the handling of the secrets and the size limit that a record needs, and sketches a spare leaf for a scheme that has yet to be designed.

A lower weight calls for one more step, as old nodes count every byte of the witness. In outline, the fork puts signatures in a second witness area, under a new commitment in the block the way SegWit did, and the spare leaf's argument is a single byte. [Pieter Wuille](https://delvingbitcoin.org/t/segwit-commitment-to-post-quantum-witness-data/2702) describes such an area, and a variant in which each input's own witness holds the commitment. New nodes add the lower weight of those signatures to what old nodes count, which keeps their blocks within the old limit.

---

[Contents](README.md#contents) · Next: [How SHRINCS works](11-shrincs.md)
