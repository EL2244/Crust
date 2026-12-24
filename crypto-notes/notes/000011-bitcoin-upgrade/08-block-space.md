# 8. Block space

The [proposal](01-output.md#terms) does not discuss block space, and [zkchesterton asks](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/50) what it would need. The costs lie in moving coins into the new output type, in using them day to day through ECC leaves, and in spending them through SHRINCS backups if those leaves are disabled. The first is that of an ordinary spend, and the second about one and a half times today's. The third can be ten times the second. Two rules could lower it, but only for outputs that were made with them in mind.

The figures assume full blocks and today's rule for weight, and come from [`block_space.py`](scripts/block_space.py).

## Moving in

A new output holds only a Merkle root, so it weighs what a Taproot output does, whatever its leaves. Moving a coin in takes the block space of an ordinary spend today, and no choice of key type changes that.

A million single-key outputs take 70 to 230 blocks to move, depending on their old type and on whether they go one or five to a transaction. [zkchesterton](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/50) and [Ethan Heilman](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/53) scale such figures to the outputs that exist today. If a wallet is making a payment anyway, moving its change takes almost no extra space.

## Day to day

Take a payment with two inputs and two outputs:

| Inputs signed with | Payments per block |
|------|---:|
| Taproot, today | 4,728 |
| P-521 | 3,361 |
| P-521 + secp256k1 | 2,890 |
| Stateful SHRINCS, at its smallest | 2,010 |
| Stateless SHRINCS | 321 |

Through ECC leaves, a block holds about 60 to 70% as many payments as it does with Taproot. A key can safely make at most two stateful signatures of the smallest size ([Chapter 11](11-shrincs.md#the-stateful-mode)). From a balanced tree of a million one-time keys, a block holds 1,537 payments.

## If ECC leaves are disabled

Disabling would leave the new outputs only the last two rows, and their hybrids. The stateless row matters most. Backup keys have good reason to sign statelessly ([Chapter 4](04-backup.md)), and if just one payment in seven is stateless, with the rest at their smallest, those payments fill half the block.

Disabling does not make anyone move their coins. [Pieter Wuille](https://delvingbitcoin.org/t/3485/1) describes it as an instant conversion to SHRINCS, in place of a second migration. Each output pays for its backup leaf only when its owner next spends it.

Say Alice has five outputs, whose backup leaves are [salted](04-backup.md#it-shows-in-every-spend) as in Chapter 4. Spending them after disabling takes five stateless signatures, about 30,000 WU. If disabling comes without notice, that is what Alice pays. With notice, Alice can first merge them into one output through their ECC leaves, and the two steps together take 8,500.

So on fees alone, notice gives an owner of several outputs a reason to move. An input weighs 402 WU before the cutoff and about 6,000 after it, so merging is cheaper even at many times the usual fee rate. That demand could fill blocks just when contracts need their pending spends to confirm ([Chapter 2](02-disabling.md#spends-in-flight)).

The first of the two rules lets one signature serve all of a transaction's inputs under one key. [Faycal finds](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/196) that such *sharing* cuts the cost about fourfold, for an owner like Alice. It also removes most of what Alice would save by merging early. In [our version](10-shared-signatures.md) of sharing, each input after the first weighs 307 WU, or 506 with SHRINCS + P-521. That is near what it weighs through an ECC leaf.

| Each owner spends five outputs | Blocks per million outputs |
|-------|----:|
| With five stateless signatures | 1,520 |
| After merging them through ECC leaves | 420 |
| With one shared stateless signature | 380 |
| With five stateful signatures, at their smallest | 220 |

Sharing helps less with everyday payments, since each transaction still needs one signature. If both inputs have the same key, it takes the 321 payments per block to 585.

## A discount for SHRINCS bytes

The second rule is to charge less for the bytes of a SHRINCS signature. [ZmnSCPxj](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/90) suggests weighing each scheme's bytes by the work of verifying them, and [Wuille](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/202) favors an earlier design much like it. The SHRINCS [specification](https://github.com/SHRINCS/shrincs-bip/blob/9a04e765197b8699ba694a9e4be7e29d257aae34/SHRINCS.md) leaves room for this. By its benchmark, a SHRINCS byte costs at most a quarter as much to verify as a byte of today's signatures.

But nodes must still send and store every byte, as [ZmnSCPxj notes](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/51). The extra payments come with larger blocks:

| Weight of a SHRINCS byte | Stateless payments per block | Block size (MB) |
|----|----:|---:|
| 1, as today | 321 | 3.8 |
| 1/4, to match verification time | 1,057 | 13 |
| 1/39, to match P-521's payments | 3,361 | 40 |

The last row would also break the validation budget of [Chapter 6](06-validation.md), since its checks can take almost twice the time of the 80,000 Taproot checks that a block may hold today.

Give the discount only to valid signatures, and one might expect no such blocks while SHRINCS remains a backup. But a stateless signature consists mostly of values that the verifier just hashes, and a signer is free to choose them. [Galteland and Gjøsteen](https://eprint.iacr.org/2019/574) noted this for some of the values in SPHINCS+. We [made a valid one](scripts/shrincs/payload.py) in which 5,072 of the 5,777 bytes are text of our choosing. A discount for SHRINCS is therefore a discount for storing any data, and at a weight of 1/4, blocks of such signatures would approach 16 MB, seven eighths of it data.

## Neither saving reaches old leaves

Discounted bytes would need a new kind of witness, hidden from today's nodes, so Wuille sees the discount as [a later step](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/202). But a later soft fork cannot make an existing leaf cheaper, whether by a discount or by sharing. Old nodes would still demand that leaf's full signature, at its full weight.

Active wallets would pick up a later saving with their change. Coins that stay put would pay the full price once. To reach those coins, a saving must be in the first rules, or be prepared for in the first wallets. [Chapter 10](10-shared-signatures.md#can-this-be-added-later) shows how a wallet can prepare, with one spare leaf.

---

[Contents](README.md#contents) · Next: [A payment channel](09-channel.md)
