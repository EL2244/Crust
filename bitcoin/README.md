# Spending policies for Bitcoin

**A prototype for Bitcoin's local test network (regtest). It has not been audited. Don't use it with real coins.**

You write who can spend a coin and when. Crust compiles that to a Bitcoin script and has Lean prove the script's bytes.

```
bitcoin policy vault;

key owner;
key backup;

spend now {
    signed by owner;
}

spend recover {
    signed by backup;
    after 144 blocks;
}
```

```sh
./crust bitcoin examples/bitcoin/vault.crust --network regtest \
  --key owner=0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798 \
  --key backup=02c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5 \
  --out-dir build
```

Those two are well-known example keys: anyone can spend what they lock. `build/` gets the script, its address, the
witness for each way to spend, and the proof receipt. The script is written only if it is proved. The command needs
Lean 4.36.0, and public keys only: never give it a private key.

## The language

- `signed by a;` or `signed by 2 of (a, b, c);`. Signatures go in the order of that list.
- `after 144 blocks;` The coin must be that old, from 1 to 65,535 blocks. The wait starts when the coin confirms, and
  moving the coin to the same address starts it again.
- Up to 8 ways to spend. Any one of them is enough.

This is not the language for Solana programs. A Bitcoin script only decides whether a coin may be spent. It has no storage
to update, so a program such as `piggy_bank.crust` cannot become one. There are no hash locks, no fixed dates, no
Taproot and no limits on where the coins go.

## What is proved

[BitcoinPolicy.lean](BitcoinPolicy.lean) models the opcodes that the compiler uses. Its theorems hold for every policy in
the language, not only the examples:

- **Only these spends.** If the script accepts, then enough keys of one way signed, and the coin was old enough.
- **Each way works.** If enough keys of a way signed and the transaction claims the age, some witness is accepted.
- **Exactly these witnesses.** The script and the policy agree on every possible witness.

For each compiled script, Lean reads the actual bytes and checks that they are the ones the theorems are about. The Python
compiler is not trusted.

**What it relies on:** that the model matches Bitcoin's rules for these opcodes, Bitcoin's own signature check and
SHA-256, and BIP 68, which makes nodes enforce the age. It says nothing about fees, wallets, key storage, or what someone
agreed to by signing.

## Compared with Bitcoin Core

`core_check.py` starts a private Bitcoin Core node with no connections, and asks it about real, signed transactions.
With the official Bitcoin Core 32.1:

- The vault behaves as written: the owner can spend at once, and the backup key is refused one block early and accepted
  at 144. A script compiled without the wait lets the backup key take the coin at once, and Lean refuses that script.
- 4,650 good and altered spends of 93 policies (three runs, most policies random): Core and the Lean model agree on
  every one. Core accepted 1,229 and rejected 3,421. [core-comparison.json](core-comparison.json) is the first run.
- Waits in those spends go up to 256 blocks. For longer ones we checked only that Core reads the number correctly.

```sh
python3 -m bitcoin.core_check --bitcoind /path/to/bitcoind --policies 30 --cases 50 --seed 1
```

The same seed and the same Core version give the same file. The other two runs used seeds 2 and 3.

## Where this stands

Crust's [acceptance plan](https://github.com/Solizardking/Crust/blob/main/docs/bitcoin-script-target.md) for a Bitcoin target
has five gates. This prototype offers evidence for the first three: the meaning and limits above, a checked link from the
policy to the script's bytes, and a comparison with an isolated Bitcoin Core. **The fourth is open: nobody independent has
reviewed or repeated this.** The fifth asks for no deployment, real keys or real transactions, and there are none here.
Until the fourth is met, this is a research prototype and not a claim that Crust supports Bitcoin.

The wait is counted in blocks, not in days. Blocks take about ten minutes on average, but no wait is exact in clock time.
