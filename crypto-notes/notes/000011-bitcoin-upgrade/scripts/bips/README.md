# Bitcoin's test vectors

[`bips.py`](bips.py) runs these on our Schnorr verifier and our model validator, which give the expected result on all of them.

| File | Origin |
|---|---|
| `bip340.csv` | The [test vectors of BIP 340](https://github.com/bitcoin/bips/blob/master/bip-0340/test-vectors.csv) |
| `bip341.json` | The [wallet test vectors of BIP 341](https://github.com/bitcoin/bips/blob/master/bip-0341/wallet-test-vectors.json) |
| `core.jsonl` | A selection from Bitcoin Core's `script_assets_test.json`, as shipped with [btclib 2026.9.30](https://pypi.org/project/btclib/2026.9.30/) |

A test in Bitcoin Core's file has a valid spend and often an invalid one. The selection has the spends of a Taproot output by script, under Taproot's rules, whose opcodes the model covers or whose leaf version is unknown. It keeps at most four tests with the same comment, and none of more than 12,000 characters.
