# The relay game

A simulator for [Relaying merged proofs](../../../notes/wallets/merged-proof-relay.md): the game of its Appendix A, the vouching rule of its Appendix C, the other rules and the attacks. The simulator needs only Rust, and a run repeats exactly from its seed.

`sh run.sh` writes three files, in about 12 minutes on 40 cores.

- `quiet.out`: every rule with no attack, on twelve seeds. Each cost is printed beside its allowance.
- `standard.out`: 36 fixed attacks on six seeds, with the damage added over a quiet run.
- `tuned.out`: families of attacks with one-unit bodies on three seeds, and the worst of each family again on twelve new seeds.

`python3 figures.py` then prints `figures.out`: the ratios of a miner's traffic, which it takes from `quiet.out`, and the page's other small calculations.

One case runs in seconds: `cargo run --release try vouch 1,2,3 drip,level=1,every=20,scene=NoMerger,rate=7`.

| Rule | What it is |
|-|-|
| `reference` | Line 10 of Appendix A |
| `fetch` | The same, with mergers that stamp new payments every 11 s. Miners join a stamp that covers 16 unmerged payments, and gather the rest every 20 s |
| `vouch` | Appendix C |
| `scatter` | The same, with links to random old addresses |
| `uncapped` | The same as `vouch`, without the limit of 1,000 units in line 19 |
| `never-cut` | The links, pools and rounds of `vouch`, with no word ever dropped |
| `oracle` | `vouch`, where nodes refuse the attacker's addresses and miners know which heads are real |
| `single` | `vouch`, where miners link to one fixed merger and to nobody else |

Prices and pools are in `base.rs`. The network, chain, wallets and meters are in `sim.rs`, the rules in `relay.rs` and `miner.rs`, the scripts in `attack.rs`, and the scoring in `main.rs`. Nodes run on timers that fire every 0.1 s. Under `reference` and `fetch`, pools are those of line 6 of Appendix C, except that a replacement inherits its rivals' room. The attacker's junk words are proved ahead of the run. Against `fetch`, the attacker consults a miner's pool, which is announced under that rule.
