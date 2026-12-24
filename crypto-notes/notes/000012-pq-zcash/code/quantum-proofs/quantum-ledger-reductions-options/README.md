# Code for the options of the quantum reductions

These scripts go with [the supplement on options](../../../notes/quantum-proofs/quantum-ledger-reductions-options.md). They need Python 3, and those in `toys/` also NumPy. Each `NAME.out` is the output of `NAME.py`.

## Figures

Run a script in `readings/` with `python3 NAME.py`. The scripts take the parameter sets, the ideal values for the hash and the allowances for honest work from [the shared modules](../../shared/ledger-readings/). Section S3 of [the supplement on the clock](../../../notes/quantum-proofs/quantum-ledger-reductions-segments.md) explains these.

| Script | Section | What it computes |
|-|-|-|
| `energy_compare.py` | S4 | The slowdown $T_2/T$ and the weight on Fill's collapsing gap, with nested filters and with the flat energy, both tuned in the same way, and the length of Cut's window, all as $\log_2$ |
| `tag_bytes.py` | S5 | Sizes with no tags, with pairs of shares and with single shares. After `kept` come the on-chain bytes per payment, with the digests that the classical hash bounds L and C of Section S9 ask for; the page quotes `L`. The base and wide sets are labeled 112 and 128, after the bits of their classical bounds, which the first line for each set gives at 1/2 and $2^{-20}$ |
| `tag_levels.py` | S5 | The $\log_2q$ at which the bound with tags reaches each probability, beside the other two ledgers, under hash bounds Y and R |
| `two_extractors.py` | S10 | The term for collisions that span both parts of the chain, with all calls valued as superposed and with the replays valued as classical. It states its few constants itself |

## Small numerical checks

The scripts in `toys/` try the lemmas on small matrices and small fields. Run `bash run.sh` there to write every output. A *control* removes or changes an ingredient of a lemma on purpose, and is allowed to violate the bound.

| Script | What it checks | Controls |
|-|-|-|
| `energy_cover.py` | Lemmas S4.1 and S4.2 | Every line that drops something |
| `energy_epoch.py` | Lemmas S4.3 and S4.4 | Box weights other than (3, 2, 1), which exceed the bound by up to 61 times |
| `energy_join.py` | One whole Fill, followed by Find | |
| `cut_shares.py` | Lemma S4.5 | The window without the factor Dir |
| `tags_game.py`, `tags_provers.py`, `tags_reader.py` | Lemmas S5.1 and S5.2, and recovering a key from shares | A prover that may rewrite a tag after the challenge; too few true shares, or too high a degree |
| `device_leaf.py`, `device_gating.py` | Lemma S11.1, and a step in the proof of Theorem S11.2 | A plain salt in place of the mask; selection that ignores the log |

`channel.py` holds the exact distributions of Dephase and Test. In the scripts for Section S4, `nu` is the stiffness $\mathsf{x}$, `mu` is the penalty's rate $\mathsf{u}$, `eta` is the precision $\mathsf{h}$, and `l0` is $\mathsf{l}$.
