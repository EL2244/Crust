# Toy models for privacy and liveness of the recursive design

These scripts try the games and lemmas of [the privacy and liveness proofs](../../../notes/zero-knowledge/recursive-privacy-liveness.md) at small sizes, and use that page's terms. Oracles are lazily sampled tables or free terms, the KEM is an ideal toy, and proofs are ideal or absent. They need only Python 3.

Run a script from its own folder with `python3 SCRIPT.py`, adding any arguments shown below. Its saved output is the `.out` file of the same name. All scripts are seeded, so a rerun gives the same output. The longer ones take minutes. A *control* drops one clause or hypothesis of a game, and a *mutant* drops one test or hash input from the honest code. Each counts what then fails.

The scripts have their own words for some things: *form* for a version of a transaction, *cell* for a group of actions, *place* for a seat or an action's position, *ring* for a keyring, *coins* for randomness and *hostile* for malicious.

## public-memos (Part I)

| Script | What it does |
|-|-|
| `leak.py 600` | Runs one honest program on values and on terms (Leak and Sim), with coupled randomness, and compares the two. It has random plays, controls and two aimed distinguishers. |
| `rosters.py` | Replays a plan's randomness, and reuses a label. It includes the attack on our design in which copied keys give an account's view root. |
| `naming.py` | Tests Corollary A1 (signers named by seat) and Corollary A2 (hired provers). |
| `lifts.py` | Checks that honest lifts, caches and reads pass (Lemma H4). |
| `places.py` | Counts exactly the coupling of positions in Theorem B. |
| `policy.py`, `policy_keys.py` | Test Proposition C: the quorum step, the test of fit, and which derivations of keys let a leaf open. |

## encrypted-memos (Part II)

| Script | What it does |
|-|-|
| `wallet.py`, `game.py` | Libraries. The first has the honest code. The second has the paired game of Section II.1, with the rule's verdicts and the stops S1 to S6, and the common game of Section II.2. |
| `walks.sh` | Runs `walk.py` on random paired plays, with controls and mutants, and writes `walk-*.out`. Start it with `sh`. |
| `plays.py` | Aimed plays, each with one clause dropped and then with all in force. Some clauses defeat their play simply by barring its move. |
| `mutants.py`, `address_tag.py`, `outside.py` | Aimed plays against mutants. |
| `lazy.py` | Exact distributions of positions and entries under lazy sampling. |

In a walk, the common game plays first, and the real code of each side must then reproduce its view. With all clauses in force, any exception aborts the run. In a control or mutant, an exception counts as a difference between the games, and the output names it. The case `gen` is hypothesis (i) on payees' keys, `bind` is hypothesis (ii), and `neither` drops both. A keyring is an account with one memo version, or a whole account under the switch `In.ver`, which drops In's test of the memo version.

The three plays in the page's Appendix are the rows "index written", "cross-version" and "flat key" of `plays.out`.

The table lists the fifteen mutants and what catches each. The random walks catch eight.

| Mutant | What it drops | Caught by |
|-|-|-|
| `freelen` | the fixed length of texts | walks |
| `In.ver+byver+onever` | In's test of the memo version, with keyrings still taken by version | walks |
| `In.pk` | In's test of $\mathrm{pk}$ | walks |
| `P2.cm+P3.cm`, `P6.cm`, `P2.cm+P3.cm+P6.cm` | $\mathrm{cm}$ from the masks named | walks |
| `P7.A` | the last descriptor from $\Pi_7$ | walks |
| `sort` | the sorting of entries | walks, `mutants.py` |
| `In.inner` | In's refusal of inner indices | `mutants.py` |
| `valid` | In's test that the ciphertext is valid | `mutants.py` |
| `hr.at` | $\mathrm{at}$ from $\mathrm{hr}$ | `address_tag.py` |
| `sd.hr` | $\mathrm{hr}$ from $\mathrm{sd}$ | `address_tag.py` |
| `P2.cm` | $\mathrm{cm}$ from $\Pi_2$ alone | `outside.py` |
| `mint.xk` | $\mathrm{xk}$ from a mint's index and blind | `outside.py` |
| `kc.public` | the inner bit of the change's index | `outside.py` |

The last five are caught by plays outside the game, where the attacker holds words that no move shows by themselves. The game shows a hidden index only with its string or a told note, never shows the change's index, and has no mints to honest wallets. Without $\mathrm{cm}$ in $\Pi_2$, the mask $\Pi_3$ still keeps a copied entry from being listed, but the payee's In passes its test of $\mathrm{pk}$, which is flag A6. The last row of `outside.out` shows why tame chains exclude the open commitment of a plan's output (T1): beside it, a copied entry is listed.

This model of the game has no proofs, stamps, signers, caches, KEM failures or small-probability terms. The switches `loose.*` weaken the naming of addresses, and `wfbit` lets keys from Gen fail the test of well-formedness. Both act on the honest code (the class `RealB`) and not on the common game, so only `plays.py` uses them.

## join (Sections III.2 to III.5)

| Script | What it does |
|-|-|
| `strays.py`, `strays_memos.py` | Compare the wallets' true verdicts with those of the rule $\mathcal{R}$, on chains without stray versions (Section III.2). The controls drop clauses of the definition of a stray, or change the rule. Random chains show the need for each clause but the one on open commitments, for which see `encrypted-memos/outside.py`. |
| `two_sided.py 150 none fee word twin two` | Makes the same comparison with public memos, over 150 strategies and all orders of actions, and compares the distributions of views on the two sides. The mode `none` keeps all clauses. The others drop the fee clause of a stray, the clause that written words are not new, the clause that no nullifier shows twice in one release, and the clause on spends at two epochs. The fee clause shows its effect in `strays.py`, and not here. |
| `nodes.py`, `liveness.py`, `leaf_paths.py` | Assemble versions and block proofs on free terms (Lemmas 5 and 7), and show why the host's tests and the bounds on trees are hypotheses. |
| `history_table.py`, `history_full.py` | Fill the control columns of history tables at random sizes (Lemma 6(b)), and search them exhaustively on 2 to 8 lines. A full table, with a read on every line, exists only if some input was born in epoch 0, which is why a group has fewer than $K$ reads. |

## completeness (Lemma 8)

| Script | What it does |
|-|-|
| `tail.py`, `fronts.py`, `node.py`, `history.py`, `masked_tree.py` | Check over small fields that honest messages are accepted, also at extreme challenges. `field.py` is a library. |
| `shapes.py` | Checks field constants and size inequalities at full size, for the four shapes of recursive steps. |
