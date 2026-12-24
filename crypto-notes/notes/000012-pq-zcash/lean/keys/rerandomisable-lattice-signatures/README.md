# Lean for lattice signatures with rerandomizable keys

This folder proves the unlinkability results of [the page](../../../notes/keys/rerandomisable-lattice-signatures.md) for the parameters chosen there, with true randomness, without links and for the model of the signer described below. With seeded randomness it proves only the conditional `view_bound_hashed`. It also proves a weaker relative of that page's forgery bound against classical adversaries, and some of its steps. The Lean development for [signing and proving in either order](../either-order-signing) is built on top of this folder, and `DeviceSpec.lean` defines the device used on the either-order page. Both folders use the namespace `EitherOrderSigning`. Below, a † marks a name declared directly in that namespace. Every other name lies in `EitherOrderSigning.ManyMessageSet` or in one of its parts, `Tables` and `Slots`.

## Unlinkability

| Theorems | What they show |
|-|-|
| `sweep_law`, `gauss` | Theorem 1: the sweep's output lies under a target that does not depend on the secret, and misses at most $d$ of it, for any tables and last test within the bounds and any challenge that is constant along the sweep's lines |
| `sweep_tables`, `pub_d`, `pub_p0` | The same for the tables of Appendix B and every secret of norm between $`R^{-}-B_s`$ and $`R^{+}+B_s`$, with $`d\le\frac{17}{16}2^{-168}`$ and $`1/p_0\le 2.7474`$ |
| `Tables.tab`, `coinTest_ok` | That signer on finite coins, with a last test that reads $y$, $z$ and $w/W_0$, and such a test that meets the one remaining hypothesis |
| `test_ratio`, `rounded_test`, `cut_products` | The integer ratio of Appendix B's test is $(1-2^{-168})\,w/W_0$, a relative error of $2^{-174}$ keeps the test within that hypothesis if the comparison with the coin errs only downward and by at most $2^{-189}$, and the errors of truncated products add up |
| `shift_law`, `cov_one` | Theorem 4's bound for all but a fraction of the parameters, over any product of fields, with capped tries and the bound $\mathcal{X}$ as a hypothesis, and its sign argument |
| `norm_ge`, `X_le`, `psi`, `p_ok` | In ML-DSA's ring: the first claim of Lemma 2 (`dual_ge` is its bound for characters), $`\mathcal{X}<2^{-444.8}`$, $`\Psi\le 2^{-229}`$ and $`p_{ok}\ge 0.0945`$ |
| `view_bound`, `unlink` | Theorem 5 without links, against an adaptive observer, for any $\mathcal{X}$ and $d$ |
| `unlink_tables` | The same at the parameters of Section 7, for up to $2^{30}$ keys of norm at most 128 that are independent of $`(A,b_0)`$, and all but a fraction $2^{-128}$ of $`(A,b_0)`$, with $`e_U\le 0.992\cdot 2^{-140}`$ |
| `view_bound_hashed` | The bound of `view_bound` with seeded randomness and classical queries, plus a term for guessed or colliding secrets, on an abstract tree of derived secrets that are each used once, taking Theorems 1 and 4 as hypotheses |

`TablesRules.lean` states Appendix B's rules on integers, and `TablesTest.lean` checks them against values printed by the reference signer. The model draws each mask coefficient from its integer weights, and has no test on the norm of the mask. Its last test is any one that passes with a probability between $w/W_0-33\cdot 2^{-173}$ and $w/W_0$. The device's multiword arithmetic for it is not modeled. `TrialBoundModel.lean` shows on one coordinate that the bound fails without the last test, or if the challenge changes along a line (`model`).

The kernel evaluates long sums in `TablesSum.lean`, `SlotsSum.lean` and the four `SlotsOrbits` files A to D, at a minute or two apiece.

## Forgery

| Theorems | What they show |
|-|-|
| `tbound`†, `dbound`† | A bound for the forgery game in which seeds are opened adaptively, with true and with seeded randomness |
| `fork17`†, `st_fork`† | Lemma 8, without running times: a forgery forks to a short kernel vector |
| `forge_bound`†, `sweep_forge_bound` | A weaker relative of Lemma 7 and Theorem 9, in which the host outputs the extracted vector |
| `shut_twice`, `two_wins_alg` | The counting step behind $k'$ in Theorem 10, and the ring identities of its proof |
| `rx_cap`, `rx_box` | The norm of the extracted shift, under the link's cap and under ranges alone |
| `beta`, `tlo_tail`, `octagon` | The bound on $\beta$, the tail of $`t_{lo}`$ given its point masses, and the geometry of the spectral test |

An attacker is modeled as a decision tree that makes a bounded number of queries and has no running time. Each Module-LWE or Module-SIS term is the success probability of an explicit reduction. The host's winning condition is that its vector remains short once the challenge times any short secret is subtracted, and the Module-LWE distinguishers decide that condition directly, without reformulation. Here the keys, signer and simulator are left as parameters, so these statements check the reduction and would also fit a signer that leaks its key; `auth_many_signer`, in the either-order signing folder, instantiates them with those of the scheme.

## Checks on the games

`Pins.lean` fixes what the games mean. The viewer reads $t_1$, the number of tries and $z$ under the chosen key (`world_chal`, `world_sign`). A scheme without a shift, or with a test that depends on the key, loses to it (`leak_rand`, `leak_sign`, `leak_hashed`). A trial on the tables passes with probability at least $1/2.7474-d$ (`pass_rate`). The hypotheses of `sweep_tables` and of `unlink_tables` hold together in $`\mathbb{R}[X]/(X^{256}+1)`$ (`sweep_instance`, `unlink_instance`). A forger that makes one query, or one trial on another message, and then answers wins the forgery game with the probability that its output passes the scheme's winning test (`gameT_pins`, `sol_iff`), and the difference of the fork's two outputs is a short kernel vector with nonzero first entry (`ker_sis`).
