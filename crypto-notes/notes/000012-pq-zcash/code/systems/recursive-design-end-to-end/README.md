# Toy tests for the recursive design end to end

These scripts test the arguments in Sections 5 and 6 of [the page](../../../notes/systems/recursive-design-end-to-end.md). Hashes are symbolic terms that never collide, sizes are tiny, and the searches are random or small, so a pass is weak evidence. The first three also run with weakened rules, to show that they can fail. The scripts say *form* for a version of a payment, and *cell* for a group of actions.

Run each with `python3 NAME.py`. Its output is in `NAME.out`.

- `walk.py` plays malicious chains against the walk of Theorem 1(a). If the walk does not halt, the wallets' true tests must agree with the verdicts computed from the plans. It also tries six weakened walks.
- `scan.py` adds memos, as in Theorem 1(b). It searches exhaustively for a foreign version that passes the walk and makes a scan list a plan's note or reuse one of its pads. It also tries two weakened walks.
- `stray_forms.py` tests Lemma 4. A forger who holds all the hosts' secrets makes versions with witnesses, and none may be stray. It also tries eight weakened rules.
- `assembly.py` tests Lemma 5. It assembles the proof that a wallet releases, for 1 to 1,024 groups, and checks the output and the number of steps. Thresholds run from 1 to 16, or over 1, 2, 3 and 16 beyond 40 groups.
- `gap_reads.py` tests the gaps of Lemma 6. For every subset of a universe of 12 words, a word has a proof of absence exactly if it is absent and is neither the least word nor the greatest.
