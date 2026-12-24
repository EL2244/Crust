# Published attacks on the Module-LWE instances

Each script checks the cost formulas of one paper against published figures as a control and then evaluates them on the four parameter sets of `../../suites.json`. Each is run with `python3 NAME.py` (NumPy, SciPy, mpmath; two minutes at most), and `NAME.out` holds its output.

The figures are base-2 logarithms for the set that is weakest against the attack, which is P192T or, where marked *, the sets with a 48-bit modulus. Costs are rounded down. The lattice estimator gives 247.4 classical gates (the figure in ../../bounds.md) and 229 quantum gates (estimator.out); its searches stop at a local optimum, so a figure can be too high. The quantum column uses a quantum sieve counted in logical gates, and the memory column gives sieve vectors and table cells, rounded.

| ePrint | Gates | Quantum | Memory | Script |
|---|---|---|---|---|
| 2022/656 | 247.0 | 229.6 | 156, 150 | dual_quantum.py |
| 2022/1750 | 247.1 | none given | 156, 217 | dual_coded.py |
| 2025/1904 | no cost | no cost | | module_bkz.py |
| 2023/1508* | 316 | 286 | 195, 288 | provable_dual.py |
| 2023/302, 2023/1850 | no cost | no cost | | dual_regime.py |

Each row keeps to the choices made in its paper's tables.

- *2022/656 (Albrecht, Shen).* The figures are the minimum of the cost function over the paper's ranges (as many samples as unknowns, steps of five). On Kyber the script meets the seven cells tested in the paper's Table 2 within about a bit. The quantum guessing step comes without a gate count. It lowers the cost from 220.2 to 216.3 in the paper's query model, and from 198.1 to 195.3 in its quantum core-SVP model.
- *2022/1750 (Carrier, Meyer-Hilfiger, Shen, Tillich).* The transform's cost is scaled from q = 3329 by q log q, and the decoder is credited with the best ratio measured there.
- *2025/1904 (Ducas, Engelberts, de Perthuis).* The paper predicts larger blocks on these rings, and so no gain at the same SVP calls.
- *2023/1508 (Pouly, Shen).* The error width is corrected as in 2026/1326 (Wang, Wang, Zheng, Zhao), with Table 1 of that paper as the control. On all sets but B192 the secret counts as extra samples.
- *2023/302, 2023/1850 (Ducas, Pulles).* These test the heuristics of dual-sieve attacks. At our parameters the dual hybrid lies in the regime where they find the heuristics contradictory, and its cost is counted at face value.
