"""Published signers for the stock verifier on all three parameter sets: bytes of one party for one signature.

python3 calc/run.py --write variants/sets_rivals.py
The inputs are the papers' own tables. The column for ML-DSA-65 is the control: it returns the figures of benchmarks/published.md.
"""
SETS = (44, 65, 87)
TRIES = {44: 4.25, 65: 5.09, 87: 3.85}  # Quorus, Table 2
# Mithril, kB per run at a success rate of 1/2: Table 3 and Figures 9 to 11 of the ePrint version
MITHRIL = {(2, 3): (15.8, 38.1, 41.5), (2, 4): (15.8, 45.7, 41.5), (3, 3): (21.0, 68.5, 62.2), (3, 4): (36.8, 152.3, 114.1), (4, 4): (42.0, 198.0, 145.2), (3, 5): (73.5, 472.2, 269.6), (6, 6): (194.2, 1904.0, 902.0)}
# Quorus, MB per attempt: Table 3 (communication-optimized, online) and Table 4 (offline)
Q_ON = {44: 0.31, 65: 0.43, 87: 0.59}
Q_OFF = {3: (6, 4.1, 5.5), 7: (15.9, 11.9, 16), 15: (40.6, 34.4, 46.3), 31: (110.4, 108.4, 146)}
# Beskar, Table 8 (MB offline per attempt: its count for Quorus, and its own) and Table 4a (kB to each other party)
BQ_OFF = {3: (7.8, 6.2, 8.1), 7: (19.1, 18.6, 24.5), 15: (52.2, 58.8, 77.4), 31: (158.4, 197.5, 259.6)}
B_OFF = {3: (9.7, 10.8, 11.4), 7: (22.1, 25.7, 28.9), 15: (57.0, 69.1, 81.8), 31: (167.4, 213.5, 260.4)}
B_ON = (6.108, 8.232, 10.826)
# Triptych, Table 6: MB online and offline over all parties, one attempt
TRIPTYCH = {16: ((5.24, 555), (7.90, 772), (9.73, 973)), 32: ((12.4, 2249), (18.5, 3132), (22.8, 3944))}
T_TRIES = (4.25, 5.1, 3.85)
# SHIELD, Table 7: MB online per server and attempt, a + b n; its own counts of attempts
SHIELD = ((7.7, 0.045, 4.25), (10.9, 0.064, 5.1), (14.7, 0.087, 3.81))
# Trilithium, Table 3: KiB of the busier signer, MiB of the helper
TRILITHIUM = ((404, 234), (638, 362), (647, 370))


def row(name, xs, unit):
    print(f"{name:58s}" + "".join(f"{x:10.1f}" if x else f"{'-':>10s}" for x in xs) + " " + unit)
    return xs


print(f"{'':58s}" + "".join(f"{s:10d}" for s in SETS))
out = {}
for k, v in MITHRIL.items():
    out["m", k] = row(f"Mithril {k[0]} of {k[1]}, two runs", [x and 2 * x for x in v], "kB")
for n in Q_OFF:
    out["q", n] = row(f"Quorus among {n}, its own count", [(Q_ON[s] + Q_OFF[n][i]) * TRIES[s] for i, s in enumerate(SETS)], "MB")
    out["bq", n] = row(f"Quorus among {n}, Beskar's count", [(Q_ON[s] + BQ_OFF[n][i]) * TRIES[s] for i, s in enumerate(SETS)], "MB")
    out["b", n] = row(f"Beskar among {n}", [(B_OFF[n][i] + B_ON[i] * (n - 1) / 1000) * TRIES[s] for i, s in enumerate(SETS)], "MB")
out["qon"] = row("Quorus, online only", [Q_ON[s] * TRIES[s] for s in SETS], "MB")
out["bon"] = row("Beskar among 15, online only", [(B_ON[i] + 2 * 10 * (16, 24, 32)[i] / 1000) * 14 * TRIES[s] for i, s in enumerate(SETS)], "kB")
for n, v in TRIPTYCH.items():
    out["t", n] = row(f"Triptych {n} of {n}, dealt bits aside", [sum(v[i]) / n * T_TRIES[i] for i in range(3)], "MB")
out["s"] = row("SHIELD 5 of 5, online", [(a + 5 * b) * t for a, b, t in SHIELD], "MB")
out["tr"] = row("Trilithium 2 of 2, the busier signer", [a * 1.024 for a, _ in TRILITHIUM], "kB")
row("Trilithium, the helper", [b * 1.048576 for _, b in TRILITHIUM], "MB")
print(f"{'THED, passive, 23.6 kB / 0.870':58s}{23.6 / 0.870:10.1f} kB on ML-DSA-44")
printed = {("m", (2, 3)): 76.2, ("m", (3, 3)): 137, ("m", (3, 4)): 305, ("m", (3, 5)): 944, ("q", 3): 23.1, ("q", 7): 62.8, ("q", 15): 177, ("bq", 15): 301, ("b", 3): 55.1,
           ("b", 7): 131, ("b", 15): 352, ("t", 16): 249, "s": 57.2, "bon": 621, "tr": 653}
worst = max(abs(out[k][1] / v - 1) for k, v in printed.items())
print(f"control: {len(printed)} printed figures for ML-DSA-65 met within {100 * worst:.1f}%")
assert worst < 0.005
