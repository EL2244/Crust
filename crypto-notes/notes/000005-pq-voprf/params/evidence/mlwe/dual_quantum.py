"""The dual attack of MATZOV and its quantum form, as costed by Albrecht and Shen (ePrint 2022/656), on the four sets.

Run: python3 dual_quantum.py
The costs are those of the paper's Lemmas 4 and 6 and Theorem 7, with the constants and conventions of its Appendix E, at their
least value over the paper's ranges (as many samples as unknowns, steps of five). The paper counts the quantum guess in queries and gives no circuit for it.
"""
import numpy as np

from _lattice import MODELS, SETS, SIEVE_OUTPUT, add, log_delta, lwe

LOG2E, C_MUL, C_ADD = np.log2(np.e), 1024, 160


def lattice(n, q, sigma, model, b, m, k):
    """What depends on the lattice alone, with k coordinates left out: the factor D_eq of Lemma 6, one run, its output."""
    d = m + n - k
    run, sieve = model.run(b, d)
    length = np.log2(sigma) - m / d * np.log2(q) + 0.5 * np.log2(4 / 3 * b / (2 * np.pi * np.e)) + (d - b) * log_delta(b)
    return 4 * np.pi ** 2 * 4.0 ** np.minimum(length, 9) * LOG2E, run, SIEVE_OUTPUT * sieve


def guessing(sigma, quantum, p, k_enum, k_fft):
    """The further factors on the number of vectors, the number of guesses (Lemma 4), and the cost of one transform."""
    x = (np.pi * sigma) ** 2
    entropy = (0.5 + np.log(np.sqrt(2 * np.pi) * sigma / np.tanh(x))) * LOG2E
    a = 8 * x * np.exp(-2 * x) * np.tanh(x) * LOG2E
    more = k_fft / 3 * x / p ** 2 * LOG2E + np.log2(k_enum * entropy + k_fft * np.log(p) + np.log(2))
    if quantum:
        lead = np.log2(7 / 6) - 1.5 * np.log2(1 - np.exp(-1 / (3 * sigma ** 2)))
        return more, lead + k_enum * ((np.log2(27 / 8) - LOG2E + 2 * a) / 4 + entropy / 2), k_fft * np.log2(p)
    lead = -np.log2(1 - np.exp(-1 / (2 * sigma ** 2)))
    fft = np.log2(C_MUL * np.maximum(k_fft, 1e-300)) + (k_fft + 1) * np.log2(p)
    return more, lead + k_enum * (1 + a - LOG2E / 2 + entropy), fft


def total(quantum, eq, run, output, more, guesses, fft):
    """Theorem 7 for the quantum form; the classical form pays the table and the transform for each guess."""
    vectors = eq + more
    over = vectors - output
    runs = np.where(over > 40, over, np.log2(np.ceil(2.0 ** np.clip(over, -1, 40))))
    table = np.log2(4 * C_ADD) + vectors
    return add(runs + run, guesses + ((fft + table) / 2 if quantum else add(fft, table)))


def cost(n, q, sigma, model, quantum, b, m, p, k_enum, k_fft):
    return total(quantum, *lattice(n, q, sigma, model, b, m, k_enum + k_fft), *guessing(sigma, quantum, p, k_enum, k_fft))


def least(n, q, sigma, model, quantum):
    """Least total over m = n, 40 <= b < n, 2 <= p <= 16 and k_enum + k_fft < 260 in steps of 5."""
    b = np.arange(40, n)
    best = None
    for k in range(0, 260, 5):
        grid = np.meshgrid(np.arange(2, 17), np.arange(0, k + 1, 5), indexing="ij")
        p, k_enum = (x.ravel() for x in grid)
        k_fft = k - k_enum
        rows = [x[:, None] for x in lattice(n, q, sigma, model, b, n, k)]
        columns = [x[None, :] for x in guessing(sigma, quantum, p, k_enum, k_fft)]
        values = total(quantum, *rows, *columns)
        i, j = np.unravel_index(np.argmin(values), values.shape)
        if best is None or values[i, j] < best[0]:
            best = (float(values[i, j]), int(b[i]), int(n), int(p[j]), int(k_enum[j]), int(k_fft[j]))
    return best


def memory(n, q, sigma, model, quantum, b, m, p, k_enum, k_fft):
    """(vectors held, cells of the table). The quantum form keeps its vectors under quantum random access and has no table."""
    eq, _, output = lattice(n, q, sigma, model, b, m, k_enum + k_fft)
    return max(output, eq + guessing(sigma, quantum, p, k_enum, k_fft)[0]), 0.0 if quantum else k_fft * np.log2(p)


COLUMNS = [("CC", False), ("CN", False), ("C0", False), ("GE19", False), ("QN", False), ("Q0", False), ("QN", True), ("Q0", True)]
TABLE_2 = [  # unknowns, eta, model, quantum guess, printed cost
    (512, 3, "CC", False, 139.2), (768, 2, "CC", False, 196.1), (1024, 2, "CC", False, 262.4),
    (768, 2, "QN", False, 175.3), (768, 2, "QN", True, 168.3), (1024, 2, "QN", False, 234.5), (1024, 2, "QN", True, 225.6),
]

if __name__ == "__main__":
    apart = max(abs(round(least(n, 3329, np.sqrt(eta / 2), MODELS[m], quantum)[0], 1) - x) for n, eta, m, quantum, x in TABLE_2)
    print("control: the costs meet seven cells of the paper's Table 2 within one bit:", apart < 1.05)
    done = {}
    print("set    model  guess     cost | block samples  p k_enum k_fft | vectors  table |   cost")
    for name in SETS:
        n, _, q, eta = lwe(name)
        for model, quantum in COLUMNS[:3] + [("G", False)] + COLUMNS[3:]:
            key, args = (n, q, model, quantum), (q, np.sqrt(eta / 2), MODELS[model], quantum)
            if key not in done:
                done[key] = least(n, *args)
            best = done[key]
            print("%-6s %-5s  %-9s %5.1f | %5d %7d %2d %6d %5d | %7.1f %6.1f | %6.2f" % (
                name, model, "quantum" if quantum else "classical", *best, *memory(n, *args, *best[1:]), best[0]), flush=True)
