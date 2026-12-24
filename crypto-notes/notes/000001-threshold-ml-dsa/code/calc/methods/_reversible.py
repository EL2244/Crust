"""Reversible circuits as lists of steps: X, CX and an AND with its clearing. They are counted in gates and run on bits.

H, S, T, their inverses, X, Z, CNOT and a measurement count one gate each, and so does each correction after a measurement.
The AND of 15 gates and its clearing of 6 have the prices in Jang et al. (ePrint 2024/513, section 9), after Jaques et al.
(ePrint 2019/1146, Figure 7). exact() runs them on amplitudes, so a run of a whole circuit on bits is exact.
"""
from cmath import exp, pi
from itertools import product

PHASE = {"S": 2, "Sd": -2, "T": 1, "Td": -1, "Z": 4}


def gates(step, drop=None):
    """The gates of a step. An AND writes (a xor neg) and b to the clean wire t, with a clean helper h or with none."""
    kind = step[0]
    if kind in ("X", "CX"):
        return [step]
    _, a, b, t, h, neg = step
    up, down = ("Td", "T") if neg else ("T", "Td")
    if kind == "unand":
        out = [("H", t), ("M", t), ("H", b), ("CX", a, b), ("H", b), ("X", t)] + [("Z", b)] * neg
    elif h is None:
        out = [("H", t), ("T", t), ("CX", b, t), ("Td", t), ("CX", a, t), (up, t), ("CX", b, t), (down, t), ("H", t), ("S" if neg else "Sd", t)]
    else:
        spread = [("CX", b, h), ("CX", t, a), ("CX", t, b), ("CX", a, h)]
        out = [("H", t), *spread, (down, a), ("Td", b), ("T", t), (up, h), *spread[::-1], ("H", t), ("S", t)]
    return [g for g in out if g[0] != drop]


def amplitudes(gate_list, state, outcome):
    """Runs gates on a map from bit tuples to amplitudes. The gates after a measurement run only if it gave 1."""
    for g in gate_list:
        new = {}
        for bits, amp in state.items():
            flip = lambda i: bits[:i] + (1 - bits[i],) + bits[i + 1:]
            if g[0] == "H":
                moves = [(bits, amp * (-1)**bits[g[1]] / 2**0.5), (flip(g[1]), amp / 2**0.5)]
            elif g[0] == "M":
                moves = [(bits, amp)] if bits[g[1]] == outcome else []
            elif g[0] in PHASE:
                moves = [(bits, amp * exp(1j * pi / 4 * PHASE[g[0]] * bits[g[1]]))]
            else:
                moves = [(flip(g[-1]) if g[0] == "X" or bits[g[1]] else bits, amp)]
            for k, v in moves:
                new[k] = new.get(k, 0) + v
        state = {k: v for k, v in new.items() if abs(v) > 1e-12}
        if g[0] == "M" and not outcome:
            break
    return state


def exact(kind, helper, neg, drop=None):
    """On each input the step gives the one wanted output, and all four inputs get the same amplitude."""
    for outcome in (0, 1):
        seen = []
        for a, b in product((0, 1), repeat=2):
            v = (a ^ neg) & b
            out = amplitudes(gates((kind, 0, 1, 2, helper, neg), drop), {(a, b, v * (kind == "unand"), 0): 1}, outcome)
            if list(out) != [(a, b, v * (kind == "and"), 0)]:
                return False
            seen += out.values()
        if max(abs(x - seen[0]) for x in seen) > 1e-9:
            return False
    return True


back = lambda steps: [("unand", *x[1:]) if x[0] == "and" else x for x in reversed(steps)]


def run(steps, wires, ones):
    """Runs steps on many inputs at once, one for each bit of a wire's integer. False if an AND meets a wire that is not as it needs."""
    for x in steps:
        if x[0] == "CX":
            wires[x[2]] ^= wires[x[1]]
        elif x[0] == "X":
            wires[x[1]] ^= ones
        else:
            v = (wires[x[1]] ^ (ones if x[5] else 0)) & wires[x[2]]
            if wires[x[3]] != (0 if x[0] == "and" else v) or x[4] is not None and wires[x[4]]:
                return False
            wires[x[3]] ^= v
    return True


def size(steps, n):
    """Gates, and layers if each gate runs as soon as its wires are free. The two H around the CNOT of a clearing need not wait for its measurement."""
    free, total = [0] * n, 0
    for x in steps:
        measured = 0
        for g in gates(x):
            layer = max(measured * (g[0] != "H"), *(free[w] for w in g[1:])) + 1
            measured = layer if g[0] == "M" else measured
            for w in g[1:]:
                free[w] = layer
            total += 1
    return total, max(free)
