"""Reads instances (see README) and turns them into the inputs of the cost models."""
import hashlib
import json
from math import comb, exp, log2, sqrt

Q = 8380417
U = lambda eta: {"type": "uniform", "eta": eta}
CBD = lambda eta: {"type": "cbd", "eta": eta}


def _mldsa(k, l, eta, gamma1, gamma2, tau):
    beta = tau * eta
    return {
        "mlwe": {"kind": "MLWE", "n": 256, "k": k, "l": l, "q": Q, "secret": U(eta), "error": U(eta)},
        "stmsis": {"kind": "MSIS", "n": 256, "rows": k, "cols": k + l + 1, "q": Q, "norm": "linf",
                   "bound": max(gamma1 - beta, 2 * gamma2 + 1 + tau * 2 ** 12)},
        "msis": {"kind": "MSIS", "n": 256, "rows": k, "cols": k + l, "q": Q, "norm": "linf",
                 "bound": max(2 * (gamma1 - beta), 4 * gamma2 + 2)},
    }


def _mlkem(k, eta):
    return {"mlwe": {"kind": "MLWE", "n": 256, "k": k + 1, "l": k, "q": 3329, "secret": CBD(eta), "error": CBD(eta)}}


# The lattice instances behind the standardized schemes.
STANDARD = {
    "ML-DSA-44": _mldsa(4, 4, 2, 2 ** 17, (Q - 1) // 88, 39),
    "ML-DSA-65": _mldsa(6, 5, 4, 2 ** 19, (Q - 1) // 32, 49),
    "ML-DSA-87": _mldsa(8, 7, 2, 2 ** 19, (Q - 1) // 32, 60),
    "ML-KEM-512": _mlkem(2, 3),
    "ML-KEM-768": _mlkem(3, 2),
    "ML-KEM-1024": _mlkem(4, 2),
}


def number(x):
    """An integer, or {"log2": x}."""
    return 2.0 ** x["log2"] if isinstance(x, dict) else x


def log_q(inst):
    q = inst["q"]
    return float(q["log2"]) if isinstance(q, dict) else log2(int(q))


def variance(d):
    t = d["type"]
    if t == "uniform":
        size = 2 * d["eta"] + 1 if "eta" in d else d["hi"] - d["lo"] + 1
        return (size * size - 1) / 12
    if t == "cbd":
        return d["eta"] / 2
    if t == "gaussian":
        return d["sigma"] ** 2
    if t == "ternary":
        return d["p_nonzero"] if "p_nonzero" in d else d["h"] / d["of"]
    if t == "binary":
        return 0.25
    if t == "sum":
        return sum(variance(x) for x in d["of"])
    if t == "pmf":
        total = sum(d["probs"])
        mean = sum(v * p for v, p in zip(d["values"], d["probs"])) / total
        return sum((v - mean) ** 2 * p for v, p in zip(d["values"], d["probs"])) / total
    raise ValueError("unknown distribution " + t)


def pmf(d):
    """The probabilities of a narrow distribution as {value: p}, or None if its deviation exceeds 30 or it is ternary of fixed weight."""
    t = d["type"]
    if variance(d) > 30 ** 2 or t == "ternary" and "h" in d:
        return None
    if t == "uniform":
        lo, hi = (-d["eta"], d["eta"]) if "eta" in d else (d["lo"], d["hi"])
        return {v: 1 / (hi - lo + 1) for v in range(lo, hi + 1)}
    if t == "cbd":
        return {v - d["eta"]: comb(2 * d["eta"], v) / 4 ** d["eta"] for v in range(2 * d["eta"] + 1)}
    if t == "gaussian":
        b = int(14 * d["sigma"]) + 2
        w = {v: exp(-v * v / (2 * d["sigma"] ** 2)) for v in range(-b, b + 1)}
        return {v: x / sum(w.values()) for v, x in w.items()}
    if t == "ternary":
        return {-1: d["p_nonzero"] / 2, 0: 1 - d["p_nonzero"], 1: d["p_nonzero"] / 2}
    if t == "binary":
        return {0: 0.5, 1: 0.5}
    if t == "pmf":
        return {v: p / sum(d["probs"]) for v, p in zip(d["values"], d["probs"])}
    out = {0: 1.0}
    for part in d["of"]:
        a, p = out, pmf(part)
        out = {}
        for x, px in a.items():
            for y, py in p.items():
                out[x + y] = out.get(x + y, 0.0) + px * py
    return out


def tails(d):
    """[(support size, chance of a value outside it)], for Arora-Ge; bounded distributions end with chance 0."""
    p = pmf(d)
    if p is None:
        return []
    probs = sorted(p.values(), reverse=True)
    out = [(i, sum(probs[i:])) for i in range(2, len(probs) + 1)]
    out = [(i, x) for i, x in out if x < 2 ** -12]
    return out[:-1] if d["type"] == "gaussian" else out


def blocks(d, count, unit):
    """[(distribution, number of coordinates)] for count coordinates; blocks are given in ring elements of size unit."""
    if d["type"] != "blocks":
        return [(d, count)]
    parts = d.get("blocks") or d["of"]
    return [(b["dist"], b["count"] * unit) for b in parts]


def as_lwe(inst):
    """(n, m, log2 q, secret blocks, error blocks). Rounding is priced as noise that is uniform on one cell."""
    kind, lq = inst["kind"], log_q(inst)
    if kind == "MLWE":
        unit, n = inst["n"], inst["n"] * inst["l"]
        m = inst["n"] * (2.0 ** inst["log2_k"] if "log2_k" in inst else number(inst["k"]))
    else:
        unit, n = 1, inst["n"]
        m = 2.0 ** inst["log2_m"] if "log2_m" in inst else number(inst["m"])
    m = int(min(m, 2 ** 400))
    if kind == "LWR":
        cell = inst.get("narrowest_cell") or (min(inst["cells"]) if "cells" in inst else int(2 ** lq // inst["p"]))
        error = {"type": "uniform", "lo": 0, "hi": cell - 1}
    else:
        error = inst["error"]
    secret = inst.get("secret", {"type": "uniform_q"})
    if secret["type"] == "uniform_q":
        secret = {"type": "gaussian", "sigma": 2 ** lq / sqrt(12)}
    return n, m, lq, blocks(secret, n, unit), blocks(error, m, unit)


def widths(secret, error):
    return [(sqrt(variance(d)), c) for d, c in secret + error]


def as_sis(inst):
    """(rows, columns, log2 q, bound, norm). Blocks with different bounds are priced at the largest bound."""
    bound = max(b["bound"] for b in inst["blocks"]) if "blocks" in inst else inst["bound"]
    cols = inst.get("cols") or sum(b["cols"] for b in inst["blocks"])
    unit = inst.get("n", 1)
    return unit * inst["rows"], unit * cols, log_q(inst), number(bound), inst["norm"]


def _plain(parts):
    return [[{k: v for k, v in d.items() if k not in ("text", "note")}, c] for d, c in parts]


def key(inst, few_samples=False):
    """A name that depends on the priced values alone. With few_samples, samples beyond 8 n are dropped, since lattice
    attacks do not use them."""
    if inst["kind"] in ("MSIS", "SIS"):
        rows, cols, lq, bound, norm = as_sis(inst)
        fields = [rows, min(cols, 8 * rows), round(lq, 3), float(bound), norm]
    else:
        n, m, lq, secret, error = as_lwe(inst)
        if few_samples and m > 8 * n and len(error) == 1:
            m, error = 8 * n, [(error[0][0], 8 * n)]
        fields = [n, m, round(lq, 3), _plain(secret), _plain(error)]
    return hashlib.sha256(json.dumps(fields, sort_keys=True).encode()).hexdigest()[:12]


def estimator_key(inst):
    """BKW and Arora-Ge, which need many samples, are run by the estimator for small moduli alone."""
    return key(inst, few_samples=log_q(inst) > 16)


def lattice_instances(instances):
    """All lattice instances of a file, with those behind the standards."""
    out = {name: i for name, i in instances.items() if i["kind"] in ("MLWE", "LWE", "LWR", "MSIS", "SIS")}
    for std, parts in STANDARD.items():
        for part, i in parts.items():
            out[std + "/" + part] = i
    return out


def is_standard(inst):
    """Dimension, modulus and widths are those of a standard."""
    n, _, lq, secret, error = as_lwe(inst)
    narrow = [min(w for w, _ in widths(parts, [])) for parts in (secret, error)]
    stock = [as_lwe(parts["mlwe"]) for parts in STANDARD.values()]
    return any(n == t[0] and lq == t[2] and all(abs(w / widths(t[3], [])[0][0] - 1) <= 1e-9 for w in narrow) for t in stock)
