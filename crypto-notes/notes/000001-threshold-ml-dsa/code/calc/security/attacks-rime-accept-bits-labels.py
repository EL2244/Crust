#!/usr/bin/env python3
"""Two labels of Rime with accept bits first (suite 2, specs/rime.md, section 8), each dropped alone: the handle in the token, and
the number of the attempt in a mask.
Run: python3 attacks-rime-accept-bits-labels.py      (it imports code/rime/reference; about a minute on four cores)

The moves are those of attacks-rime-states.py, under the cap of four responses for each state. Parties run the reference at
ML-DSA-65's sizes, on sound sources and ideal links, and no state is copied. The coordinator lies, and it reads messages and
the shares of corrupt parties. A judge alone reads the hidden piece. "Key" means a signature on a message that nobody
approved, for the verifier of the package cryptography."""
import importlib.util
from contextlib import nullcontext

from _rime_hosts import *


def module(name):
    spec = importlib.util.spec_from_file_location(name.replace("-", "_"), Path(__file__).with_name(name + ".py"))
    out = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(out)
    return out


states, copies = module("attacks-rime-states"), module("randomness-rime-accept-bits")
flagged, asked = copies.flagged, copies.asked


def same_salt(rule, T, N, trial):
    """Nobody corrupt. The coordinator sends one salt in up to eight sessions on new handles. It holds back Respond until all
    bits are set at one number in two sessions."""
    key, S = born(2, T, N, "a"), tuple(range(1, T + 1))
    p, waiting = processes(key, S, trial), []
    for x in p.values():
        x.words = [b"%d" % m for m in range(8)]
    with nullcontext() if rule else without(b"token", 2):
        for message in p[1].words:
            co = revealed(p, committed(p, salt=fresh(trial)), message)
            ks = flagged(p, co, S)
            for other, js in waiting:
                if both := sorted(set(ks) & set(js)):
                    won = forges(key, 0, asked(p, other, S, both), asked(p, co, S, both))
                    return ("key" if won else "no key") + f" after {len(waiting) + 1} sessions"
            waiting.append((co, ks))
    return "no number twice in 8 sessions"


def residues(rule, T, N, C, S, p, trial):
    """Two sessions, in which the least signer alone is asked for four responses. L times the difference of two responses of a
    session is L (y - y') + (c - c') times the integer share. Modulo a prime p that divides L, this leaves (c - c') times the
    pieces whose weight p does not divide. One of them, U, is unknown to the corrupt parties."""
    key = born(2, T, N, "a")
    P, U = key.P, tuple(sorted(C)) if C else next(U for U in core.subsets(N, T - 1) if not set(U) & set(S))
    x, rows = processes(key, S, trial), []
    held = {W: s for l in C for W, s in key.shares[l].pieces.items()}
    known = sum(core.weight(P, S[0], S, W) * held[W][:1280] for W in core.held(P, S[0]) if W in held) + np.zeros(1280, np.int64)
    assert all(W == U or W in held or core.weight(P, S[0], S, W) % p == 0 for W in core.held(P, S[0]))
    unit = pow(core.weight(P, S[0], S, U), -1, p)
    with nullcontext() if rule else without(b"mask", 1):
        for message in (b"one", b"two"):
            co = revealed(x, committed(x), message)
            got = list(bare(key, C, co, S[0], asked(x, co, S[:1], flagged(x, co, S[:1]))).values())
            rows += [(got[0][0] - c, (core.centred(P.L * (got[0][1] - z) % q) - core.times(got[0][0] - c, known)) * unit) for c, z in got[1:]]
    truth = pieces(key)[U][:1280] % p  # the judge's
    s = solve_mod(3, rows) if p == 3 else states.first_bit_zero(rows)
    if s is None:
        return f"{len(rows)} differences, no value fits"
    if p == 3:
        return f"{len(rows)} differences, {(s == truth).sum()} of 1280 residues right"
    return f"{len(rows)} differences, {sum((a == b).all() or (a != b).all() for a, b in zip(s.reshape(5, 256), truth.reshape(5, 256)))} of 5 polynomials right up to the complement"


if __name__ == "__main__":
    born(2, 2, 3, "a"), born(2, 3, 5, "a")
    print("The token hashes the handle. Nobody corrupt, one salt in all sessions.")
    for T, N in ((2, 3), (3, 5)):
        for rule in (False, True):
            print(f"{T} of {N},", "control, the rule kept:" if rule else "dropped:", tally(sorted(each([(same_salt, rule, T, N, n) for n in range(8)]))), flush=True)
    print("\nA mask hashes the number of the attempt. The responses of party 1 in two sessions.")
    for T, N, C, S, p in ((2, 3, (), (1, 2), 2), (3, 5, (4, 5), (1, 2, 4), 2), (3, 5, (4, 5), (1, 2, 3), 3)):
        for rule in (False, True):
            print(f"{T} of {N}, corrupt {list(C)}, signers {list(S)}, modulo {p},", "control, the rule kept:" if rule else "dropped:",
                  "; ".join(each([(residues, rule, T, N, C, S, p, n) for n in range(3)])), flush=True)
