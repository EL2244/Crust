"""Moulin in two rounds: one copied speaker loses its share while the other speaker is good.

Run:  python3 two_rounds_copy.py   (under a minute)

It runs the parties of two_rounds_inputs.py under all their rules, in the plain kind at 3 of 3, with the real and ideal parts that are named there.
Parties 1 and 2 speak, and party 3 is corrupt. Party 1 is copied once, when the batch is ready. On each list the copy runs round 1 and answers a
false polynomial through its own point, and the first process answers the true one. An accept opens both of its points of z. The control has no
copy, so the second request is refused.
"""
import os
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
from _two_rounds_online import *


def play(W, copied):
    C = ready(W, "p", bad=(3,))
    W.p[1].save()
    first, twin = W.p[1].batches, W.p[1].copy if copied else W.p[1].batches
    for a in range(8):
        L, t = W.one(C, (a,)), fresh(W, 15)
        W.p[1].batches = twin
        copied and W.p[1].one(bid=C["bid"], coin=L["coin"], attempts=(a,), m=L["m"])
        F = W.two(L, (L["kappa"] + np.stack([-t, t])) % P, to=[1])
        W.p[1].batches = first
        end = F and F["chain"] and W.run(W.two(L))
        if end:
            z = (F["bodies"][1][0][7 * (1 + LN * len(L["Sp"])):][:1280] - short(1280, Q, "z", F["dg2"], a, end["seed"][1])) % Q
            d = ntt((end["x"]["pick"][3] - F["chain"][0]["pick"][3]) % Q)
            if d.all():
                point = intt(ntt(((end["pts"][1] - z) % Q).reshape(5, 256)) * np.array([inv(x, Q) for x in d]) % Q).ravel() % Q
                return L["Sp"] == (1, 2) and np.array_equal(centre(at([0], {1: point, 3: W.p[3].store["s1"]}, Q)[0], Q), KEY.s[:1280])
    return False


if __name__ == "__main__":
    worlds = {copied: [World(seed) for seed in range(3)] for copied in (True, False)}
    got = {copied: sum(bool(play(W, copied)) for W in Ws) for copied, Ws in worlds.items()}
    print("one copied speaker beside one corrupt signer, all of s1:", got[True], "of 3")
    print("control, no copy:", got[False], "of 3; refused by", sorted({r for W in worlds[False] for _, _, r in W.refused}))
    sys.exit(0 if got == {True: 3, False: 0} else 1)
