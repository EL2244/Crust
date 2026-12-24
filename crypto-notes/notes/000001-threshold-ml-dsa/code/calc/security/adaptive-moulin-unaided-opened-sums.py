"""How often the opened sums of unaided Moulin show a wrap (security/adaptive-attacks-unaided.md, point O1).

Run: python3 adaptive-moulin-unaided-opened-sums.py   (about three minutes on four cores)

Honest runs of the second program of unaided Moulin, at full size and with the standard key: for each of two keys, one batch of 32 attempts and one request for each attempt.
Random values and products come from the plain engine, which stands for an ideal one. The counts read only what the coordinator opens: the sum W of round 1 and the sum of round 4.
A place of w wraps if the 14-bit parts of the signers sum to 2^14 or more, and a place of z if their shares sum to q or more. The lines marked judge read the parties' memory.
The form of O1 lacks the pad on the shares of the nonce, so the runs are made without it and with it. The other two pads that it lacks touch neither sum.
All runs count, and the error is one standard deviation for independent places.
"""
import sys

import numpy as np

from _moulin_unaided_plays import P, WHOLE, Group, Rule, build, each, framed, judge_memory, judge_valid, q, unpack

NO_PAD = Rule("the pad on the shares of the nonce", ("batch", ' + run.zs(2816 * n, P, "nonce-pad", dg, lw).reshape(n, 11, 256)', ""))
KEYS, TOP = 2, 2**14


def halves(W):
    return np.stack([W % 2**21, W >> 21], axis=1).ravel()


def run(b, name, T):
    """Sums of w for each attempt, sums of z for each signature, and the same places of party 1's own values."""
    g, S = Group(b, name, T, T + 1), list(range(1, T + 1))
    g.keygen()
    s = g.open_batch(S, 32).run(until=17)
    own_w = dict(zip(map(int, judge_memory(s, 1)["live"]), map(halves, judge_memory(s, 1)["w"])))
    assert s.run().passed()
    sid, w, z = s.out[0], [], []
    for a in sorted(own_w):
        text = b"message %d" % a
        y, s1 = g[1].batches[sid].att[a]["y"], g[1].batches[sid].s1
        r = g.open_sign(S, sid, [a], framed(text)).run(until=2)
        w.append((halves(unpack(r.got[1][0]["online-1"], 768, P)), own_w[a]))
        pick = judge_memory(r, 1).get("pick", {}).get(a)
        out = (r.run().out.get(0) or {}).get(a)
        if out and out["sig"]:
            assert judge_valid(g.pk, text, out["sig"])
            z.append((out["total"], b.signing.response_share(y, pick[3], s1).ravel()))
    return w, z


def share(bits):
    n, p = bits.size, bits.mean()
    return "%.4f +- %.4f of %s" % (p, (p * (1 - p) / n) ** 0.5, format(n, ","))


def entropy(x):
    x = np.clip(x, 1e-12, 1 - 1e-12)
    return -(x * np.log2(x) + (1 - x) * np.log2(1 - x))


good = []
def check(text, ok): print("%s %s" % ("ok  " if ok else "FAIL", text)); good.append(bool(ok))


if __name__ == "__main__":
    forms = [("two signers, no pad on the nonce", build(NO_PAD), 2), ("two signers, as specified", WHOLE, 2), ("three signers, no pad on the nonce", build(NO_PAD), 3)]
    got = each([lambda b=b, T=T, k=k, name=name: run(b, "%s/%d" % (name, k), T) for name, b, T in forms for k in range(KEYS)])
    print("two uniform shares wrap with chance (m - 1)/2m: %.5f at m = 2^14 and %.7f at m = q" % ((TOP - 1) / (2 * TOP), (q - 1) / (2 * q)))
    for i, (name, _, T) in enumerate(forms):
        parts = got[KEYS * i:KEYS * (i + 1)]
        (W, w1), (Z, z1) = ([np.array([x[k] for p in parts for x in p[j]]) for k in (0, 1)] for j in (0, 1))
        print("%s: %d keys, %d attempts, %d signatures that the stock verifier accepts" % (name, KEYS, len(W), len(Z)))
        for what, total, own, m in (("w", W, w1, TOP), ("z", Z, z1, q)):
            wraps, rest = total // m, total % m
            if T == 2:
                each_one = (wraps == 1).mean(axis=1)
                print("  places of %s with a wrap: %s; in one %s from %.3f to %.3f" % (what, share(wraps == 1), "attempt" if what == "w" else "response", each_one.min(), each_one.max()))
                check("  this lies within four errors of one half", abs((wraps == 1).mean() - 0.5) < 4 * 0.5 / wraps.size ** 0.5)
                check("  judge: a place wraps exactly if the value of party 1 passes the sum modulo m", ((wraps == 1) == (own > rest)).all())
                check("  control: the same test on the values of party 1 from another attempt misses %.3f of the places" % (miss := ((wraps == 1) != (np.roll(own, 1, axis=0) > rest)).mean()), miss > 0.3)
                print("  bits that a wrap tells on a uniform share, mean over these places: %.3f" % entropy((rest + 1) / m).mean())
            else:
                print("  places of %s with no wrap, one and two: %s" % (what, "; ".join(share(wraps == k) for k in range(3))))
                check("  control: these lie near 1/6, 2/3 and 1/6, and not near one half", all(abs((wraps == k).mean() - x) < 0.01 for k, x in enumerate((1 / 6, 2 / 3, 1 / 6))))
    sys.exit(0 if all(good) else 1)
