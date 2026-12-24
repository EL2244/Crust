"""Links on samples (proofs/glaze-lasting-links.md), on the models of _lasting_links.py and _lasting_samples_session.py. The own secret is dealt with the store.

A link has 16 trees of depth 2, differences on the own secret and four mask values, new samples for the share and two masks, counters, and one hash on all sums.
"""
from _lasting_links import *
from _lasting_samples_session import *

ZERO = np.eye(ES, dtype=int).astype(object)


def world_x(net):
    st, sk = world(net)
    return [dict(s, sid=s["name"], s=O(np.rint(net.rng.normal(0, SS, K2 * DEG)))) for s in st], sk


class ProcX(Proc):
    TREES, DEPTH = 2 * C, 2
    gauss = Signer.gauss

    @staticmethod
    def stream(seed, ln, c, x):
        lab = H(seed, ln, c, x)
        return np.append(draws(lab, SR, K2 * DEG), res(ES, Q2, lab))

    def place(s, e, j): return (e["ln"] if s.uses("new places for a link") else s.st["name"], j, "share")
    join = staticmethod(lambda v: [4 * v[2 * c] + v[2 * c + 1] for c in range(C)])
    weights = staticmethod(lambda ln, seed: (np.concatenate([res(ES * K2 * DEG, Q2, "first", ln, seed).reshape(ES, -1), ZERO], 1),
                                             np.concatenate([res(EQ * X, Q, "second", ln, seed).reshape(EQ, -1), np.eye(EQ, dtype=int).astype(object)], 1)))

    def content(s, e, own, seed):
        secret, masked = getattr(s, "other", {}).get(e["h"], s.st["s"]), s.uses("mask of a link")
        e["full"] = np.append(secret, res(ES, Q2, "mask values", own, e["ln"]) * masked)
        rows = [[s.stream(z, e["ln"], c, x) for x, z in enumerate(col)] for c, col in enumerate(e["seeds"])]
        e["sub"] = [sum(x * r for x, r in enumerate(col)) for col in rows]
        e["long"] = [m[:-ES] - 8 * secret for m in s.join(e["sub"])]
        e["w"] = np.concatenate([s.share_for(e["h"])[:X], res(EQ, Q, "masks", own, e["ln"]) * masked])
        x = sample(s.net, secret, Q, e["w"], s.place(e, s.i))
        view, s.st = s.st, dict(s.st, p={e["h"]: [e["long"]]})
        ctr, e["tag"] = Holder.tags_of(s, e["h"], x)
        s.st = view
        return [e["full"] - sum(col) for col in rows], x["top"], ctr

    def keys(s, e, j, diff):
        d, top, ctr = diff
        s.need(counts=len(d) == 2 * C and shaped(Q, top, X + EQ, ctr), range_in_a_link=all(abs(v) < 2**11 for row in d for v in row[:-ES]))
        e["sub"] = [sum((int(t) - x) * s.stream(z, e["ln"], c, x) for x, z in enumerate(col) if z) + int(t) * d[c] for c, (col, t) in enumerate(zip(e["seeds"], e["dig"]))]
        e["long"] = O(s.join(e["dig"])) - 8, [k[:-ES] for k in s.join(e["sub"])]
        s.need(long_keys_in_their_bits=all(abs(v) < 2**14 for k in e["long"][1] for v in k))
        e["keys"] = keys_of(e["long"], Q, s.place(e, j), 0, top, ctr)

    def answer(s, e, seed):
        a, b = s.weights(e["ln"], seed)
        return (dict(poly=[a.dot(e["full"]) % Q2, b.dot(e["w"]) % Q], hash=H("link tags", e["ln"], ([a.dot(m) % Q2 for m in e["sub"]], e["tag"].dot(b.T) % Q))),
                [e["long"], GQ.dot(e["tag"])[:X] % Q])

    def sums(s, e, poly):
        a, b = s.weights(e["ln"], e["seed"])
        if len(poly) != 2 or len(poly[0]) != ES or len(poly[1]) != EQ:
            raise Refused("fields")
        got = [(t * poly[0] - a.dot(k)) % Q2 for t, k in zip(e["dig"], e["sub"])], (e["keys"].dot(b.T) - np.outer(e["long"][0], poly[1])) % Q
        return got, e["long"][0], [e["long"], GQ.dot(e["keys"])[:X] % Q]


class SessionX(Session, Holder):
    def lab(s, j, use, h=None):
        """The label of a handed place names both links of the pair. A prover reads its verifier in s.to."""
        named = use in ("handed", "masks") and s.uses("name in labels")
        return Holder.lab(s, j, use, h) + ((s.link(j, s.to if j == s.i else s.i),) if named else ())

    def handed(s, h, *a): s.to = h; return Holder.handed(s, h, *a)
    def proof_to(s, h, *a, **k): s.to = h; return Holder.proof_to(s, h, *a, **k)

    def verdict(s, j, ok):
        if not ok and not s.corrupt:
            s.proc.end(s.pin[j])
        s.failed |= not ok

    def project(s, **m):
        out = Session.project(s, **m)
        s.seed = H("seed", s.dg)
        return out

    @step("rnd", "tags")
    def early(s, rnd, tags):
        s.turn(4)
        seed = s.total(1, rnd, tags)
        s.chi, s.cw, s.at = res(M, Q, seed), s.weights(seed), 5
        s.wl = (early_weights(s.a, s.G, s.chi, "late")[0][:X] - s.chi.dot(s.G2).dot(s.st["A"])) % Q
        s.wf = np.concatenate([s.chi, O([1] + [0] * 14)])
        return {h: s.early_to(h) for h in s.o}
