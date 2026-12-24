"""Parties, tools of the adversary and judges for the plays on proofs/stateless-keygen.md.

The parties are those of variants/stateless_keygen_toy.py, with the rules of Keeper added. Real: parts A and B, repair, R1 to R3 and erasure as steps on messages,
seeds, pads on bytes, shares modulo q at the sizes of ML-DSA-65, and the stock verifier of the package cryptography. Ideal: the KEM (shared key and ciphertext
are hashes of the public key and the coins), identity signatures and the check on products. Left out: key tags, pairing, digests of writes and stored final
signatures of others. Purpose seeds have 32 bytes.
The adversary computes only on messages, on the places that it corrupts and on what it copies from a disk that the play names.
A play can also run on linear forms over a small field, with a key of two values and part B ideal. The rank of the view then tells whether any linear
computation could fix the key.
"""
import copy
import importlib
import sys
from pathlib import Path

import _mldsa65 as ML
from _stateless_clear import forges, public_key, stock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
toy = importlib.import_module("_stateless_keygen_moves")
globals().update({name: value for name, value in vars(toy).items() if not name.startswith("_")})


class Keeper(Place):
    """Four more rules have names: "stored bytes", "dealer order", "final binds" and "mark kept". The purpose seed hashes the identity secret (section 2)."""

    def seeded(s):
        drawn = bytes(32) if getattr(s.net, "weak", False) else s.fresh()      # weak: a source that gives zeros
        s.disk["sigma"] = s.net.hashed(("sigma", s.pid, s.disk["d"]), [drawn, s.disk["sk"]])

    def join(s, **m):
        ok = super().join(**m)
        if ok:
            s.seeded()
        return ok

    def draw(s):
        if "closed" in s.disk and s.keeps("closed"):
            return s.net.refused.append((s.name, "draw", "closed"))
        s.disk["d"] += 1
        s.seeded()
        s.tell(s.disk["leads"])

    def listed(s, lst):
        """The hash of a list takes the dealers in the order of their points. Without the rule, later steps take them in the order of the request."""
        return super().listed(sorted(lst, key=lambda h: h["i"]))[0], s.order(lst)

    def order(s, lst): return sorted(lst, key=lambda h: h["i"]) if s.keeps("dealer order") else list(lst)
    def forward(s, **m): return super().forward(**dict(m, lst=s.order(m["lst"])))
    def commit(s, **m): return super().commit(**dict(m, lst=s.order(m["lst"])))
    def bind(s, L, lst, *a): return super().bind(L, s.order(lst), *a)
    def passed(s, r): return super().passed(dict(r, lst=s.order(r["lst"])))

    def gather(s, lst, items):
        """Without the rule, a stored byte fills a place of the list with no test against the listed table."""
        L, live, held, grief = super().gather(lst, items)
        if held is None and not s.corrupt and not s.keeps("stored bytes"):
            fill = {k: b for w in ("mark", "commits") for k, b in s.disk.get(w, {}).get("held", {}).items()}
            layout, s.layout = s.layout, lambda l, i, j: [k for k in layout(l, i, j) if k not in fill]
            held = super().gather(lst, items)[2]
            del s.layout
            held = held and {k: b for k, b in fill.items() if k in layout(live, s.name, s.name)} | held
        return L, live, held, grief

    def bound(s):
        c = s.disk.get("commits") or {}
        return None if c.get("final only") and not s.keeps("final binds") else c.get("L")

    def repair(s, **m):
        """A party that never took step 9 holds the commits only inside its final state."""
        before = "commits" in s.disk
        out = super().repair(**m)
        if out and not before:
            s.disk["commits"]["final only"] = True
        if out and not s.keeps("mark kept"):
            s.disk.pop("mark", None)
        return out


sys.modules["_stateless_keygen_lead"].Place = Keeper      # committees are made of these places


# The adversary.
def steal(place, *fields):
    """A copy of these writes of a disk, or of all of them."""
    return place.net.show(copy.deepcopy({k: v for k, v in place.disk.items() if not fields or k in fields}))


def puppet(K, k, disk):
    """A party of the adversary at place k that holds only these writes."""
    z = Keeper(K.net, True)
    z.p, z.pid, z.name, z.disk = K.p, K.pid, ("new", k), dict(parts={}, **disk) if "parts" not in disk else disk
    return z


def by_receiver(B, z, m):
    """The values in an item of R1, opened with the KEM seed of its receiver z."""
    it = m["item"]
    return B.net.unseal(B.net.decaps(z.seed(m["i"]), it["ct"]), it["box"], B.pid, m["i"], z.name, it["hk"], "move")


def by_sender(B, sigma, j, m):
    """The same, opened with the coins that the purpose seed of its sender gives."""
    n, ek, it = B.net, B.h[j]["keys"][m["i"]], m["item"]
    return n.unseal(n.encaps(ek, n.F(sigma, "coins", B.pid, m["i"], ("new", j), H(ek)))[1], it["box"], B.pid, m["i"], ("new", j), it["hk"], "move")


def own_shares(A): return [(A.x(c), A.P[c].disk["final"]["share"]) for c in sorted(A.C)]


# Judges.
def the_key(net, fin, compute, *Ks):
    """On values: what the adversary computes equals s1 and forges. On forms: the share of the key that the view fixes, with the places of the cheaters of Ks."""
    if net.forms_on:
        [K.P[c].read() for K in Ks for c in K.C]
        return net.fixes() / net.width
    s1 = compute()
    return s1 is not None and same(s1 % Q, net.key) and forges(fin["rho"], fin["t"], s1)


def honest_disks_fix(*Ks):
    """On forms: all disks and memories of the honest places fix the key. Of the messages, only the masked bytes of deals and forwards count as known."""
    n = Ks[0].net
    n.known, n.forms = set(), []
    [K.P[k].read() for K in Ks for k in K.good]
    return n.fixes() == n.width


def run(play, *a, drop=(), forms=False, seed=0):
    """Gives the outcome and the tests at which honest parties refused."""
    n = World(seed, drop, forms=True) if forms else World(seed, drop, z=FULL)
    return play(n, *a), sorted({r for _, _, r in n.refused})


def table(rows, gain="the key, and a forgery", ranks="the view fixes it", why=True):
    """A row is (kind, text, rules dropped, play, arguments of each run). An event must work in each run and a control in none.
    With ranks, each run is also made on forms and must end alike (all of the key for an event, no sum on it for a control), or as a sixth field says."""
    for kind, text, drop, play, args, *other in rows:
        got = [run(play, *a, drop=drop, seed=i) for i, a in enumerate(args)]
        fixed = [run(play, *a, drop=drop, forms=True, seed=i)[0] for i, a in enumerate(args)] if ranks else []
        wins, stops = sum(bool(g) for g, _ in got), sorted({r for _, rs in got for r in rs})
        print(f"{kind:7} | {text} | {'without: ' + ', '.join(drop) if drop else 'all rules'} | {gain}: {wins} of {len(args)}" + (f" | on forms, {ranks}: {sum(fixed):g} of {len(args)}" if ranks else "")
              + (f" | refused at: {', '.join(stops)}" if why and stops and kind != "event" else ""), flush=True)
        if wins != len(args) * (kind == "event") or ranks and sum(fixed) != len(args) * (other[0] if other else kind == "event"):
            sys.exit("unexpected result: " + text)
