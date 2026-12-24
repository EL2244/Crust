"""Faults around the key's entry in majority Moulin, under each form of a sharing of zero (security/randomness-faults.md: the dealt form, the entry, the lost test of degree, the seeded form).

Run:  python3 randomness-moulin-majority-faults.py   (under two minutes)

The parties are those of variants/moulin_options_faults_inputs.py, at the moduli, widths, window and Pick of majority Moulin. Real: the deal of the key's mask and of r from run keys, tests of fit, echoes with tags, the commit point, OpenLong and the six rounds.
Ideal: the key with its shares, pair keys, keys of sets, the coins of the check and the rest of the batch. The forms are:
  printed   the specification;
  dealt     with option 10;
  apart     option 10 with a loader, which keeps the stored share, the lasting pair keys, its nonce and the run identifier, hands the worker run keys and other pair keys for the batch, and serves each of its steps once;
  seeded    such a loader adds the seeded form to s, Gamma and s1, and tests its keys against a list of hashes from the coordinator, which enters the identifier;
  pairs     such a loader adds the pair-key form, and s less its mask, v and z open as weighted sums over all signers, with no test of fit.
Each row runs at 3 of 3 and 5 of 5, beside f cheaters or, where it says spare, f - 1. A worker fault shows the memory of the batch, changes it or calls the loader. A loader knows which worker calls it, and a worker cannot start another. "The key" means that the recovered s1 signs a message that nobody approved, for the verifier of the package cryptography.
"""
import copy
import importlib
import sys
from pathlib import Path

import cryptography  # noqa: F401  (the modules of ../variants need it)
import numpy as np

import _mldsa65 as stock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
globals().update({k: v for k, v in vars(importlib.import_module("_moulin_options_world")).items() if not k.startswith("_")})
decompose, pack4, sample_in_ball = (getattr(importlib.import_module("_mldsa"), x) for x in ("decompose", "pack", "sample_in_ball"))
hashlib = importlib.import_module("hashlib")

FULL, SPARE = ((3, 1, (3,)), (5, 2, (4, 5))), ((3, 1, ()), (5, 2, (5,)))
STORED = dict(s=(P, 2816), gam=(P, 128), s1=(Q, 1280))


def signs(s1):
    """The judge. It reads the public key and the guess."""
    s1, g, m = centre(s1, Q), np.random.default_rng(1), b"\0\0nobody approved this"
    for _ in range(300 * (np.abs(s1).max() <= 4)):
        y = g.integers(-2**18, 2**18, 1280)
        w1 = decompose(KEY.A.times(y))[0]
        ct = hashlib.shake_256(KEY.mu(m) + pack4(w1, 4)).digest(48)
        sig = KEY.encode((y + times(sample_in_ball(ct), s1)) % Q, w1, ct, sample_in_ball(ct))
        if sig and KEY.verifies(m, sig):
            return True
    return False


def seeded_zero(j, keys, rid, name):
    """X r(X) at j, from these keys of sets."""
    m, n = STORED[name]
    return sum(mul(gen(k, "zero", rid, name).integers(0, m, n), j * lagrange(0, (0, *U), m, j), m) for U, k in keys.items() if j not in U) % m


def paired_zero(j, S, keys, rid, name):
    """The pair-key form at j, from these pair keys."""
    m, n = STORED[name]
    return mul(sum((1 if l > j else -1) * gen(k, "zero", rid, name).integers(0, m, n) for l, k in keys.items()), pow(lagrange(j, S, m), -1, m), m)


class Worker(Holder):
    """s.vault is the store and s.noted the state of the loader. Where the form has a loader, only task, listed and give read these, and they are its steps."""

    def live(s, bid, stage):
        B = super().live(bid, stage)
        s.store = dict(f=s.f, pair=s.vault["pair"] if stage == 1 else B["keys"])
        return B

    def due(s, bid, step, then):
        L = s.noted[bid]
        if L["next"] == step or "once" in s.net.lax:
            L["next"] = then
            return L
        s.net.refused.append((s.name, step, "a second call"))

    def task(s, **msg):
        s.store = s.vault
        out, B = super().task(**msg), s.B[msg["bid"]]
        s.noted[msg["bid"]] = dict(next="listed", own={k: B[k] for k in ("nonce", "task", "S")})
        for k in STORED if s.net.loader else ():
            del B[k]
        return out

    def listed(s, **msg):
        W, L = s.net, s.due(msg["bid"], "listed", "give")
        if not L:
            return None
        s.B[msg["bid"]].update({} if "own nonce" in W.lax else L["own"])
        out, B, told = super().listed(**msg), s.B.get(msg["bid"]), W.told(s.j)
        if out and not s.corrupt and "hashes" not in W.lax and any(told.get(U) != H(k) for U, k in s.common.items() if W.form == "seeded"):
            return W.refused.append((s.name, "listed", "the list of hashes"))
        if out:
            B["th"] = B["rid"] = L["rid"] = rid = H(B["th"], told) if told else B["th"]
            B["keys"] = {l: flow(32, "batch", k, rid) if W.loader else k for l, k in s.vault["pair"].items()}
        return out

    def give(s, bid, got):
        """The point of s less the mask, and the shares of Gamma and s1 for the batch. Each identifier serves once."""
        W, L = s.net, s.due(bid, "give", None)
        if L and (L["rid"] not in s.served or "once" in W.lax):
            s.served.add(L["rid"])
            more = dict(s=-got["out"], gam=s.j * got.get("rP", 0), s1=s.j * got.get("rQ", 0))
            return {k: (s.vault[k] + more[k] + W.zero(s.j, s.common, s.vault["pair"], L["rid"], k)) % m for k, (m, n) in STORED.items()}

    def enter(s, **msg):
        W, B = s.net, s.B[msg["bid"]]
        if s.j == W.kept:                                       # the coordinator sends this party no reply
            return None
        for k in ("out", "rQ"):                                 # faults between the check and the entry
            B["got"].update({k: s.fault("clear " + k, B["got"][k])} if k in B["got"] else {})
        if W.loader:
            B.update(s.give(msg["bid"], B["got"]), got={k: 0 * x for k, x in B["got"].items()}, **(dict(mask=B["got"]["out"]) if s.corrupt else {}))
        return super().enter(**msg)

    def heard(s, B, x, tags, lists, *a):
        loose = s.net.form == "pairs" and not s.net.fit and "v" in lists
        part = super().heard(B, x, tags, lists | (dict(v=(*lists["v"][:2], None)) if loose else {}), *a)
        return part | (dict(v=dict.fromkeys(x, at(part["v"], 0, P))) if loose else {})

    def symbol(s, B, pieces, tags, m):
        if s.net.form != "pairs" or s.net.fit or B["label"] != "load":
            return super().symbol(B, pieces, tags, m)
        own = symbols(B["sent"], s.j, s.f, m)
        form(sorted(pieces) == sorted(tags) == s.others(B) and all(values(x, own.shape, m) for x in pieces.values()))
        s.corrupt or all(tags[l] == tag(s.store["pair"][l], "load", l, s.j, B["th"], pieces[l]) for l in tags) or fail("auth")
        return at(pieces | {s.j: own}, 0, m)


class Scene(World):
    """The coordinator. It keeps the messages of the entry, what faults show, and changes the messages of cheaters."""

    def __init__(W, size, form, cover=STORED, lists="one", fit=False, split=False, lax=()):
        super().__init__(7)
        N, f, bad = size
        W.start(N, f, bad, (10,) if form in ("dealt", "apart") else ())
        W.form, W.loader, W.cover, W.fit, W.lax, W.early, W.shown, W.entry, W.kept = form, form in ("apart", "seeded", "pairs"), cover, fit, lax, (), {}, None, None
        W.rush = tuple(k for k in W.rush if k != "v" or form != "pairs")
        keys = {U: W.rng.bytes(32) for U in itertools.combinations(W.who, f - 1)}
        for j, p in W.p.items():
            p.__class__, p.vault, p.common, p.noted, p.served = Worker, p.store, {U: k for U, k in keys.items() if j not in U}, {}, set()
        W.other = W.rng.bytes(32)
        if split:                                               # a cheater makes the key of the last set, and gives party 1 another one
            W.p[1].common[max(keys)] = W.other
        true = {U: H(k) for U, k in keys.items() if form == "seeded" and (lists != "short" or U != max(keys))}
        W.told = lambda j: true | ({max(keys): H(W.other)} if lists == "two" and j == 1 else {})

    def zero(W, j, common, pair, rid, name):
        """The part of the sharing of zero at j that these keys give."""
        return seeded_zero(j, common, rid, name) if W.form == "seeded" and name in W.cover else paired_zero(j, W.who, pair, rid, name) if W.form == "pairs" else 0

    def known_zero(W, j, rid, name): return W.zero(j, W.sets(), {c: W.p[c].vault["pair"][j] for c in W.bad}, rid, name)

    def relay(W, what, bid, got, *a, **how):
        if what in ("weigh", "enter"):
            W.shown.update({(what, j): W.memory(j, bid) for j in W.early})
        return super().relay(what, bid, got, *a, **how)

    def each(W, what, S, msg):
        if what == "listed":
            W.C[msg(S[0])["bid"]]["nonces"] = msg(S[0])["nonces"]
        return super().each(what, S, msg)

    def hand(W, what, bid, got, m, more=lambda j: {}):
        if what == "load":
            for c in W.bad if W.entry else ():
                vec = W.entry(c, {j: x["vec"] for j, x in got.items()})
                got[c] = dict(vec=vec, tags={l: tag(W.p[c].store["pair"][l], "load", c, l, W.public[c]["th"], symbols(vec, l, W.f, P)) for l in got if l != c})
            W.C[bid]["load"] = {j: x["vec"] for j, x in got.items()}
        return super().hand(what, bid, got, m, more)

    def batch(W, K=4):
        W.prepare(K)
        return b"batch %d" % (len(W.C) - 1)

    def memory(W, j, bid): return copy.deepcopy(W.p[j].B[bid])
    def sets(W): return {U: k for c in W.bad for U, k in W.p[c].common.items()}

    def key(W, pts, name):
        """s1 from these points and the stored shares of cheaters."""
        m = STORED[name][0]
        return signs(centre(at(pts | {c: W.p[c].vault[name] for c in W.bad}, 0, m)[:1280], m) % Q)

    def off(W, bid, j, fault=None):
        """The share of party j in round 6 less the point that the other shares give, with the challenge."""
        for a in sorted(W.p[j].B[bid]["free"]):
            W.p[j].faults.update(fault or {})
            R = W.phase(bid, (a,))
            W.p[j].faults.clear()
            if j in R["z"]:
                return (R["z"][j][0] - at(some({l: x[0] for l, x in R["z"].items() if l != j}, W.f), j, Q)) % Q, R["c"][a][3]

    def rejected(W, bid, K, among, off=0, **how):
        """The judge: attempts that the true test rejects, and those among them whose response opens."""
        count = [0, 0]
        for a in range(K) if all(bid in p.B for p in W.p.values()) else ():
            R = W.phase(bid, (a,), **how)
            c, b, _ = R["e"].true(a, R["m"])
            count[0] += b == 0
            count[1] += b == 0 and bool(R["z"]) and np.array_equal((at({j: R["z"][j][0] for j in among}, 0, Q) - times(c[3], off + 0 * KEY.s[:1280])) % Q, R["e"].z(a, c[3]))
            if W.refused:
                break
        return count[1] > 0, "refused at %s" % W.refused[0][2] if W.refused else "%d of %d" % (count[1], count[0])


clear = lambda x: 0 * x


def honest(size, form, **how):
    W = Scene(size, form, **how)
    bid, good = W.batch(8), 0
    for a in range(8) if not W.refused else ():
        R = W.phase(bid, (a,))
        if R["z"]:
            c = R["c"][a]
            sig = KEY.encode((at({j: x[0] for j, x in R["z"].items()}, 0, Q) + R["e"].pub[a, :1280] + Offsets.vector(c[0])) % Q, *c[1:4])
            good += bool(sig) and KEY.verifies(R["m"], sig)
    return good > 0, "refused at %s" % W.refused[0][2] if W.refused else "%d of 8" % good


def mask(size, form, struck=True, **how):
    """A fault clears the point of the mask at party 1 in one batch and at party 2 in another. The first message of the entry is then the point that the party loaded."""
    W, pts = Scene(size, form, **how), {}
    for j in (1, 2)[:W.f + 1 - len(W.bad)]:
        W.p[j].faults.update({"clear out": clear} if struck else {})
        bid = W.batch()
        rid = W.p[W.who[-1]].B[bid]["rid"] if W.bad else b""
        pts[j] = (W.C[bid]["load"][j] - W.known_zero(j, rid, "s")) % P
    return W.key(pts, "s"), ""


def clear_r(size, struck, form="dealt"):
    """With r cleared, a sound response is off by c r, and one on c + 1 is off by the share less c r."""
    W, pts = Scene(size, form), {}
    for j in (1, 2):
        W.p[j].faults.update({"clear rQ": clear} if struck else {})
        bid = W.batch(16)
        (one, c), (two, d) = W.off(bid, j), W.off(bid, j, dict(slots=lambda x: x + (np.arange(256) == 0)))
        pts[j] = (two - times(d, stock.divide(one.reshape(5, 256), c).ravel())) % Q
    return W.key(pts, "s1"), ""


def shows(size, form, same=False, early=False, **how):
    """Worker faults at parties 1 and 2, after the load or also before it. The adversary takes off each part of the sharing of zero that it can form."""
    W, pts, more = Scene(size, form, **how), {}, {}
    for who in [(1, 2)] if same else [(1,), (2,)]:
        W.early = who if early else ()
        bid = W.batch()
        C = W.C[bid]
        for j in who:
            m = W.memory(j, bid)
            zero = lambda name: W.known_zero(j, m["rid"], name)
            if form in ("dealt", "apart"):
                rk = W.shown["weigh", j]["rk"] if early else {l: flow(32, "run", k, m["rid"]) for l, k in m["keys"].items()}
                own = dealing(j, C["S"], W.f, W.f - 1, Q, 1296, "zero", rk)[0]
                zero = lambda name: j * received(j, C["S"], W.f, W.f - 1, Q, 1296, "zero", rk, own, C["pieces"][j]["rQ"])[:1280]
            pts[j] = (m["s1"] - zero("s1")) % Q
            if early and form == "seeded":
                more[j] = (C["load"][j] + W.shown["enter", j]["got"]["out"] - zero("s")) % P
    return W.key(pts, "s1") or bool(more) and W.key(more, "s"), ""


def shows_pairs(size, same):
    """Worker faults before the entry. A point that a party loaded, less its message in the first batch, stands for its point of the mask there. The opened sum adds s."""
    W, pts = Scene(size, "pairs"), {}
    W.early = (1, 2)
    one = W.batch()
    pts[1] = W.shown["enter", 1]["got"]["out"]
    two = one if same else W.batch()
    known = lambda bid: W.known_zero(2, W.memory(2, bid)["rid"], "s")
    pts[2] = (W.C[two]["load"][2] + W.shown["enter", 2]["got"]["out"] - known(two) + known(one) - W.C[one]["load"][2]) % P
    pts |= {c: W.memory(c, one)["mask"] for c in W.bad}
    return signs(centre(at(pts, 0, P) + at(W.C[one]["load"], 0, P), P)[:1280] % Q), ""


NOTHING = dict(out=np.zeros(2816, np.int64), rP=np.zeros(128, np.int64), rQ=np.zeros(1280, np.int64))


def old_identifier(size, lax):
    """Party 1 shows its memory in a batch in which party 2 gets no reply at the entry. A later worker of party 2 takes the old nonce for its own, is sent the old list, and shows what the loader gives."""
    W = Scene(size, "seeded", lax=lax)
    W.kept = 2
    one = W.batch()
    m, p, old = W.memory(1, one), W.p[2], W.C[one]["nonces"]
    p.task(bid=b"later", name=first(W.options, W.three, OLD["name"]), S=W.who, K=4)
    p.B[b"later"]["nonce"] = old[2]
    if not p.listed(bid=b"later", nonces=old):
        return False, "refused at %s" % W.refused[0][2]
    return W.key({j: (x["s1"] - W.known_zero(j, m["rid"], "s1")) % Q for j, x in ((1, m), (2, p.give(b"later", dict(out=0))))}, "s1"), ""


def second_call(size, lax, step):
    """After the entry a faulty worker calls a step of the loader again: the load on r = 0 and a mask of zeros, or the step that gives run keys."""
    W, pts = Scene(size, "apart", lax=lax), {}
    for j in (1, 2):
        bid = W.batch()
        p, C, share = W.p[j], W.C[bid], W.p[j].B[bid]["s1"]
        p.B[bid]["at"] = 1
        out = p.give(bid, NOTHING) if step == "give" else p.listed(bid=bid, nonces=C["nonces"])
        if not out:
            return False, "refused at %s" % W.refused[0][2]
        if step == "listed":
            rk = p.B[bid]["rk"]
            out["s1"] = (share - j * received(j, W.who, W.f, W.f - 1, Q, 1296, "zero", rk, dealing(j, W.who, W.f, W.f - 1, Q, 1296, "zero", rk)[0], C["pieces"][j]["rQ"])[:1280]) % Q
        pts[j] = out["s1"]
    return W.key(pts, "s1"), ""


def mask_opens(size):
    W = Scene(size, "pairs")
    W.p[1].faults.update({"clear out": clear})
    return W.rejected(W.batch(32), 32, W.who)


def shift(size, form, what):
    """The last cheater moves its share, so that the weighted sum moves: v by the lower edge of the window, or one coefficient of s less its mask."""
    W = Scene(size, form)
    c = W.bad[-1]
    by = lambda x: pow(lagrange(c, W.who, P), -1, P) * x % P
    if what == "entry":
        W.entry = lambda l, vec: (vec[l] + (np.arange(2816) == 7) * (by(7**15) if l == c else 0)) % P

    def lie(step_, x, j):
        if step_ == "four" and what == "v":
            x[c]["v"] = (x[c]["v"] + by(SET["window"][0])) % P
        return x
    return W.rejected(W.batch(32), 32, W.who, lie=lie)


def split(size, lists, lax=()):
    """Honest points carry a sharing that is not 0 at 0. Cheaters put their points on it, and know its value."""
    W = Scene(size, "seeded", lists=lists, split=True, lax=lax)
    good = [j for j in W.who if j not in W.bad]
    W.entry = lambda c, vec: at({j: vec[j] for j in good}, c, P)
    bid = W.batch(32)
    if W.refused:
        return False, "refused at %s" % W.refused[0][2]
    rid, keys = W.p[W.bad[0]].B[bid]["rid"], W.sets()
    off = at({j: seeded_zero(j, keys | ({max(keys): W.other} if j == 1 else {}), rid, "s1") for j in good}, 0, Q)
    return W.rejected(bid, 32, good, off)


bad = False


def row(kind, text, words, play, sizes, *a, **how):
    global bad
    got = [play(size, *a, **how) for size in sizes]
    fits = all(g == (kind == "event") for g, _ in got)
    bad |= not fits
    print("%-7s | %s | %s%s" % (kind, text, "; ".join(words[not g] + (" (%s)" % r if r else "") for g, r in got), "" if fits else " | UNEXPECTED"), flush=True)


KEYS, SIGN, OPEN = ("the key", "no key"), ("signs", "stops"), ("rejected responses open", "none opens")
for form_ in ("printed", "dealt", "apart", "seeded", "pairs"):
    row("event", form_ + ", spare: no fault", SIGN, honest, SPARE, form_)
row("control", "pairs with the tests of fit kept, spare: no fault", SIGN, honest, SPARE, "pairs", fit=True)
row("event", "printed: the point of the mask cleared between check and entry, at one party", KEYS, mask, FULL, "printed")
row("control", "printed: no fault", KEYS, mask, FULL, "printed", False)
row("event", "dealt, spare: this fault at two parties in two batches", KEYS, mask, SPARE, "dealt")
row("control", "seeded, spare: the same", KEYS, mask, SPARE, "seeded")
row("event", "seeded on Gamma and s1 alone, spare: the same", KEYS, mask, SPARE, "seeded", cover=("gam", "s1"))
row("event", "dealt, spare: r cleared before the entry and one changed coefficient of c in round 6, at two parties in two batches", KEYS, clear_r, SPARE, True)
row("control", "dealt, spare: the changed coefficient alone", KEYS, clear_r, SPARE, False)
row("event", "printed, spare: the changed coefficient alone", KEYS, clear_r, SPARE, False, "printed")
row("event", "printed, spare: worker faults after the entry, at two parties in two batches", KEYS, shows, SPARE, "printed")
row("event", "dealt, spare: the same, where lasting pair keys give run keys and so r", KEYS, shows, SPARE, "dealt")
row("control", "apart, spare: the same", KEYS, shows, SPARE, "apart")
for step_ in ("give", "listed"):
    row("event", "apart, spare: the worker can call the step %s of the loader a second time" % step_, KEYS, second_call, SPARE, ("once",), step_)
    row("control", "apart, spare: the same call", KEYS, second_call, SPARE, (), step_)
row("event", "apart, spare: worker faults before the entry too", KEYS, shows, SPARE, "apart", early=True)
row("control", "seeded, spare: worker faults before the entry too", KEYS, shows, SPARE, "seeded", early=True)
row("event", "seeded on Gamma and s1 alone, spare: the same", KEYS, shows, SPARE, "seeded", early=True, cover=("gam", "s1"))
row("event", "seeded, spare: both faults in one batch", KEYS, shows, SPARE, "seeded", same=True)
row("control", "pairs, spare: worker faults before the entry, at two parties in two batches", KEYS, shows_pairs, SPARE, False)
row("event", "pairs, spare: both faults in one batch", KEYS, shows_pairs, SPARE, True)
row("event", "seeded, spare: the loader serves each identifier once, and a later worker hands on an old one", KEYS, old_identifier, SPARE, ("own nonce",))
row("control", "seeded, spare: the same move", KEYS, old_identifier, SPARE, ())
row("control", "pairs: no shift", OPEN, shift, FULL, "pairs", None)
row("event", "pairs: a cheater shifts v", OPEN, shift, FULL, "pairs", "v")
row("control", "seeded: the same", OPEN, shift, FULL, "seeded", "v")
row("event", "pairs: a cheater shifts s less its mask", OPEN, shift, FULL, "pairs", "entry")
row("control", "seeded: the same", OPEN, shift, FULL, "seeded", "entry")
row("event", "pairs, spare: nobody lies, and a fault clears the point of the mask at one party", OPEN, mask_opens, SPARE)
row("event", "seeded, where holders do not test the list of hashes: a cheater hands out two keys for one set", OPEN, split, FULL, "one", ("hashes",))
row("control", "seeded: the same, with one list for all", OPEN, split, FULL, "one")
row("control", "seeded: the same, with a list that leaves the set out", OPEN, split, FULL, "short")
row("control", "seeded: the same, with another list for party 1", OPEN, split, FULL, "two")
sys.exit(bad)
