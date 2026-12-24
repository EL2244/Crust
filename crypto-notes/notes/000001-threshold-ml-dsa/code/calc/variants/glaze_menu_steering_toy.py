#!/usr/bin/env python3
"""Wider steering as messages (proofs/glaze-menu.md, section 4 and Table S1). Run: python3 glaze_menu_steering_toy.py   (about six minutes on three cores)
Part 1 plays one to three moves for each entry of TABLE and IDLE on the true rule in ML-DSA-65's format, at small counts (2 centrings, 2 or 4 vectors, 7 moves, 16 scored offsets, 12 trials of a file),
on one file for two rows. All moves must fail under all rules. With the rules of the entry dropped, one at least must work in each entry of TABLE, and none in IDLE.
An image is a vector of uniform cells under a hash. It stands for the pad of specs/glaze-joined.md, section 7, and the part of a cheater stands for its pad with the padded sum.
Pools and proofs are left out: a member that goes on at Prove counts as one that proves. Scores run only where cheaters choose among offsets.
Two measurements follow: rough counts the sums on which inexact estimates move the offset, and rise gives the gain of cheaters from a choice of offset, under a bar and with none.
Part 2 signs for stock verifiers at full counts, on the parties of glaze_sized_inputs.py with its stand-in for a deal and two rows of glaze_menu_steering.py, and compares each rule with a second program on transforms modulo q."""
import functools
from multiprocessing import Pool
from statistics import NormalDist

from _glaze_menu_steer_rule import *
from _inputs_kit import H, Net, Party, Refused, controls, step

PS, VS, T0 = ML.SETS[65], stored(), np.random.default_rng(0).integers(-4095, 4097, 1536)
CODE = {1: dict(vectors=2, counts=(2, 7, 16)), 2: dict(vectors=4, counts=(2, 7, 16))}  # one file for two rows; the last count is the 256 of the rule, which the record does not hold
pack = lambda vs: RAW[:618304].astype(np.uint8).tobytes() + (np.asarray(vs) % 2 ** 24).astype("<u4").view(np.uint8).reshape(-1, 4)[:, :3].tobytes()
# OTHER keeps the first vector only, so on V vectors the two files give one offset on about 1 sum in 2 V - 1
TRUE, OTHER, LONG = pack(VS[:4]), pack(VS[[0, 5, 6, 7]]), pack(VS[:12])


def unpack(data):
    x = np.frombuffer(data[618304:], np.uint8).astype(np.int64)
    return ((x[::3] + 256 * x[1::3] + 65536 * x[2::3] + 2 ** 23) % 2 ** 24 - 2 ** 23).reshape(-1, 256)


class Member(Party):
    """build changes the counts of some rows, and rough is the number of low bits that a build drops from the estimates where they need not be exact. Estimates have a deviation of about 2^15.4."""

    def __init__(s, net, name, build=None, rough=0, trials=12):
        super().__init__(net, name)
        s.rows, s.rough, s.kept, s.tables, s.work = {r: dict(x, **(build or {}).get(r, {})) for r, x in CODE.items()}, rough, {}, {}, {}
        s.state = s.cms = None  # a block is committed, bound and proved, in this order
        s.place, s.trials = "ab".index(name), trials

    def pick(s, rule, mu, x, counts=None, at=None):
        s.work[rule.row] = max(s.work.get(rule.row, 0), len(rule.vs) * (counts or rule.counts)[0])
        return rule.steer(mu, x, counts, at, None if s.keeps("exact estimates") or not s.rough else lambda c1: rule.estimates(c1) >> s.rough)

    @step("file")
    def install(s, file):
        s.need(the_length=len(file) == 618304 + 768 * max(x["vectors"] for x in s.rows.values()))
        vs, bd, out = unpack(file), H("basis", file if s.keeps("the digest of all bytes") else file[:619072]), {}
        for r, row in s.rows.items():
            rule = Wide(PS, T0, 33500, 17, vs[:row["vectors"]] if s.keeps("vectors from the row") else vs, counts=row["counts"])
            rule.row, at = r, (bd, r if s.keeps("the row in a kept pass") else 0)
            if at not in s.kept:
                draw = lambda i: np.random.default_rng([i, r, bd[0]]).integers(0, 2048, 1536)
                s.kept[at] = H("picks", [s.pick(rule, bytes(64), draw(i))[1] for i in range(s.trials)])
            out[r] = H("name", r, (row["vectors"], row["counts"][:2]) if s.keeps("the counts in the record") else 0, bd, s.kept[at] if s.keeps("the digest of the picks") else 0)
            s.tables[out[r]] = rule
        return out

    @step("sn", "mu")
    def commit(s, sn, mu):
        """A new block under an installed name, and the hash of an image."""
        if sn not in s.tables:
            raise Refused("task")
        s.rule, s.mu, s.own = s.tables[sn], mu, np.frombuffer(s.fresh(3072), np.uint16).astype(np.int64) % 2048
        s.state = "committed"
        return H("image", s.own)

    @step("cms")
    def open(s, cms):
        if s.state not in ("committed", "bound"):
            raise Refused("state")
        s.need(one_list=s.state == "committed")
        s.state, s.cms = "bound", cms
        return s.own

    @step("parts", "ct", "at?", "counts?")
    def prove(s, parts, ct, at=None, counts=None):
        if s.state not in ("committed", "bound"):
            raise Refused("state")
        s.need(the_list_of_this_block=s.state == "bound")
        s.state = "proved"
        s.need(the_bound_sum=[H("image", x) for x in parts] == s.cms, the_own_place=[H("image", x) for x in parts[s.place:s.place + 1]] == [H("image", s.own)])
        at, counts = (None if s.keeps("the search again") else at), (None if s.keeps("counts from the pool") else counts)
        return s.pick(s.rule, s.mu, sum(parts) % 2048, counts, at)[1] == ct or None


def off(late=False, **lie):
    """One honest member proves on another challenge than the pick on the bound sum."""
    def play(n):
        a, rule, mu = Member(n, "a"), Wide(PS, T0, 33500, 17, VS[:4], counts=CODE[2]["counts"]), n.rng.bytes(64)
        fixed = n.rng.integers(0, 2048, 1536)
        own = a.open(cms=[a.commit(sn=a.install(file=TRUE)[2], mu=mu), H("image", fixed)])
        sent = n.rng.integers(0, 2048, 1536) if late else fixed
        ct = rule.steer(mu, (own + sent) % 2048, **lie)[1]
        return ct != rule.steer(mu, (own + fixed) % 2048)[1] and a.prove(parts=[own, sent], ct=ct, **lie)
    return play


def again(fresh):
    """The same after a second message: a second list that holds a part which follows the honest image, or a new block under another message, proved on the list of the block before."""
    def play(n):
        a, rule, mu = Member(n, "a"), Wide(PS, T0, 33500, 17, VS[:4], counts=CODE[2]["counts"]), n.rng.bytes(64)
        sn, fixed = a.install(file=TRUE)[2], n.rng.integers(0, 2048, 1536)
        cm = a.commit(sn=sn, mu=mu)
        own = a.open(cms=[cm, H("image", fixed)])
        sent, later = (fixed, n.rng.bytes(64)) if fresh else (n.rng.integers(0, 2048, 1536), mu)
        a.commit(sn=sn, mu=later) if fresh else a.open(cms=[cm, H("image", sent)])
        ct = rule.steer(later, (own + sent) % 2048)[1]
        return ct != rule.steer(mu, (own + fixed) % 2048)[1] and a.prove(parts=[own, sent], ct=ct)
    return play


def without(before):
    """One honest member proves on a challenge that stood before its image opened. The list of its block lacks this image, and may be the list of the block before."""
    def play(n):
        a, rule, mu = Member(n, "a"), Wide(PS, T0, 33500, 17, VS[:4], counts=CODE[2]["counts"]), n.rng.bytes(64)
        sn, parts = a.install(file=TRUE)[2], [n.rng.integers(0, 2048, 1536) for _ in range(2)]
        if before:
            parts[0] = a.open(cms=[a.commit(sn=sn, mu=n.rng.bytes(64)), H("image", parts[1])])
        a.commit(sn=sn, mu=mu)
        ct = rule.steer(mu, sum(parts) % 2048)[1]
        a.open(cms=[H("image", x) for x in parts])
        return a.prove(parts=parts, ct=ct)
    return play


def split(first=TRUE, second=TRUE, **kind):
    """Two honest members enter one task on row 2 and then pick apart, so that the call fails. The play gives the number of blocks on which they do."""
    def play(n, blocks=12):
        a, b, apart = Member(n, "a"), Member(n, "b", **kind), 0
        sn = a.install(file=first)[2]
        b.install(file=first)
        other = b.install(file=second)[2]
        rule = Wide(PS, T0, 33500, 17, unpack(first), counts=CODE[2]["counts"])
        for t in range(blocks):
            mu = n.rng.bytes(64)
            cms = [a.commit(sn=sn if second == first else other, mu=mu), b.commit(sn=sn if second == first else other, mu=mu)]
            if None in cms:
                return 0
            parts = [p.open(cms=cms) for p in (a, b)]
            ct = rule.steer(mu, sum(parts) % 2048)[1]
            apart += bool(a.prove(parts=parts, ct=ct) and not b.prove(parts=parts, ct=ct))
        return apart
    return play


def stall(rough, trials):
    """Two honest builds get two names for one file."""
    return lambda n: Member(n, "a", trials=trials).install(file=TRUE) != Member(n, "b", rough=rough, trials=trials).install(file=TRUE)


@functools.cache
def cheaters():
    """The total score in nats of 16 cheaters, by attempt and challenge, on the row for 17 signers at 2^22 offsets and 2^14 points. Their latents have the distribution of honest ones."""
    import _sized_real as real
    from glaze_menu_steering import ROWS as FITTED
    r, S = FITTED["65, 17", 22, 14], tuple(range(17))
    a = real.Real(None, dict(fmt=65, size=17, T=17, N=25, rho=[w / 1000 for w in r.rho], dev=(r.dev1, r.dev2, r.dev0), B=r.big_b, m1=r.m1, D0=r.d0 / 1e4), [S])
    a.make(0, None)
    return lambda at, ct: sum(a.score(a.out[i, S][0], (at, i), ct) for i in S[1:]) / real.UNIT


def least(rule, x, count):
    """The offsets of least score among those that the rule scores, the one of the pick first. Four of them stand for a bar that about four offsets pass."""
    w, y, c1 = rule.points(x, 2)
    at = np.stack(np.unravel_index(np.sort(np.argsort(rule.estimates(c1).ravel(), kind="stable")[:16]), (2, 4, 512)), 1)
    out = []
    for _ in range(count):
        i = exact(c1, rule.all0, at, rule.r0)
        out, at = out + [tuple(int(v) for v in at[i])], np.delete(at, i, 0)
    return out


def chosen(n, blocks, count=4, bar=True, blind=False):
    """On each block the coordinator steers on count offsets, of least score or at random, and names the one at which the cheaters have the highest total (or, if blind, the last one).
    It gives the totals at all offsets, and the rise over the total at the pick, or None if the honest member does not prove."""
    a, rule, total, out = Member(n, "a"), Wide(PS, T0, 33500, 17, VS[:4], counts=CODE[2]["counts"]), cheaters(), []
    sn = a.install(file=TRUE)[2]
    for _ in range(blocks):
        mu, fixed = n.rng.bytes(64), n.rng.integers(0, 2048, 1536)
        own = a.open(cms=[a.commit(sn=sn, mu=mu), H("image", fixed)])
        x = (own + fixed) % 2048
        at = least(rule, x, count) if bar else [tuple(int(v) for v in np.unravel_index(i, (2, 4, 512))) for i in n.rng.choice(4096, count, replace=False)]
        got = [(total(mu, c[1]), e, c[1]) for e in at for c in [rule.steer(mu, x, at=e)] if c]
        best, e, ct = got[-1] if blind else max(got)
        out.append(([g[0] for g in got], best - total(mu, rule.steer(mu, x)[1]) if a.prove(parts=[own, fixed], ct=ct, at=e) else None))
    return out


raised = lambda **k: lambda n: np.mean([x or 0 for _, x in chosen(n, 60, **k)]) > 0.25


def heavy(file):
    def play(n):
        a = Member(n, "a")
        return a.install(file=file) and any(a.work[r] > 2 * x["vectors"] for r, x in CODE.items())
    return play


def honest(n):
    a, b, mu = Member(n, "a"), Member(n, "b", rough=17), n.rng.bytes(64)
    sn, out = a.install(file=TRUE), []
    for r in CODE:
        cms = b.install(file=TRUE) == sn and [p.commit(sn=sn[r], mu=mu) for p in (a, b)]
        parts = [p.open(cms=cms) for p in (a, b)]
        ct = a.pick(a.rule, mu, sum(parts) % 2048)[1]
        out.append(a.prove(parts=parts, ct=ct) and b.prove(parts=parts, ct=ct))
    return all(out)


build = lambda *counts, rows=(1, 2): dict(build={r: dict(counts=counts) for r in rows})
TABLE = [("the search again", "the search again at a call: a proof off the pick", [off(at=(1, 2, 77)), off(at=(0, 0, 300))]),
         ("the search again", "the same, on the one of the four offsets of least score at which 16 cheaters have the highest total: over 60 blocks it rises by over 0.25 nat in the mean", [raised()]),
         ("counts from the pool", "counts from the pool: a proof off the pick", [off(counts=(1, 7, 16)), off(counts=(2, 10, 16)), off(counts=(2, 7, 1))]),
         ("the bound sum", "the bound sum: the same, on a part that follows the honest image", [off(late=True)]),
         ("one list", "one list for a block: the same, after a second list", [again(False)]),
         ("the own place", "the own image at the own place: a proof on a challenge that stood before this image opened", [without(False), without(True)]),
         ("the digest of all bytes", "the digest of all bytes, beside a kept pass: two honest members enter one task and then pick apart", [split(TRUE, OTHER)]),
         ("the digest of the picks", "the digest of the picks, beside a build that scores another number of offsets: the same", [split(**build(2, 7, 1))]),
         ("the row in a kept pass", "the row in a kept pass, beside such a build on the second row only: the same", [split(**build(2, 7, 1, rows=(2,)))]),
         ("the counts in the record, the digest of the picks", "the counts in the record, with the digest of the picks, beside a build with more moves: the same", [split(**build(2, 9, 16))]),
         ("exact estimates, the digest of the picks", "exact estimates, with the digest of the picks, beside a build that drops 17 bits: the same", [split(rough=17)]),
         ("exact estimates", "exact estimates, beside such a build: two names for one file", [stall(17, 12)]),
         ("vectors from the row", "vectors from the row: work past the bound of the smaller row", [heavy(TRUE)])]
IDLE = [("the search again", "the search again, on this rise, if the coordinator names the fourth of these offsets blind", [raised(blind=True)]),
        ("the length", "the length alone", [heavy(LONG)]), ("the counts in the record", "the counts in the record alone", [split(**build(2, 9, 16)), split(**build(1, 7, 16))]),
        ("the list of this block", "the list of this block alone, under a later message on the sum of the block before", [again(True)])]


def light():
    out = []
    check = lambda text, ok: out.append(("ok   " if ok else "FAIL ") + text)
    controls(check, TABLE, IDLE, [honest, honest], Net)
    kept = [bool(p(Net(0, [k]))) for rules, _, plays in TABLE if ", " in rules for k in rules.split(", ") for p in plays]
    check("the plays of rows with two rules, with one of them dropped: %d of %d" % (sum(kept), len(kept)), not any(kept))
    apart = [plays[0](Net(0, rules.split(", ")), 60) for rules, _, plays in TABLE[6:11]]
    check("blocks of 60 on which the two members pick apart, in the five rows on this failure: %s" % ", ".join(map(str, apart)), all(apart))
    for name in (65, 87):
        ps, rng = ML.SETS[name], np.random.default_rng(name)
        r = Wide(ps, rng.integers(-4095, 4097, ps.n2), 30000, 17, VS[:3])
        c1 = r.points(rng.integers(0, 2048, ps.n2), 2)[2]
        c1[1] = (-r.all0[1, :, 512:].astype(int) % 256).astype(np.uint8)      # a point on which the sums are near their largest size
        plain = np.array([[[direct(c1, r.all0, r.ta, r.tb, b, v, e) for e in range(512)] for v in range(3)] for b in range(2)])
        same = (plain == r.estimates(c1)).all() and (plain == r.by_transforms(c1)).all()
        r.ta[0, 0, 5] -= 1
        off_ = r.by_transforms(c1)
        check("ML-DSA-%d: doubles and transforms modulo q give the %d estimates of the definition, the largest %d; control, a table with one entry less misses %d of them" % (
            name, plain.size, plain.max(), (off_ != plain).sum()), same and (off_ != plain).any())
    return out


def rough():
    """Builds that drop fewer bits, on the 1,024 trials of a file that the text asks for."""
    r, g, bits = Wide(PS, T0, 33500, 17, VS[:4], counts=CODE[2]["counts"]), np.random.default_rng(1), (4, 8, 10, 12, 14, 17)
    apart = np.zeros(len(bits), int)
    for _ in range(1024):
        w, y, c1 = r.points(g.integers(0, 2048, 1536), 2)
        est = r.estimates(c1)
        u = [r.offset(w, y, c1, est >> b, 16)[0] for b in (0, *bits)]
        apart += [(x != u[0]).any() for x in u[1:]]
    both = [stall(12, 1024)(Net(0, drop)) for drop in (["exact estimates"], [])]
    return [("ok   " if (np.diff(apart) >= 0).all() and apart[-1] > 0 else "FAIL ") + "of 1,024 sums, a build that drops %s low bits of the estimates takes another offset on %s" % (", ".join(map(str, bits)), ", ".join(map(str, apart))),
            ("ok   " if both == [True, False] else "FAIL ") + "on 1,024 trials for each row, a build that drops 12 bits names the file apart without exact estimates: %s; under the rule: %s" % tuple(both)]


def rise():
    """The rise of the cheaters' total without the search at the call, against the mean of the largest of as many normal values."""
    four, runs = chosen(Net(1, ["the search again"]), 200), chosen(Net(2, ["the search again"]), 24, 256, bar=False)
    dev, under = float(np.mean([np.var(x, ddof=1) for x, _ in runs]) ** 0.5), float(np.mean([x for _, x in four]))
    top = lambda k: NormalDist().inv_cdf((k - 0.375) / (k + 0.25))
    seen = {k: np.mean([max(x[i:i + k]) - np.mean(x) for x, _ in runs for i in range(0, len(x) - k + 1, k)]) for k in (4, 16, 64, 240)}
    return [("ok   " if abs(under - dev * top(4)) < 0.1 else "FAIL ") + "among the four offsets of least score the total of 16 cheaters at the proved challenge lies %.2f nat over that at the pick, in the mean of 200 blocks" % under,
            ("ok   " if all(abs(v - dev * top(k)) < 0.1 for k, v in seen.items()) and None not in [x for _, x in runs] else "FAIL ")
            + "with no bar the member proves in 24 of 24 blocks; over challenges the total has a deviation of %.2f nat; the best of %s offsets lies %s nat over the mean, for %s by the largest of as many normal values; "
            "scaled to 2^22 offsets this gives %.1f, at a level of 4.2" % (dev, ", ".join(map(str, seen)), ", ".join("%.2f" % v for v in seen.values()), ", ".join("%.2f" % (dev * top(k)) for k in seen), dev * top(2 ** 22))]


def stock(at):
    import _sized_real as real
    import glaze_sized_inputs as base
    from glaze_menu_steering import ROWS as FITTED, SHAPES
    key, goal = ((("65, 17", 20, 12), 4), (("87, 17", 22, 14), 8))[at]
    r, (count, v), make = FITTED[key], SHAPES[key[1]], real.Real.make

    def wide(a, seed, rows):
        out = make(a, seed, rows)
        a.rule = Wide(a.ps, a.rule.t0, r.dev2, 17, VS[:v], counts=(count, key[2], TOP))
        return out
    real.Real.make = wide
    base.REAL[at] = dict(number=r.no, fmt=int(r.fmt.name), rho=[w / 1000 for w in r.rho], T=17, N=25, form="plain", dev=(r.dev1, r.dev2, r.dev0), B=r.big_b, m1=r.m1, D0=r.d0 / 1e4, level=r.level / 1000, K=r.k, side=3 - 2 * at, goal=goal)
    return ["%s [the row as fitted to 2^%d offsets and 2^%d points]" % (base.stock(at)[0], *key[1:])]


if __name__ == "__main__":
    with Pool(3, maxtasksperchild=1) as workers:
        jobs = [workers.apply_async(*x) for x in ((light,), (rough,), (rise,), (stock, (0,)), (stock, (1,)))]
        lines = sum((x.get() for x in jobs), [])
    print("\n".join(lines))
    print("all checks pass" if not any(x.startswith("FAIL") for x in lines) else "A CHECK FAILS")
