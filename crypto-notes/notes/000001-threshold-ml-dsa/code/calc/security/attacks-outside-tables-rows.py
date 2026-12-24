"""Frazil for outside signers: rows of Table 4, a false commitment at Take and split lists (proofs/outside-tables.md, section 7).

Run:  python3 attacks-outside-tables-rows.py   (about a minute)

It runs on variants/outside_tables_toy.py, with three helpers of which one is corrupt and three signers, and shares the limits of that toy.
Each row runs with its rule dropped and kept, and the false commitment under all rules. Joined rules also run one at a time.
The pads among makers run on shares in the Galois ring and on the messages of makers, for ten helpers with three corrupt.
"""
import sys
from pathlib import Path

TOY = Path(__file__).resolve().parent.parent / "variants" / "outside_tables_toy.py"
sys.path.insert(0, str(TOY.parent))
exec(TOY.read_text().split("good = [run(")[0].replace("__file__", "TOY"))      # parties, coordinator and plays of the toy
bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


class GoesOn(World):
    """A failed test spends the items, but the list keeps their values and the told reply, and later steps do not ask whether it has passed."""

    def need(w, j, lid, ok):
        if not ok:
            w.close(j, lid)
            raise Refused

    def fix(w, j, lid, sd):
        first = w.rec[j][lid]["sd"] is None
        w.rec[j][lid]["sd"] = sd if first else w.rec[j][lid]["sd"]
        w.need(j, lid, first and all(w.cm("commit", lid, a, sd[a]) == c for a, c in w.rec[j][lid]["cm"].items()))

    def step6(w, j, lid, i, b, got):
        x = w.rec[j][lid]["pos"][i]
        try:
            World.step6(w, j, lid, i, b, got)
        finally:
            x["shown"] = b if x["step"] == 4 and x["shown"] is None else x["shown"]


class Stays(World):
    """The list goes on after a failed test, and steps 2 and 4 ask whether the reply has passed."""

    need = GoesOn.need


class Unasked(World):
    """Steps 2 and 4 do not ask whether the reply has passed, and a closed list ends."""

    fix, step6 = GoesOn.fix, GoesOn.step6


class Freed(World):
    """A showing of 1 frees spent attempts, and Answers keep their order."""

    def step6(w, *x):
        w.off = "final"
        try:
            World.step6(w, *x)
        finally:
            w.off = ""


class AcceptOnly(World):
    """The stream for y reads the accept token alone."""

    def V(w, al, a, kp, k1): return World.V(w, al, a, 0, k1)


class Short(World):
    """The digest of a list leaves out the digests of the commitments (off = "alpha") or the names of the kits (off = "kits"). Signer 1 can be told another commitment at Take."""

    other = None

    def take(w, j, *x):
        World.take(w, j, *x)
        for n in x[1]:
            if j == 1 and n[1] == "att" and w.other is not None:
                w.rec[j][n]["w"] = w.other

    def step1(w, j, lid, msg, pos):
        out, r = World.step1(w, j, lid, msg, pos), w.rec[j][lid]
        pad = lambda: w.pad("j", j, w.S, "b", (w.h + 1, 32), r["d1"], "list")
        out = out ^ pad()
        if w.off:
            r["d1"] = hashed("list", w.kid, w.S, r["mu"], lid, *r["cm"].values(), *[a if w.off == "alpha" else hashed(a, w.rec[j][a]["w"]) for a, _ in pos], *[k for _, k in pos if w.off != "kits"])
        return out ^ pad()


class OneMark(World):
    """The label of a token names its field and not the verdict."""

    def token(w, a, j, X, al): return World.token(w, a, j, X if X == "P" else "0", al)


class Told(World):
    """A signer tests a showing on commitments that come with it."""

    def step6(w, j, lid, i, b, got):
        al = w.rec[j][lid]["pos"][i]["items"][0]
        w.rec[j][al]["cm"] = {a: w.cm("show", al, a, b, v) * 2 for a, v in zip(w.keepers(al), got)}
        World.step6(w, j, lid, i, b, got)


def tried(w, f):
    try:
        w.all(f)
    except Refused:
        pass


def false_seeds(kind):
    """The coordinator tells seeds of its own, on which six bits of the challenge hash are zero. Releases on them, and attempts."""
    w, won, spent, mu = kind(3, 1, 3, 2, 3, 11, KEY), 0, 0, MT.message_representative(KEY.pk, b"x")
    while won < 4 and spent < 16:
        lid, pos = w.stock(1)
        sd, spent = w.seeds(lid, b"x", pos), spent + 1
        fits = lambda x: steered(pick(KEY, mu, w.items[pos[0][0]]["w"], w.shift(x, w.rec[0][lid]["d1"], 0)))
        sd = next(x for x in ({a: rng.integers(0, 256, 32) for a in sd} for _ in range(9999)) if fits(x))
        tried(w, lambda j: w.fix(j, lid, sd))
        try:
            s = ask(w, lid, 0)
            won += steered(w.at(lid, 0)["p"]) and w.true(lid, 0, w.unlock(lid, 0, s[0], s[1][0]))
        except Refused:
            pass
    return won, spent


def releases(kind, lists=6, passes=None):
    """Releases on each list of six positions with one approval. Each position is shown as refused. passes counts the positions that the test passes."""
    w, out = kind(3, 1, 3, 2, 3, 11, KEY), []
    for _ in range(lists):
        lid, got = w.start(b"x", 6), 0
        try:
            for i in range(6):
                s = ask(w, lid, i)
                got += w.true(lid, i, w.unlock(lid, i, s[0], s[1][0]))
                passes is None or passes.append(s[2] == 1)
                tried(w, lambda j: w.step6(j, lid, i, 0, s[1][1]))
        except Refused:
            pass
        out.append(int(got))
        w.drop(lid)
    return out


def reject_tokens(kind):
    """Refused responses that the reject tokens open, in four runs."""
    won = 0
    for _ in range(4):
        w = kind(3, 1, 3, 2, 3, 11, KEY)
        lid, D, _ = one_of(w, 0)
        s = w.answer(lid, 0, w.open(lid, 0, D))
        won += w.true(lid, 0, w.unlock(lid, 0, s[0], s[1][1]))
    return won


def false_commitment(change):
    """Ten releases on commitments that the coordinator changes before Take: signatures that verify, misses of the format, and
    releases that are not y + c s1 on the challenge of the told commitment."""
    w, ends = small(""), []

    def told(cms):
        for n in cms:
            if n[1] == "att":
                w.items[n]["w"] = change(w.items[n]["w"])
        return cms
    while len(ends) < 10:
        new = w.batch(1, 1, 1, told)
        sd = w.seeds(new[-1], b"x", [tuple(new[:2])])
        w.all(lambda j: w.fix(j, new[-1], sd))
        s = ask(w, new[-1], 0)
        ends += [w.release(new[-1], 0, b"x", s)] if s[2] else []
        w.drop(new[-1])
    return sum(map(bool, ends)), ends.count(None), w.n["bad"]


def with_world(kind, play, off, *x):
    """A play of the toy on another kind of signer."""
    global small
    old, small = small, lambda off: kind(3, 1, 3, 2, 3, 11, KEY, off)
    try:
        return play(off, *x)
    finally:
        small = old


def false_number(kind, off):
    """Refused responses that open on a number told 42 of 128 cells lower, where most verdict bits are 1, in sixteen runs."""
    w, won = kind(3, 1, 3, 2, 3, 11, KEY, off), 0
    for _ in range(16):
        lid, D, _ = one_of(w, 0)
        s = w.answer(lid, 0, w.open(lid, 0, (D - 42 * P // 128) % P))
        won += w.true(lid, 0, w.unlock(lid, 0, s[0], s[1][0]))
        w.drop(lid)
    return won


def split_list(off, what):
    """The honest signers 0 and 1 are told two commitments for one attempt, or two kits at one position. Of eight lists: those that go on, those on which
    the two hold one label at Mask, sums at Mask that are a true number, and Answers that show tokens."""
    w, out = Short(3, 1, 3, 2, 3, 11, KEY, off), [0, 0, 0, 0]
    for _ in range(8):
        w.other = rng.integers(0, 2 ** 14, 1536) if what == "alpha" else None
        al, kit, kit2, lid = w.batch(1, 2, 1)
        try:
            got = w.all(lambda j: w.step1(j, lid, b"x", [(al, kit2 if j == 1 and what == "kits" else kit)]))
            w.all(lambda j: w.fix(j, lid, dict(zip(w.keepers(lid), plus("b", got)))))
            D, x = w.mask(lid, 0), [w.rec[j][lid]["pos"][0] for j in (0, 1)]
            whole = lambda k: w.items[k]["r0"] + sum(w.part(j, k, "P", (1,), 0, "r") for j in w.S)
            true = [int(w.number(y["p"][3], y["p"][4] % P, w.items[al]["u"], w.gam, whole(y["items"][1]))[0]) for y in x]
            apart = x[0]["items"] != x[1]["items"] or not same(x[0]["p"][3], x[1]["p"][3])
            s = w.answer(lid, 0, w.open(lid, 0, D))
            out = [u + v for u, v in zip(out, (apart, x[0]["tag"] == x[1]["tag"], D in true, s[2] is not None))]
        except Refused:
            pass
        w.drop(lid)
    return out


def ring(n):
    """GR(2^n, 5) modulo X^5 + X^2 + 1, with an element on the last axis: the point of a number, the product, and weights."""
    pt = lambda a: np.array([a >> i & 1 for i in range(5)], np.int64)

    def mul(a, b):
        p = np.zeros((*np.broadcast_shapes(a.shape, b.shape)[:-1], 9), np.int64)
        for i in range(5):
            p[..., i:i + 5] += a[..., i:i + 1] * b % 2 ** n
        for i in range(8, 4, -1):
            p[..., i - 3] -= p[..., i]
            p[..., i - 5] -= p[..., i]
        return p[..., :5] % 2 ** n

    def inv(a):
        r, e = pt(1), 31 * 32 ** (n - 1) - 1
        while e:
            r, a, e = (mul(r, a) if e & 1 else r), mul(a, a), e >> 1
        return r

    def weight(a, A, at):
        r = pt(1)
        for b in A:
            r = r if b == a else mul(r, mul((pt(at) - pt(b)) % 2 ** n, inv((pt(a) - pt(b)) % 2 ** n)))
        return r
    return pt, mul, weight


def makers(part, pads, bad=(1, 2, 3)):
    """Ten helpers with T1 = 5, T2 = 6 and four slots. For each arc and slot where the last maker of this part is honest, the places of the nonce
    that three cheaters read from its message, by their points and their pads. Also the best count of a fixed guess."""
    C = MT.Consts(3, 3, 5, 6, comb(10, 3), r=11)
    size, n, k, V, tab, T = ((1280, C.n, C.k1, C.V1, C.tab[0], 5), (1536, C.n2, C.k2, C.V2, C.tab[1], 6))[part]
    (pt, mul, weight), xs, out, guess = ring(n), tab.xs[tab.p > 0], [], 0
    for start in range(10):
        R = [1 + (start + i) % 10 for i in range(T)]
        for at in ((32 - s) % 32 for s in range(4) if R[-1] not in bad):
            x, co = tab.draw(rng, size), rng.integers(0, 2 ** n, (3, size, 5))
            def point(a):
                y = co[0]
                for c in co[1:]:
                    y = (mul(pt(a), y) + c) % 2 ** n
                return (x[:, None] * pt(1) + mul((pt(a) - pt(at)) % 2 ** n, y)) % 2 ** n
            me, L = R[-1], weight(R[-1], R, at)
            pad = {b: pads * rng.integers(0, Q, size) for b in R[:-1]}
            sent = (np.rint(Q * (k * mul(L, point(me))[:, 0] % 2 ** n) / 2 ** n + rng.normal(0, V ** .5, size)).astype(np.int64) + sum(pad.values())) % Q
            seen = sent if part == 0 else ((sent << C.r) // Q + .5) * Q / 2 ** C.r
            known = sum(mul(mul(L, weight(b, (at, *bad), me)), point(b))[:, 0] for b in bad)
            g = int(mul(L, weight(at, (at, *bad), me))[0])
            centres = Q * (k * (known[:, None] + g * xs) % 2 ** n) / 2 ** n + sum(v[:, None] for b, v in pad.items() if b in bad)
            gap = (seen[:, None] - centres + Q / 2) % Q - Q / 2
            out.append(int((xs[np.argmax(np.log(tab.p[tab.p > 0]) - gap ** 2 / (2 * V), 1)] == x).sum()))
            guess = max(guess, int((x == 0).sum()))
    return sorted(out), guess


a, b = false_seeds(GoesOn), false_seeds(World)
check(f"a closed list goes on: {a[0]} releases under six chosen bits on {a[1]} attempts; control: {b[0]} on {b[1]}", a[0] == 4 and b[0] == 0)
a, b = releases(GoesOn), releases(World)
check(f"the same: releases on one approval {a}; control: {b}", min(a) > 1 and max(b) == 1)
a, b = reject_tokens(OneMark), reject_tokens(World)
check(f"one mark for both tokens of a verdict: {a} of 4 refused responses open; control: {b}", a == 4 and b == 0)
a, b = releases(Told), releases(World)
check(f"commitments that come with the showing: releases on one approval {a}; control: {b}", min(a) > 1 and max(b) == 1)
for text, change, want in (("a random commitment", lambda w: rng.integers(0, 2 ** 14, 1536), 0), ("one place moved by 40", lambda w: (w + 40 * (np.arange(1536) == 7)) % 2 ** 14, 10), ("control, the true one", lambda w: w, 10)):
    x = false_commitment(change)
    check(f"{text} at Take: of 10 releases {x[0]} verify and {x[1]} miss the format; {x[2]} are not y + c s1 on the challenge of the told commitment", abs(x[0] - want) <= 1 and x[0] + x[1] == 10 and x[2] == 0)
a, b = [false_seeds(k)[0] for k in (Stays, Unasked)], [max(releases(k)) for k in (Stays, Unasked)]
check(f"a closed list goes on, or passed is not asked, each alone: releases under six chosen bits {a}, most releases on one approval {b}", a == [0, 0] and b == [1, 1])
for kind, text in ((GoesOn, "a closed list goes on"), (Told, "commitments that come with the showing")):
    b = []
    a = releases(kind, 40, b)
    check(f"{text}, 40 lists: {sum(a)} releases at {sum(b)} passes of {len(b)} positions, {min(a)} to {max(a)} on one approval", sum(a) == sum(b) and len(b) == 240)
a = again("order", "final", 4), with_world(Freed, again, "", "final", 4)
check(f"Answers in any order, or a spent attempt that is freed, each alone: all of s1 in {a[0]} and {a[1]} of 4 runs", a == (0, 0))
a = false_number(AcceptOnly, "wrap"), false_number(AcceptOnly, ""), false_number(World, "wrap")
check(f"the stream for y on the accept token alone, with no wraps: {a[0]} of 16 refused responses open on a false number; with the wraps {a[1]}; on both tokens with no wraps {a[2]}", a[0] > 8 and a[1:] == (0, 0))
for off, text in (("alpha", "commitments left out of d1, two challenges"), ("kits", "kits left out of d1, two kits")):
    a, b, c = split_list(off, off), split_list("", off), split_list(off, "one view")
    check(f"{text}: of 8 lists {a[0]} go on, {a[1]} with one label at Mask, {a[2]} show a true number and {a[3]} show tokens; control: {b[0]} go on; on one view {c[2]} and {c[3]} show",
          a[0] >= 7 and a[2:] == [0, 0] and b[0] == 0 and min(c[2:]) >= 7)
for part, text, size in ((0, "R1, the message of a maker that is no keeper", 1280), (1, "R2, the digits of the maker outside R1", 1536)):
    (a, _), (b, c) = makers(part, 0), makers(part, 1)
    check(f"no pads among {text}, ten helpers: places read of {size:,} over {len(a)} arcs and slots: least {a[0]}, median {a[len(a) // 2]}, all in {a.count(size)}; control: most {b[-1]}, and {c} by guessing 0",
          a[len(a) // 2] > size / 2 and a[-1] == size and b[-1] < 1.1 * c)
sys.exit(1 if bad else 0)
