"""The three programs of unaided Moulin on the layouts for a lasting engine key, played slot by slot and gadget by gadget, not round by round. Each opening carries its round from Table 6 of specs/moulin-unaided-engine.md, or from the paragraph after it for the lopsided key. For the two moves in the order of Lemma 1 of proofs/moulin-unaided-engine.md, the openings on a picked candidate follow its own value of entry 24, and entry 2 comes last.
Square masks are taken in the order of the play, which no rule reads. The lopsided key takes its set for up to 32 signers. Deal is not played."""
from importlib import import_module

from _moulin_lasting import KINDS, counts
from _moulin_lasting_play import *

S = import_module("_moulin")
SQ = {x * x % 43 for x in range(1, 43)}
H44 = arr([[1 if a == b or a == 0 else -1 if b == 0 else 1 if (b - a) % 43 in SQ else -1 for b in range(44)] for a in range(44)])
H256 = arr([[1 - 2 * (bin(i & j).count("1") & 1) for j in range(256)] for i in range(256)])
HALF, centre = (P + 1) // 2, lambda x: np.where(x > P // 2, x - P, x)
number = lambda bits: bits.total(arr([1 << i for i in range(len(bits))]))
turn = lambda x: join([x[i:i + D][::-1] for i in range(0, len(x), D)])
CUBE, UNIT = 3661460056747, 15615747618011


def fmul(get):
    """Three coordinates of a product in F, from the nine terms get(l, c), with Y^3 = 7."""
    return [sum((get(l, c) * (7 if l + c > 2 else 1) for l in range(3) for c in range(3) if (l + c) % 3 == e), V(0)) for e in range(3)]


def weave(xs): return V(*[np.stack([getattr(x, f) for x in xs], 1).ravel() for f in ("val", "last", "cand")], frozenset().union(*[x.pairs for x in xs]))


def candidate(s, at, tag, cand, value=None):
    """The bits of a candidate, their products in pairs, and the bit that says whether it lies below P. A redraw keeps this bit, or sets the value."""
    if s.old is not None and value is None:
        value = int(s.rng.integers(0, P) if s.old[23, tag][0] else s.rng.integers(P, 2**44))
    bits = s.bits(at, tag, bits=None if value is None or s.old is None else arr([value >> i & 1 for i in range(44)]), cand=cand)
    inner = s.both(bits[1::2], bits[::2], 4, 14, tag)
    below = s.show(s.less(bits, inner, P, 5, 21, tag), 10, 23, tag)[0]
    r = int(sum(int(b) << i for i, b in enumerate(bits.val)))
    need(below == (r < P), "item 5: a range bit is false")
    return bits, inner, below, r


def load(s):
    """Key rows and the product row of a batch or resharing."""
    rows = [s.x["rows"]["key", j][1] for j in range(982)]
    m, first = s.slot(np.concatenate([r[:3] for r in rows])), s.slot(s.x["rows"]["product", 0][0][0])
    s.tie(join([first] * 982), np.concatenate([r[3:6] for r in rows]), 4, 9, 0)
    t = s.tie(m, s.x["rows"]["product", 0][1], 4, 10, 0)
    terms = [s.tag(("product", 0), l, t) for l in range(3)]
    mm = weave(fmul(lambda l, c: terms[l][c::3]))
    need((mm.val == weave(fmul(lambda l, c: m[c::3] * first.val[l])).val).all(), "item 5: the product row is false")
    s.tie(mm - s.slot(s.x["plain"]["m2"]), np.concatenate([r[6:] for r in rows]), 4 if s.plant == "a tie one round early" else 5, 17, 0)
    return m, first


def batch(s):
    x, k, out = s.x, s.kind, []
    s.keys()
    m, _ = load(s)
    key = turn(m[:2816].ntt())
    copy = s.tie(m[:2816].ntt() if s.plant == "copies in the order of the masks" else key, x["copies"], 4, 11, 0)
    runs, nonces = [at for name, at in x["runs"] if name == "source"], []
    for b in range(k // 4):
        at, part = runs[b].reshape(21, 11264), slice(11264 * b, 11264 * (b + 1))
        signs, ones = [s.signs(at[g], (b, g)) for g in range(14)], [s.bits(at[g], (b, g)) for g in range(14, 21)]
        half = lambda w: sum((sg * (c * HALF % P) for sg, c in zip(signs, w)), V(0))
        en = half(S.WT) + s.times(half(S.WT2), sum(ones, V(0)), x["twins"]["plain"][0][part], x["twins"]["plain"][1][part], 4, 12, b)
        mixed = en.mix((H44 @ centre(en.val).reshape(44, 256) @ H256).ravel())
        a, r = (y[part] for y in x["twins"]["sign"])
        last = s.signs(a, (b, "last"))
        t = s.tie(mixed, r, 5, 18, b)
        nonces.append((s.slot(a) * t + s.product(a, r)) * inv(s.roots[b, "last"]))
        need((nonces[-1].val == mul(mixed.val, last.val)).all() and abs(centre(en.val)).max() <= 33843, "item 5: a nonce is false")
    nonces = join(nonces)
    for a in range(k):
        masks, at = x["rows"]["test", a][1], runs[k // 4 + a]
        ties = [None, None, s.tie(m[2816:2944], masks[3072:3200], 4, 13, (a, 0))]
        covers = arr([x["rows"]["cover", 429 * a + j][1][0] for j in range(429)])
        phi, pts = s.slot(covers[:3]), np.arange(4, 430)
        ext = sum((join([phi[i]] * 426) * (mul((pts - p) * (pts - q), pow((i + 1 - p) * (i + 1 - q), -1, P))) for i, (p, q) in enumerate(((2, 3), (1, 3), (1, 2)))), V(0))
        s.tie(ext, covers[3:], 4, 13, (a, 1))
        nonce = nonces[2816 * a:2816 * (a + 1)]
        ties[0] = s.tie(nonce.ntt(), masks[:2816], 6, 19, a)
        left = masks[:2816] if s.plant != "a copy beside another mask" else np.roll(masks[:2816], 1)
        terms = (s.slot(x["copies"]) * ties[0] + s.slot(masks[:2816]) * copy + s.product(left, x["copies"]) + mul(ties[0], copy)) * np.repeat([5] * 5 + [20] * 6, D)
        u = sum((terms[D * b:D * (b + 1)] for b in range(11)), V(0))
        need((u.val == mul(mul(nonce.ntt().val, key.val), np.repeat([5] * 5 + [20] * 6, D)).reshape(11, D).sum(0) % P).all(), "item 5: u is false")
        ties[1] = s.tie(u, masks[2816:3072], 7, 20, a)
        U = [s.bits(at[46 * i:46 * (i + 1)], (a, "U", i)) for i in range(12)]
        E = sum((number(s.bits(at[552 + 31 * i:583 + 31 * i], (a, "V", i))) for i in range(4)), V(0))
        inner = [s.both(y[1::2], y[::2], 4, 14, (a, i)) for i, y in enumerate(U)]
        for i, th in enumerate(S.THRESHOLDS):
            j = min(i, 11)
            bit = s.less(U[j], inner[j], th, 5, 21, (a, i))
            need(bit.val[0] == (sum(int(b) << e for e, b in enumerate(U[j].val)) < th), "item 5: a comparison is false")
            E = E + bit * (1 << min(31 + i, 42))
        made = []
        for c in range(2):
            bits, pairs, below, r = candidate(s, at[676 + 44 * c:720 + 44 * c], (a, "r", c), 0)
            mono = {1 << i: bits[37 + i] for i in range(7)} | {6: pairs[19], 24: pairs[20], 96: pairs[21]}
            for round, sets in ((5, [(p, q) for p in (32, 64, 96) for q in (8, 16, 24)] + [(p, 1) for p in (2, 4, 6)]), (6, [(p, q) for p in range(8, 121, 8) for q in range(1, 8)])):
                mono |= {p | q: s.both(mono[p], mono[q], round, 22, (a, c, p, q)) for p, q in sets}
            mono[0] = V(1)
            cells = join([sum((mono[y] * (-1) ** bin(y ^ j).count("1") for y in range(128) if y & j == j), V(0)) for j in range(120)])
            made.append((below, number(bits), cells, r))
            s.read |= cells.pairs      # on some view this candidate is the kept one
        kept = next((y for y in made if y[0]), None)
        if kept:
            need((kept[2].val == (np.arange(120) == kept[3] >> 37)).all(), "item 5: the cells are false")
            ties.append(s.tie(E + kept[1], masks[3200:], 11, 25, (a, 0)))
            s.tie(kept[2], x["rows"]["cell", a][1], 11, 25, (a, 1))
            carried = join([nonce.ntt(), u, m[2816:2944], E + kept[1]])
            need(all((s.tag(("test", a), l, np.concatenate(ties)).val == mul(carried.val, s.tot[x["rows"]["test", a][0][0, l]])).all() for l in range(3)), "item 5: a test row is false")
        out.append(nonce.val)
    return np.concatenate(out)


def convert(s, s1, round):
    for j in range(7):
        s.tie(s1, s.x["rows"]["convert", j][1][:1280], round, 6, j)


def sums(s, R):
    """The sums of C9, last in the order. A redraw sets each blind from its sum. Only in key generation do the sums read masks of a later round."""
    at, inner = s.x["plain"]["bl"], join([R.total(np.random.default_rng(i).integers(0, P, len(R))) for i in range(6)])
    if s.old is not None:
        s.tot[at] = (s.old[2, 0] - inner.val) % P
    s.show(s.slot(at[[0, 0, 2, 3, 4, 5]] if s.plant == "two sums under one blind" else at) + inner, 4, 2, 0, early=s.kind != "reshare")


def reshare(s):
    s.keys()
    m, first = load(s)
    convert(s, m[:1280] + s.slot(s.x["plain"]["bl"][:1]) if s.plant == "a tie reads a blind" else m[:1280], 4)
    if s.plant == "a tie on a bare mask":      # a mask of a conversion row that no opened value reads
        s.tie(m[:1], s.x["rows"]["convert", 0][1][1280:1281], 4, 6, 7)
    sums(s, join([m, first, s.slot(s.x["plain"]["m2"])]))
    return m.val


def keygen(s):
    x, wide = s.x, s.kind != "key"
    at, early = x["runs"][0][1], 4 if wide else 6
    s.keys()
    if wide:
        group = lambda start, w, n: sum((s.signs(at[start + n * i:start + n * (i + 1)], (start, i)) * (c * HALF % P) for i, c in enumerate(w)), V(0))
        key, at = join([group(0, (1, 2, 4, 8, 15), 1280), group(6400, (1, 1, 2, 2), 1536)]), at[12544:]
    else:
        l, a = x["twins"]["trit"]
        if s.old is not None:
            s.tot[a] = mul(s.cubes, arr([1, UNIT, UNIT * UNIT % P])[s.rng.integers(0, 3, len(a))])
        Play.cubes = s.tot[a].copy()
        t = s.tie(s.product(a, a), l, 4, 4, 0)
        y = s.show(s.slot(a) * t + s.product(l, a), 5, 5, 0)
        e = inv(power(y, CUBE))
        trit = (s.slot(a) * e - s.product(a, a) * mul(e, e)) * pow(UNIT - UNIT * UNIT, -1, P)
        need(abs(centre(trit.val)).max() == 1, "item 5: a trit is false")
        key = trit[:2816] + trit[2816:] * 3
    kappa = s.bits(at[:30720], "kappa")
    kappa = sum((kappa[j::20] * (1 << j) for j in range(20)), V(0))
    cands = at[30720:].reshape(6, 44)
    value = lambda c: sum(int(v <= P // 2) << i for i, v in enumerate(s.tot[cands[c]]))
    below = [value(c) < P for c in range(6)] if s.old is None else [s.old[23, c][0] == 1 for c in range(6)]
    picked = [c for c in range(6) if below[c]][:2]
    s.picked = sum(1 << c for c in picked)
    for c in set(range(6)) - set(picked):
        candidate(s, cands[c], c, 1 << c)
    convert(s, key[:1280], early)
    hat, other = key.ntt(), (key[1280:] + kappa * S.Q).ntt()
    for k in range(256):
        for h in range(2):
            s.tie(join([hat[k:1280:D], other[768 * h + k:768 * (h + 1):D]]), x["rows"]["public", 2 * k + h][1], early, 7, (k, h))
    pick = lambda f: join([f(hat[D * b:D * (b + 1)]) for b in range(11)])
    row = S.SETS["wide 32" if wide else "small"]
    ratio, scale = (row["g"][1] // row["g"][0]) ** 2, row["g"][0] ** 2 if wide else 1      # entry 15 ties Gamma = g_1^2 Gamma' on the lopsided key, and Gamma' on the standard key
    terms = s.times(pick(lambda y: y[:128]), pick(lambda y: y[::-1][:128]), *x["twins"]["gamma"], early, 8, 0) * np.repeat([scale] * 5 + [scale * ratio] * 6, 128)
    half = sum((terms[128 * b:128 * (b + 1)] for b in range(11)), V(0))
    gamma = join([half, half[::-1]]).ntt(BACK)[:128]
    lags = sum(np.correlate(y, y, "full") * w for y, w in zip(centre(key.val).reshape(11, D), [1] * 5 + [ratio] * 6))
    true = (lags[D - 1:] - np.append(0, lags[:D - 1]))[:128]
    need((gamma.val == scale * true % P).all(), "item 5: Gamma is false")
    source = s.slot(cands[picked[0]][:2])
    hat = join([key, gamma, source if s.plant == "an earlier value reads a picked candidate" else V([0, 0])])
    t = s.tie(hat, x["rows"]["product", 0][1], early + 1, 15, 0)
    gamma = gamma * (1 if s.plant == "Gamma is tested unscaled" else pow(scale, -1, P))
    tested = [gamma[0], s.square(gamma[1:], early + 1, 16, 0).total()]
    need([int(v.val[0]) for v in tested] == [true[0], (true[1:] ** 2).sum() % P], "item 5: a tested value is false")
    if s.plant == "a tested value reads its candidate":
        tested[0] = tested[0] + source[0]
    bits = []
    for i, c in enumerate(picked):
        r = value(c) if s.old is None else int((s.old[24, i][0] - tested[i].val[0]) % P)
        need(not (tested[i].cand & s.picked).any(), "L5: a tested value reads a picked candidate")
        s.show(tested[i] + r, 11, 24, i)
        y, inner, _, got = candidate(s, cands[c], c, 1 << c, r)
        need(got == r, "item 5: a tested sum is false")
        z, cap = int(s.opened[24, i][0]), row["caps"][i]
        bits.append(s.less(y, inner, z + 1, 12, 26, (i, 0)) - s.less(y, inner, (z - cap) % P, 12, 26, (i, 1)) + int(z < cap))
        need(bits[-1].val[0] == (tested[i].val[0] <= cap), "item 5: a test bit is false")
    first, terms = s.slot(x["rows"]["product", 0][0][0]), [s.tag(("product", 0), l, t) for l in range(3)]
    s.tie(join([hat, first, weave(fmul(lambda l, c: terms[l][c::3]))]), x["plain"]["R"], 17, 27, 0)
    s.tie(join(bits), x["rows"]["bits", 0][1], 17, 28, 0)
    sums(s, s.slot(x["plain"]["R"]))
    return key.val


def rows_hold(s):
    """L4 and item 5 on all rows, and L5 on masks that must stay bare."""
    for name, (keys, masks, _) in s.x["rows"].items():
        need(all((s.tag(name, l).val == mul(s.tot[masks], s.tot[keys[0, l]])).all() for l in range(3)), "item 5: a row is false")
        bare = {"key": masks[:3], "digit": masks, "seed": masks, "convert": masks[1280:], "cover": masks if name[1] % 429 < 3 else masks[:0]}.get(name[0], masks[:0])
        need((s.round[bare] < 0).all() and (s.round[keys[0]] < 0).all(), "L5: a tie on a bare mask or a first key")
        need((s.round[keys[1:].ravel()] == 4).all(), "item 4: a later key is not tied")


def run(kind, plant=None):
    program = batch if isinstance(kind, int) else reshare if kind == "reshare" else keygen
    a = Play(kind, plant, 1)
    program(a)
    b = Play(kind, plant, 1, a)
    one = program(b)
    rows_hold(b)
    c = Play(kind, plant, 2, b, True)
    two = program(c)
    rows_hold(c)
    need((one != two).mean() > 0.5, "the redraw leaves the values")
    n = counts(kind)
    need({tuple(int(v) for v in p) for p in b.read} == {tuple(sorted(p)) for p in n["read"]}, "the read pairs differ from the count")
    need(b.count.get(1, 0) == n["opened"] and sum(b.count.values()) - n["opened"] == n["openings"] and len(b.squares) == 0, "the openings differ from the count")
    return b.count


# Each plant names its program and the test at which it must end.
PLANTS = [("key", "trit on the left", "L4: a product"), (4, "runs overlap", "L2: a slot"), ("reshare", "a plain value twice", "L2: a slot"), ("reshare", "a pair twice", "L1: a pair"),
          (4, "a square mask twice", "L5: a mask serves"), ("reshare", "a tie on a bare mask", "L5: a tie on a bare mask"), ("reshare", "a tie one round early", "L5: entry 17 reads a mask"),
          (4, "copies in the order of the masks", "item 5: u"), (4, "a copy beside another mask", "L4: a product"), ("key", "a tested value reads its candidate", "L5: a tested value"),
          ("key", "an earlier value reads a picked candidate", "L5: entry 15 reads a picked"), ("reshare", "a tie reads a blind", "item 3"), ("reshare", "two sums under one blind", "the redraw moves"),
          ("lopsided key", "Gamma is tested unscaled", "item 5: a tested value")]


def main():
    bad = 0
    for kind in KINDS:
        try:
            print("  ok   %s: L2 to L5, items 1 to 6, a redraw, read pairs and counts; openings by entry %s" % (kind, sorted(run(kind).items())))
        except Fault as e:
            print("  FAIL %s: %s" % (kind, e))
            bad += 1
    for kind, plant, test in PLANTS:
        try:
            run(kind, plant)
            print("  FAIL plant, %s: no test failed" % plant)
            bad += 1
        except Fault as e:
            print("  %s plant, %s: %s" % ("ok  " if str(e).startswith(test) else "FAIL", plant, e))
            bad += not str(e).startswith(test)
    return bad
