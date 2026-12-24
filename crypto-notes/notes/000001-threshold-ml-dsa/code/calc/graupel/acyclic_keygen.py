"""Key generation with no dealer for Graupel's table with no key cycle.

Run: python3 acyclic_keygen.py
It reads the list of keys and rows (_acyclic_keys.txt), shows which steps of the base proof fail in one run of the engine,
places keys and groups on runs side by side, and recomputes each constant and price. Control: on the list of the base
table, in one run, the same code returns the figures of keygen.py. Planted changes must each fail a condition.
"""
import contextlib
import io
import sys
from collections import defaultdict
from pathlib import Path

import _keygen_liveness as liveness

HERE = Path(__file__).resolve().parent
C = type("Count", (), {})()
exec((HERE.parent / "variants" / "_carries_count.py").read_text(), C.__dict__)

text = (HERE / "keygen.py").read_text().split('print("== Lemmas 8 and 9')[0].replace("range(50)", "range(0)")
K = {"__file__": str(HERE / "keygen.py"), "__name__": "keygen"}
with contextlib.redirect_stdout(io.StringIO()):
    exec(text, K)
globals().update({k: v for k, v in K.items() if not k.startswith("__")})
n1, NS, CAP_CT, CAP_PAIRS, CAP_MASKS, ORDER = 61440, lay.N, 176, 192, 28672, 640
SQ = sqrt(n1) * 15000
rule = (HERE.parent / "moulin" / "engine_layouts.py").read_text().split("def keying")[0]
exec(rule.replace("and have < runs)", "and have < runs and (plant or k >= base[-1] or k % 6 < 3))"), lay.__dict__)      # step 5 passes over the mask ciphertexts of stacks


def read(lines):
    """Primes, large keys in order, products (a, b), and rows as (name, target, parts read, primes, kind)."""
    keys, products, rows, sw = [], [], [], []
    for w in (l.split() for l in lines if l.strip() and not l.startswith("#")):
        f = dict(x.split("=") for x in w if "=" in x)
        if w[0] == "primes":
            primes = [int(x) for x in w[1:]]
        elif w[0] == "secret" and w[2] == "large":
            keys.append(w[1])
        elif w[0] == "switch":
            sw.append((w[1], f))
        elif w[0] == "row" and w[1] in ("seed", "sbar", "gamma"):
            rows.append((" ".join(w[1:3]), f["under"], {"seed": [], "sbar": ["s"], "gamma": ["Gamma"]}[w[1]], list(range(int(f["lvl"]))), w[1]))
    for name, f in sw:
        src, level, starts = f["from"], int(f["lvl"]), [int(x) for x in f["digits"].split(",")]
        part = (src, src) if f["by"] == "sq" else (src, f["by"][6:]) if f["by"].startswith("times:") else src
        if isinstance(part, tuple) and part not in products:
            products.append(part)
        for a, b in zip(starts, starts[1:] + [level]):
            rows.append((f"{name} {a}", f["to"], [(part, range(a, b))], list(range(level)) + [int(x) for x in f["sp"].split(",") if x], "switch"))
    return primes, keys, products, rows


def base_list():
    five = "29,30,31,32,33"
    sw = [("rk", "sq", 29, five, "0,5,10,15,20,25"), ("r16", "map:", 29, five, "0,5,10,15,20,25"), ("fr", "map:", 29, five, "0,5,10,15,20,25"),
          ("z5", "map:", 9, "29,30,31,32", "0,3,6"), ("x5", "map:", 29, five, "0,4,8,12,16,20,25"), ("z11", "map:", 18, five, "0,9"), ("inv", "map:", 27, five, "0,9,17")]
    return (["primes " + " ".join(map(str, CHAIN + SPECIAL)), "secret sk large", "secret ok small", "switch ks from=sk by=id to=ok lvl=6 sp=29,30 digits=0,1,2,3,4,5"]
            + [f"switch {n} from=sk by={b} to=sk lvl={l} sp={s} digits={d}" for n, b, l, s, d in sw] + [f"row seed {b} under=sk lvl=29" for b in range(3)]
            + [f"row sbar {i} under=sk lvl=8" for i in range(5)] + ["row gamma under=sk lvl=6"])


_layouts = {}
candidates = lambda bits: 0 if bits == 0 else 6 if bits <= 2 else 12      # six serve two tested bits; a run with more counts twelve


def layout(first, plain, squares, mixed, bare, plant=None):
    """One run by the engine's rule, with three masks a place. plain counts all its keys. Returns ciphertexts, pairs, row sum, opened squares, later openings, long row."""
    at = (first, plain, squares, mixed, bare, plant)
    if at not in _layouts:
        bits = squares + mixed + first
        xi = n1 * (plain + squares + mixed) + first * (XI - 2 * n1)
        most = (xi + bits + bare) // (3 * NS) + 2
        out, v = lay.Layout(most * NS), 0
        out.stack_wd = [3] * most
        for name, count, width in (("long", 1, xi + bits + bare), ("coins", 16, 3))[:1 + first]:
            out.lay((name,), count, width, list(range(v, v + count * lay.per(width, 3))))
            v += count * lay.per(width, 3)
        signs = 2 * n1 * plain + first * 2 * (15360 + 4800) + 44 * candidates(bits)
        sq = 121856 * squares + n1 * (squares + mixed) + first * 127 + (22 + 39) * candidates(bits) + 78 * bits
        twins = first * (5 * 30464 + 1408) + 121856 * mixed
        c, pairs, _ = lay.finish(out, [3] * -(-v // NS), [(twins, "plain"), (first * 5632, "trit"), (3 * n1 * plain, "sign")], 0, signs + sq, 0, plant)
        later = 3 * (lay.per(xi + bits + bare, 3) - 1) + 3 * n1 * plain + first * 2 * 5632 + 2 * twins + sq + candidates(bits) + bits + xi + bits
        assert len(set(pairs)) == len(pairs)
        _layouts[at] = c, len(pairs), lay.row_sum(c, pairs), signs + 3 * n1 * plain, later, xi + bits + bare
    return _layouts[at]


def place(keys, products, rows, digits, most=2):
    """Keys with their products go to runs in order, at most two tested bits a run; keys with no product fill up; groups are dealt round."""
    linked = defaultdict(set)
    for a, b in products:
        linked[a] |= {a, b}
        linked[b] |= {a, b}
    sets, seen = [], set()
    for k in keys:
        if k in linked and k not in seen:
            s, more = {k}, True
            while more:
                new = set().union(*(linked[x] for x in s))
                s, more = new, new != s
            seen |= s
            sets.append(([x for x in keys if x in s], [p for p in products if p[0] in s]))
    runs = [dict(keys=[], prods=[], first=1)]
    for ks, ps in sets:
        assert len(ps) <= most, "a set of keys that products link needs more bits than one run tests"
        r = next((r for r in runs if len(r["prods"]) + r["first"] + len(ps) <= most), None)
        if r is None:
            runs.append(r := dict(keys=[], prods=[], first=0))
        r["keys"] += ks
        r["prods"] += ps
    fits = lambda r, more: (lambda x: x[0] <= CAP_CT and x[1] <= CAP_PAIRS and x[2] <= 24)(shape(r, 26, digits, more))
    for k in (k for k in keys if k not in seen):
        r = next((r for r in runs if fits(r, 1)), None)
        if r is None:
            runs.append(r := dict(keys=[], prods=[], first=0))
        r["keys"].append(k)
    groups = [x for x in rows if x[4] != "seed"] + [("ok group %d" % i, "ok", [], [], "ok") for i in range(6)] + [x for x in rows if x[4] == "seed"]
    for r in runs:
        r["groups"] = []
    for i, g in enumerate(groups):
        runs[i % len(runs)]["groups"].append(g)
    return runs


def shape(r, groups, digits, more=0):
    sq = sum(a == b for a, b in r["prods"])
    bare = 512 * groups + 512 + digits + r["first"] * (1024 + 512 + D_T + D_SH + 128)
    return layout(r["first"], len(r["keys"]) + more, sq, len(r["prods"]) - sq, bare)


def reads(run, rows, n_primes):
    """For each prime, the l1 bound on the parts of this run that rows at this prime read."""
    own, out = set(run["keys"]) | set(run["prods"]), []
    for p in range(n_primes):
        parts = set()
        for _, target, src, primes, kind in rows:
            if p in primes:
                parts.add(target)
                parts |= {x[0] for x in src if isinstance(x, tuple) and p in x[1]} | {x for x in src if isinstance(x, str)}
        move = sum(SQ if isinstance(x, tuple) else n1 for x in parts & own)
        if run["first"]:
            move += m_ok * ("ok" in parts or p < 6 or p in LOCK) + (m_g + m_G) * (p < 6) + m_s * ("s" in parts or p < 6) + m_a * (p < 3)
        out.append(move)
    return out


LOCK = (29, 30)


def figures(lines, most=2, one_run=False, at_mu=None):
    primes, keys, products, rows = read(lines)
    cl = [next(c for c in range(1, 20) if Fr(p, 2) ** c >= 2 ** 133) for p in primes]
    dr = [c * trits(p) for c, p in zip(cl, primes)]
    D = sum(dr)
    if one_run:
        runs = [dict(keys=keys, prods=products, first=1, groups=[x for x in rows] + [("ok", "ok", [], [], "ok")] * 6)]
    else:
        runs = place(keys, products, rows, D, most)
    f = dict(primes=primes, keys=keys, products=products, rows=rows, runs=runs, D=D, claims=sum(cl), R=len(runs))
    f["long"], f["seed"] = sum(x[4] != "seed" for x in rows) + 6, sum(x[4] == "seed" for x in rows)
    f["table"] = sum(n1 * sum(primes[p].bit_length() for p in x[3]) // 8 for x in rows) + 15360 * (4 * sum(p.bit_length() for p in primes[:6]) + 20 * sum(primes[p].bit_length() for p in [*range(6), *LOCK])) // 8
    masks = [512 * len(r["groups"]) + 1024 * r["first"] for r in runs]
    l1 = [n1 * (len(r["keys"]) + 491520 * len(r["prods"])) + r["first"] * (L1 - n1 * 491521) for r in runs]
    f["masks"] = max(masks)
    f["room"] = min(lg(mpf(PM) / 2) - lg(a + sqrt(m) * two(31.5) + r["first"] * sqrt(128) * two(34.5) + sqrt(183 * two(70) * 128)) for a, m, r in zip(l1, masks, runs))
    b_m = B_M if max(masks) <= CAP_MASKS else B_M * sqrt(mpf(max(masks)) / CAP_MASKS)
    m_ = b_m ** 2 / dev("m2") ** 2 + 16 * D * max(masks) / SN ** 2 if at_mu is None else at_mu
    post = lambda s, t: (s ** -2 + B_E ** 2 * (t ** -2 + m_)) ** mpf('-0.5')
    dl, ds = post(dev("row error"), dev("projection mask, long")), post(dev("seed error"), dev("projection mask, seed")) / mpf('62.745')
    dlo, dhi = [(dev(x) ** -2 + m_) ** mpf('-0.5') for x in ("tie, low limb", "tie, high limb")]
    hlo, hhi = sqrt(dlo ** 2 - 16), sqrt(dhi ** 2 - 16)
    st = sqrt(hlo ** 2 + 2 ** 32 * hhi ** 2)
    nl, ns, R = f["long"] * n1, f["seed"] * n1, len(runs)
    xi = n1 * (len(keys) + len(products)) + XI - 2 * n1
    count = {"mask on a secret": xi, "mask on a digit": R * D + D_T + D_SH, "projection mask, long": 512 * f["long"], "projection mask, seed": 512 * f["seed"], "m2": 512 * R, "seed error": ns, "row error": nl}
    samp = sum(count.get(k, n) * c for k, (n, (s, c)) in DRAWS.items())
    f.update(mu=m_, dl=dl, ds=ds, st=st, xi=xi, w=(width(dl, H), width(ds, H)) if min(dl, ds) > H else (0, 0))
    if min(f["w"]) >= 1:
        f["F_sp"] = (nl * ratio(width(dl, H)) + ns * (ratio(width(ds, H)) + ratio(ds)) + nl * ratio(sqrt(dl ** 2 - H * H)) + ns * ratio(sqrt(ds ** 2 - H * H))
                     + 512 * (ratio(width(dlo, hlo)) + ratio(width(dhi, hhi)) + 2 * ratio(4) + ratio(hlo * hhi / st)) + R * D * ratio(SN * sqrt(15) / 16) + samp)
    f["work"] = sum(mpf(m // 512 * n1) * m ** 2 for m in masks)
    per = [sum(d * m * m for d, m in zip(dr, reads(r, rows, len(primes)))) / (2 * SN ** 2 * 15 / 16) for r in runs]
    rest = (items["masked secrets"] + (n1 * (len(keys) - 1) + 15000 ** 2 * (len(products) - 1)) / (2 * SN ** 2) + items["centre of Gamma"] + (2 ** 24 * B_G) ** 2 * nu2 / (2 * st ** 2)
            + items["K3"] + items["digit sums on t and shares"] + two(-60))
    f.update(per=per, shift=sum(per) + rest, claim=max((mpf(2) / p) ** c for p, c in zip(primes, cl)))
    return f


def sent_received(f, t, n, round3, uploader):
    size, extra, s, r = C.size, (n - 1).bit_length(), 0, 0
    for run in f["runs"]:
        c, p, _, opened, later, long_row = shape(run, len(run["groups"]), f["D"])
        three, sums = round3(n, p, opened), 233472 * c + 483328 + 278528 + 139264 + 45696 + 110208
        late = size(long_row + 512 + f["D"] + run["first"] * (48 + 512 + D_T + D_SH), 44)
        s += sums + 52224 + 157696 + three[0] + 3584 + size(later, 44) + 170752 + 661120 + 39424 + late
        r += (sums + 52224 * n + size(NS, 77 + extra) + three[1] + 3584 + 96 * extra + size(later, 44) + 170752 + 278528 + 139264 + 45696 + 52224 * n + size(NS, 71 + extra)
              + 10752 * n + size(NS, 14 + extra) + late)
    checks = f["long"] * 16 + f["seed"] * 22 + 38
    s += 240 + 1888 * (n - 1) + 2000 + uploader * (f["table"] + 1536 * 23 // 8 + (n - t) * 15420 * 21 + 512 * checks // 8)
    r += 240 * n + 1888 * (n - 1) + 2000 * n + f["table"] + 1536 * 23 // 8 + min(t, n - t) * 15420 * 21 + 512 * (checks + (f["long"] + f["seed"] + 1) * (t - 1).bit_length()) // 8
    return s, r


def again(f, t, n):
    """Sessions in the mean, and the bytes of an uploader over them. Own checks end a session before round 23, and the key bit ends it on the reply of round 23."""
    p, bit, other = (1 - lay.own_checks(n)) ** f["R"], 0.00816, sent_received(f, t, n, C.new, 0)[0]
    unsent = lambda row: 240 + 128 * (n - 1) + sum(C.size(row * (shape(r, len(r["groups"]), f["D"])[5] + 12 * r["first"]) + 512 + f["D"] + r["first"] * (36 + 512 + D_T + D_SH), 44) for r in f["runs"])
    x = 1 / (p * (1 - bit))
    return x, sent_received(f, t, n, C.new, 1)[0] + x * (1 - p) * (other - unsent(1)) + x * p * bit * (other - unsent(0))


def decodes(lines):
    primes, keys, _, rows = read(lines)
    at, good = {k: i for i, k in enumerate(keys + ["ok"])}, set()
    for _, target, src, ps, kind in rows:
        if kind == "switch" and isinstance(src[0][0], str) and at[src[0][0]] < at[target] and math.prod(primes[p] for p in ps[SPLIT(ps):]) > 2 * 42200:
            good.add(src[0][0])
    return good >= set(keys)


SPLIT = lambda ps: next((i for i, p in enumerate(ps) if p != i), len(ps))      # chain primes come first, in order


def square_norms(count, seed=1):
    """Norms of the squares of drawn keys, in the tensor basis."""
    g, out = np.random.default_rng(seed), []
    for _ in range(count):
        x = np.zeros((5, 7, 11, 512))
        x[1:, 1:, 1:, :256] = g.choice([-1, 0, 1], p=[1 / 32, 15 / 16, 1 / 32], size=(4, 6, 10, 256))
        y = np.rint(np.fft.irfftn(np.fft.rfftn(x) ** 2, x.shape, axes=range(4)))
        y = y[..., :256] - y[..., 256:]
        y = y[1:] - y[:1]
        y = y[:, 1:] - y[:, :1]
        out.append(np.linalg.norm(y[:, :, 1:] - y[:, :, :1]))
    return np.array(out)


if __name__ == "__main__":
    ok = []
    check = lambda text, good: (ok.append(good), print(("ok   " if good else "FAIL ") + text))
    print("== Control: the base table in one run")
    b = figures(base_list())
    x = shape(b["runs"][0], len(b["runs"][0]["groups"]), b["D"])
    check(f"{b['R']} run, {x[0]} ciphertexts, {x[1]} pairs, {x[4]} later openings, long row {x[5]}, table {b['table'] + 32} B", (b["R"], x[0], x[1], x[4], x[5], b["table"] + 32) == (1, 95, 108, 1166750, 256974, 268738592))
    check(f"room {b['room']:.2f} bit, mu {up(b['mu'])}, ln F_sp {up(b['F_sp'])}, shifts {up(b['shift'])}", (f"{b['room']:.2f}", up(b["mu"]), up(b["F_sp"])) == ("0.44", "2^-38.37", "2^-17.90") and two(-12.46) < b["shift"] <= two(-12.44))
    got = [sent_received(b, t, n, rd, u) for t, n in ((3, 5), (17, 25)) for rd in (C.old, C.new) for u in (0, 1)]
    check("MB sent at 3 of 5 and 17 of 25, other and uploader, Multiply without and with carries: " + ", ".join(f"{s / 1e6:.1f}" for s, _ in got) + f"; received {got[0][1] / 1e6:.0f} and {got[4][1] / 1e6:.0f}",
          [round(s / 1e5) for s, _ in got][:2] + [round(s / 1e5) for s, _ in got][4:] == [426, 3120, 431, 3145, 352, 3066] and [round(got[i][1] / 1e6) for i in (0, 4)] == [306, 309])

    lines = (Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "_acyclic_keys.txt").read_text().splitlines()
    print("list", next((l.split()[1][:16] for l in lines if l.startswith("digest")), "with no digest"))
    print("== The chain in one run: what fails")
    one = figures(lines, one_run=True)
    sq = sum(a == b_ for a, b_ in one["products"])
    print(f"{len(one['keys'])} keys, {sq} squares, {len(one['products']) - sq} products of two keys, {len(one['rows'])} rows in the large ring, {one['long']} long and {one['seed']} seed groups, {one['xi']} secrets, rows of {one['table']} B")
    f = figures(lines)
    S = [shape(r, len(r["groups"]), f["D"]) for r in f["runs"]]
    check(f"L1 fails: over the runs below {sum(x[0] for x in S)} ciphertexts and {sum(x[1] for x in S)} pairs, against 176 and 192 (656 and 728 for a block)", sum(x[1] for x in S) > 728)
    print(f"on one long row the room of a digit sum under P/2 at T = 128 is {down(one['room'], 2)} bit, and Lemma 6 costs {up(one['shift'])}, so {min(float(a * one['shift'] / log(2) + mpf(128) / a) for a in range(2, 700)):.2f} bits at the best order")
    print(f"hints: mu {up(one['mu'])}, widths {down(one['dl'], 4)} and {down(one['ds'], 4)} over 3.2, the tie's noise 2^{lg(one['st']):.3f}; the sampler takes {up(one['work'], 1)} operations")
    print(f"tails: {len(one['products'])} embeddings above 643.8 cost {up(len(one['products']) * T_SK)}; {len(one['products']) + 1} tested bits, where the program has six candidates")

    print("== The chain in runs side by side")
    for i, (r, x) in enumerate(zip(f["runs"], S)):
        print(f"run {i}: keys {' '.join(r['keys'])}; products {len(r['prods'])}; groups {len(r['groups'])}; {x[0]} ciphertexts, {x[1]} pairs, row sum {x[2]}, long row {x[5]}; shift {up(f['per'][i])}")
    R = f["R"]
    check(f"{R} runs, each within L1, with two tested bits at most; each key, product and group in one run",
          all(x[0] <= 176 and x[1] <= 192 and x[2] <= 24 for x in S) and R <= 16 and sorted(sum((r["keys"] for r in f["runs"]), [])) == sorted(f["keys"])
          and all(set(p) <= set(r["keys"]) and len(r["prods"]) + r["first"] <= 2 for r in f["runs"] for p in r["prods"]) and sum(len(r["groups"]) for r in f["runs"]) == f["long"] + f["seed"])
    check("each key is the source of a switch by the identity or a map under a later key, with special primes above twice the bound on errors, so an opener decodes the table", decodes(lines))
    check(f"claims on rows {f['claims']}, {f['D']} digit sums a run, {R * f['D'] + D_T + D_SH} in all; all claims at a prime pass with {up(f['claim'])}", f["claim"] <= two(-133) and f["claims"] + 66 < 512)
    check(f"masks of a run at most {f['masks']}; least room under P/2 {down(f['room'], 2)} bit; mu {up(f['mu'])}", f["masks"] <= CAP_MASKS and f["room"] > 0.44 and f["mu"] <= mu)
    check(f"widths {down(f['dl'], 4)}, {down(f['ds'], 4)}; ln F_sp {up(f['F_sp'])}, and {up(figures(lines, at_mu=mu)['F_sp'])} at the base's mu; the sampler takes {up(f['work'], 1)} operations", f["dl"] >= d_l and f["ds"] >= d_u and f["st"] >= ST)
    t800 = 30720 * 64 * min(exp(1920 * (cosh(t) - 1) - t * 800 * cos(pi / 64)) for t in [mpf(i) / 1000 for i in range(250, 520)])
    tails = len(f["keys"]) * t800 + T_G + T_PROD + sum(T_A) + sum(T_PI) + chi(128, U128)
    chk = E_MAC + E_PROJ + f["claim"] + tails
    check(f"an embedding above 800: {up(t800)} a key, and else a tested value is under {float(385 * mpf(800) ** 2 * n1 / PM):.3f} P; tails {up(tails)}; eps_chk {up(chk)}", 385 * 800 ** 2 * n1 < PM and chk < E_CHK)
    snd = two(-130.74) + 16 * two(-161.8) + 80 * two(180 - 512) + 2 * two(180 - 512)
    check(f"the final check of up to 16 runs: {up(snd, 3)}, under 2^-130.7", snd < two(-130.71))
    sh = f["shift"]
    print(f"shifts sum to {up(sh)}; at order {ORDER} the factor is {float(ORDER * sh / log(2)):.2f} bit and the power costs {128 / ORDER:.2f} bit at 2^-128; ln F_eng {up(R * two(-75.78))}; Eng grows by {lg(R):.1f} bits")
    eg = cut + 2 * chi(128, U128) + chi(512, U512)
    for e in (-130.9,):
        print(f"all advantages zero, one key generation, an ideal term of 2^{e}: {up(two(-130.7) + chk + (exp(ORDER * sh) * (two(e) + eg)) ** (1 - mpf(1) / ORDER))}")

    print("== Prices")
    for t, n in ((3, 5), (7, 10), (17, 25), (67, 100), (128, 128)):
        v = [sent_received(f, t, n, rd, u) for rd in (C.old, C.new) for u in (1, 0)]
        print(f"{t} of {n}: uploader sends {v[0][0] / 1e6:.0f} MB, another {v[1][0] / 1e6:.0f}, each receives {v[0][1] / 1e6:.0f}; with carries {v[2][0] / 1e6:.0f}, {v[3][0] / 1e6:.0f}, {v[2][1] / 1e6:.0f}; "
              f"own checks end a try with {100 * (1 - (1 - lay.own_checks(n)) ** R):.1f}% (one run {100 * lay.own_checks(n):.2f}%)")
    print("tries in the mean, and MB of an uploader with carries and repeats:", "; ".join(f"{x:.2f}, {y / 1e6:.0f}" for x, y in [again(f, 3, 5), again(f, 17, 25), again(f, 128, 128), again(b, 17, 25)]))
    v = [sent_received(f, 17, 25, C.old, u) for u in (1, 0)]
    print(f"the coordinator at 17 of 25 takes in {(17 * v[0][0] + 8 * v[1][0]) / 1e9:.0f} GB and sends {25 * v[0][1] / 1e9:.0f}; base receives {sent_received(b, 17, 25, C.new, 1)[1] / 1e6:.0f} MB with carries")
    norms = square_norms(60)
    print(f"norm of a key's square: mean {norms.mean():.0f}, deviation {norms.std():.0f}, largest {norms.max():.0f} of 60, against 15,000")
    print(f"kept after the final check: {sum(x[5] for x in S) * 4 * 44 // 8 / 1e6:.0f} MB of shares and {f['xi'] * 44 // 8 / 1e6:.0f} of ties (base {256974 * 4 * 44 // 8 / 1e6:.1f} of shares); ciphertexts {sum(x[0] for x in S) / 95:.1f} times, rows {f['table'] / b['table']:.1f} times the base's")
    print(f"other roads: the largest class on a lasting key takes {-(-sum(x[1] for x in S) * NS // (2849 * 256))} sessions; acyclic_keygen_four.py counts long runs and modules")
    for name, x in (("base", b), ("chain", f)):
        groups = [(sum(g[4] != "seed" for g in r["groups"]), sum(g[4] == "seed" for g in r["groups"])) for r in x["runs"]]
        ends = liveness.fails(globals(), 17, groups, x["R"] * x["D"] + D_T + D_SH, max(max(reads(r, x["rows"], len(x["primes"]))) for r in x["runs"]))
        ends["all four"] = sum(ends.values())
        print(f"{name}: an honest try at T = 17 fails, by the normal count and by Chernoff's bound,", ", ".join(f"{k} 2^{lg(p):.2f} and 2^{lg(c):.2f}" for k, (p, c) in ends.items()))
    mb = again(f, 17, 25)[1] / 1e6
    print("an uploader's bytes are repaid after", ", ".join(f"{(mb - k) / (x - 0.0205):.0f}" for k, x in ((5.3, 3.17), (32.8, 2.44), (5.3, 1.63), (51, 0.218), (51, 0.167))), "signatures, against 3.17, 2.44, 1.63, 0.218 and 0.167 MB")

    print("== Plants")
    three = figures(lines, most=3)
    big = [shape(r, len(r["groups"]), three["D"]) for r in three["runs"]]
    check(f"three products in a run pass the cap on pairs: {max(x[1] for x in big)}", max(x[1] for x in big) > 192)
    cut_list = [l for l in lines if not (l.startswith("switch") and f" from={f['keys'][-1]} " in l + " ")]
    bent = [l.replace("to=ok", "to=" + f["keys"][0]) for l in lines]
    bare = [l.replace("sp=29,30 ", "sp= ") for l in lines]
    check("a key with no switch out of it, switches to ok bent back, and switches to ok with no special prime each fail the test on decoding", not any(map(decodes, (cut_list, bent, bare))))
    check("the engine's own step 5 gives a row sum of %d in a run of two keys with squares" % layout(0, 2, 2, 0, 12000, "old")[2], layout(0, 2, 2, 0, 12000, "old")[2] > 24)
    check("an embedding bound of 840 lets a tested value wrap", 385 * 840 ** 2 * n1 > PM)
    sys.exit(0 if all(ok) else 1)
