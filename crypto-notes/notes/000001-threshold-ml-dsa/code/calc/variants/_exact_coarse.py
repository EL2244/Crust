"""Coarse lines with an exact mend: circuits on the wires of _exact_gates.py.

A code is a chain as in _circulant.py, or leaders. Each adder drops the digits under its cut. Lines whose coarse value lies in a window are sorted into
wide slots, which fetch the dropped digits, add them, and send one bit back to the line. A second sorting fills the slots of the test.
"""
import heapq
import json
from pathlib import Path

from _exact_gates import ONE, ZERO, Q, conv, pick, upto

CHAINS = {c["name"]: c for c in map(json.loads, (Path(__file__).resolve().parent / "_circulant_codes.txt").read_text().splitlines())}
def wt(i, radix): return 1023 << i - 10 if radix and i >= 10 else 1 << i      # the weight of digit i. radix: a number is 1023 phi + rho


def lead(f): return dict(name=f"leaders {f}", M=1, f=f, k=1, t=f + 1, lead=True, outs=[f + 1])
def circ(M, f, s, rs, bins):
    """A code of Table 1 on Yedoma as a chain."""
    t, steps = 2 + len(rs), []
    v = 1
    for i, r in enumerate(rs): steps.append([v, 2 + i, r, 1, 0]); v = t + len(steps) - 1
    for e, a in bins: steps.append([v, v, e, a, 0]); v = t + len(steps) - 1
    steps.append([0, v, s, 1, 0])
    return dict(name=f"{M},{f}:base", M=M, f=f, k=1, t=t, outs=[t + len(steps) - 1], steps=steps)


def adders(code):
    """The adders in order: the vector that each gives, and its operands (vector, turn, sign, shift)."""
    if code.get("lead"): return {code["t"]: [(j, 0, 1, 0) for j in range(code["t"])]}
    t, reads, ops = code["t"], [x for st in code["steps"] for x in st[:2]], {}
    for n, (i, j, e, s, h) in enumerate(code["steps"]):
        open_ = lambda v: ops.pop(v) if v >= t and reads.count(v) == 1 else [(v, 0, 1, 0)]
        ops[n + t] = open_(i) + [(v, (x + e) % code["M"], y * s, z + h) for v, x, y, z in open_(j)]
    return ops


def matrix(code):
    """Row a M + l is line l of output a, and column b M + j is the number of dealer j in vector b."""
    M, t = code["M"], code["t"]
    v = {i: [[int(i == b and j == 0) for j in range(M)] for b in range(t)] for i in range(t)}
    for n, ops in adders(code).items(): v[n] = [[sum(s * (v[j][b][(l - e) % M] << h) for j, e, s, h in ops) for l in range(M)] for b in range(t)]
    return [[p[(l - j) % M] for p in v[o] for j in range(M)] for o in code["outs"] for l in range(M)]


def shape(code, cuts, radix=False):
    """For each vector: lowest digit, largest kept value, constant, and the dropped digits (vector, digit, turn, complement, weight).
    The sum over the integers plus the constant is the kept value plus the dropped digits."""
    out = {j: (0, 2**23 - 1, 0, []) for j in range(code["t"])}
    for (n, ops), cut in zip(adders(code).items(), cuts):
        hi, off, drops = 0, 0, []
        for j, e, s, h in ops:
            lo, x, o, d = out[j]
            assert (cut >= lo + h or lo == 0) and cut >= (10 + h if radix else 4)
            d = [(v, i, (r + e) % code["M"], g ^ (s < 0), w << h) for v, i, r, g, w in d]
            if s < 0:
                o = sum(wt(i, radix) for i in range(lo, x.bit_length())) + sum(w for *_, w in out[j][3]) - o; x = 2**x.bit_length() - 2**lo
            d += [(j, i, e, s < 0, wt(i, radix) << h) for i in range(lo, cut - h)]
            hi += (x << h) >> cut << cut; off += o << h; drops += d
        out[n] = (cut, hi, off, drops)
    return out


def tops(c, code, V, cuts):
    """V[b][j]: 23 bits. Gives the digits of all vectors, indexed by digit, with None under the cut."""
    M, sh, bits = code["M"], shape(code, cuts), {j: V[j] for j in range(code["t"])}
    for n, ops in adders(code).items():
        cut, hi = sh[n][:2]; w = hi.bit_length(); bits[n] = []
        for l in range(M):
            cols = [[] for _ in range(cut, w)]
            for j, e, s, h in ops:
                x = bits[j][(l - e) % M]
                for i in range(max(cut - h, 0), len(x)):
                    if i + h < w: cols[i + h - cut].append(c.no(x[i]) if s < 0 else x[i])
                if cut < h: assert cut == 0
            bits[n].append([None] * cut + c.add(cols, w - cut))
    return bits


def add16(c, cols, pend):
    """Adds four columns modulo 16. The carry into digit 3 is not kept: its products join pend, for one place at the end."""
    cols, out, k = [list(x) for x in cols], [], 0
    for i in range(2):
        ones = sum(w[0] == "1" for w in cols[i]); cols[i + 1] += [ONE] * (ones // 2); ones &= 1
        h = [(w[1], j, w) for j, w in enumerate(w for w in cols[i] if w[0] not in ("0", "1"))]; heapq.heapify(h)
        while len(h) >= 2:
            take = [heapq.heappop(h)[2] for _ in range(min(3, len(h)))]
            if len(take) == 2: take.append(ONE if ones else ZERO); ones = 0
            a, b, d = take; cols[i + 1].append(c.place([(c.xor(a, d), c.xor(b, d))], [d])); k += 1
            heapq.heappush(h, (max(a[1], b[1], d[1]), 99 + k, c.xor(a, b, d)))
        w = h[0][2] if h else ZERO
        if ones: cols[i + 1].append(w); w = c.no(w)
        out.append(w)
    run, pend = ZERO, list(pend)
    for w in cols[2]: pend.append((w, run)); run = c.xor(run, w)
    return out + [run, c.xor(*cols[3])], pend


def lows(c, code, bits, cuts, radix):
    """The sum d of the dropped digits modulo 16. For each line: four columns of the last adder, the waiting products, and a constant to add."""
    M, sh, vec, add, out = code["M"], shape(code, cuts, radix), {}, {j: 0 for j in range(code["t"])}, []
    for (n, ops), cut in zip(adders(code).items(), cuts):
        vec[n] = []
        for l in range(M):
            cols, pend, k = [[], [], [], []], [], 0
            for j, e, s, h in ops:
                if j in vec:
                    x, p = vec[j][(l - e) % M]
                    for i in range(4 - h): cols[i + h].append(c.no(x[i]) if s < 0 else x[i])
                    pend += [] if h else p
                    k += (sum(d[-1] for d in sh[j][3]) - 15 - add[j] if s < 0 else add[j]) << h
                for i in range(sh[j][0], cut - h):
                    w, x = wt(i, radix) << h, bits[j][(l - e) % M][i]; x = c.no(x) if s < 0 else x
                    if w % 16 and w & w - 1: cols[i - 10 + h].append(c.no(x)); k -= 1 << i - 10 + h      # 1023 is -1 modulo 16
                    elif w % 16: cols[i + h].append(x)
            add[n] = k % 16
            if n in code["outs"]: out.append((cols, pend, add[n]))
            else: vec[n].append(add16(c, cols, pend))
    return out


def const(x, n): return [ONE if x >> i & 1 else ZERO for i in range(n)]


def flag_w(c, T, cut, u, radix):
    """T: digits of a line from the cut. H = (digits 13 to 22) + Qc, or these digits alone under radix. The flag says 512 - u <= H < 512, and g = [H >= 512] is a form that waits."""
    K, skip = T[23:], c.fault == "flag"
    three = lambda a, b: [c.no(c.mul(c.no(a), c.no(b)))] if u == 3 else []
    if radix: return c.every(T[15 + skip:22] + [c.no(T[22])] + three(T[13], T[14])), ([], [T[22]]), T[cut:15] + K
    k = max(len(K), 3); assert k <= 6
    lo = c.add([[T[13 + i]] + K[i:i + 1] for i in range(k)], k + 1); cy, v = lo[k], T[13 + k:23]
    p = c.every(v[1:-1] + [c.no(v[-1])])
    flag = c.every([p, c.xor(v[0], cy)] + lo[2 + skip:k] + three(lo[0], lo[1]))
    return flag, ([(p, c.mul(v[0], cy))], [v[-1]]), T[cut:13] + lo[:2] + K


def flag_y(c, T, cut, w):
    """F1 = L + 2^13 (Qc + 1). The flag says that its digits w to 19 are all 1. The carry into digit 20 is a form that waits."""
    K = T[23:]; k = max(len(K), 2); assert k <= 6
    lo = c.add([[T[13 + i]] + K[i:i + 1] + [ONE] * (i == 0) for i in range(k)], k + 1); cy, u = lo[k], T[13 + k:20]
    F = T[:13] + lo[:k]
    p = c.every(u[1:])
    flag = c.every([p, c.xor(u[0], cy)] + F[w + (c.fault == "flag"):])
    return flag, ([(p, c.mul(u[0], cy))], []), F[cut:w] + K


def sigma(K, radix): return (4096 * 1023 if radix else 2**22) - 8192 - K      # the cut of the rounding
def k1(K): return 512 + K


# ---- wide slots
def count_hot(c, flags, cap):
    live = [x for x in flags if x[0] != "0"]
    bits = c.add([live], len(live).bit_length()); n = min(cap.bit_length(), len(bits))
    return c.onehot(bits[:n], c.every([c.no(x) for x in bits[n:]]))[:cap + (c.fault != "block cap")]


def wide(c, flags, J, fan, caps, late=None, only=None):
    """flags[b]: the flags of block b, filled with zeros to a multiple of four. Gives ok and, for each wide slot, nu, sel over blocks and one in the block."""
    c.part, c.flags = "wide counts", flags
    counts = [count_hot(c, x, caps[0]) if any(w[0] != "0" for w in x) else [ONE] for x in flags]
    level, pres = counts, []
    c.part = "wide prefixes"
    for i, m in enumerate(fan):
        nxt, pre = [], []
        for u in range(0, len(level), m):
            run = [[ONE]]
            for k, x in enumerate(level[u:u + m]): run.append(conv(c, run[-1], x, (late[k] if late and i == len(fan) - 1 else min(J, caps[i + 1])) - (c.fault == "node cap")))
            pre.append(run); nxt.append(run[-1])
        pres.append(pre); level = nxt
    assert len(level) == 1
    total = level[0]; ok = c.xor(*total)
    c.part = "wide offsets"
    off, span = [[ONE]], [J - 1]
    for i in reversed(range(len(fan))):
        cap = lambda u, k: min(J - 1, late[k]) if late and i == len(fan) - 1 else span[u]
        new = [(o if k == 0 else conv(c, o, pres[i][u][k], cap(u, k)), cap(u, k)) for u, o in enumerate(off) for k in range(len(pres[i][u]) - 1)]
        off, span = [x for x, _ in new], [x for _, x in new]
    off.append(total)
    more = [[c.xor(*x[r + 1:]) for r in range(caps[0])] for x in counts]
    acc = [[ZERO] for _ in off]
    slots = []
    for j in range(J):
        c.part = "wide place"
        for a, o in zip(acc, off): a[0] = c.xor(a[0], o[j]) if j < len(o) else a[0]
        if only is not None and j != only: slots.append(None); continue
        before = dict(c.count)
        nu = c.xor(*total[j + 1:])
        sel = [c.xor(acc[b][0], acc[b + 1][0]) for b in range(len(counts))]
        rho = [c.place([(off[b][j - r], more[b][r]) for b in range(len(counts)) if j - r < len(off[b])]) for r in range(1, min(caps[0], j + 1))]
        rho = [c.xor(nu, *rho)] + rho
        g = len(flags[0])
        one = [nu] if g == 1 else pick(c, [c.place([(sel[b], flags[b][t]) for b in range(len(counts))]) for t in range(g)], rho, nu, caps[0])
        slots.append((nu, sel, one))
        if only is not None:                               # the last slot takes no fewer places than any other
            for key in list(c.count): c.count[key] += (J - 1) * (c.count[key] - before.get(key, 0))
    return ok, slots


def gather(c, sel, rows): return c.place(list(zip(sel, rows)))


def summed(c, items, start, n):
    """The sum of bits with weights 2^i, 1023 2^i or -2^i, plus start, on n digits."""
    cols = [[] for _ in range(n)]
    for x, w in items:
        if w < 0: cols[(-w).bit_length() - 1].append(c.no(x)); start += w
        elif w & w - 1: i = w.bit_length() - 10; cols[i + 10].append(x); cols[i].append(c.no(x)); start -= 1 << i
        else: cols[w.bit_length() - 1].append(x)
    return c.add([x + [y] for x, y in zip(cols, const(start % 2**n, n))], n)


def mend_w(c, P, nu, pay, dropped):
    """pay: coarse digits from the cut to 14, then Qc. Gives corr = [r >= sigma], near, the ten bits of a + 512, and lone."""
    c.part = "mend"
    cut, rx = P["cut"], P["radix"]; n = 15 - cut
    z0 = summed(c, [(x, wt(cut + i, rx)) for i, x in enumerate(pay[:n])] + dropped + [(x, -1 << i) for i, x in enumerate(pay[n:])], 2**16 + 508 * wt(13, rx) - sigma(P["K"], rx), 17)      # r - sigma + 2^16
    run, t, up = c.every(z0[:4]), [], c.no(z0[16]) if c.fault != "lone" else ZERO      # t = z0 + 1 - corr, from digit 4 on
    for x in z0[4:16]: t.append(c.place([(up, run)], [x])); run = c.mul(run, x)
    lone = c.mul(up, run); top = c.xor(z0[16], lone)
    near = c.every([nu, c.xor(t[9], top), c.xor(t[10], top), c.xor(t[11], top)])
    return z0[16] if c.fault != "mend" else ZERO, near, t[:9] + [top], lone


def mend_y(c, P, nu, pay, dropped):
    """pay: coarse digits from the cut to w - 1, then Qc. Gives corr, near and the ten bits of a + 511."""
    c.part = "mend"
    cut, w = P["cut"], P["w"]; n = w - cut
    y = summed(c, [(x, 1 << cut + i) for i, x in enumerate(pay[:n])] + dropped + [(x, -1 << i) for i, x in enumerate(pay[n:])], 2**(w + 1) + k1(P["K"]) + 512 - 2**w, w + 2)
    near = c.every([nu, y[w + 1]] + [c.no(x) for x in y[10:w + 1]])
    return c.place([(near, c.no(y[9]))], [y[w + 1]]) if c.fault != "mend" else ZERO, near, y[:10]


def compact(c, flags, pay, J, g=4, fan=None):
    """The entries with a flag move to J slots in their order. Gives ok and for each slot nu and the payload."""
    c.part = "compact"
    blocks = [flags[i:i + g] for i in range(0, len(flags), g)]
    step = lambda a, x, cap: [c.place([(x, c.xor(a[k] if k < len(a) else ZERO, a[k - 1] if k else ZERO))], [a[k] if k < len(a) else ZERO]) for k in range(min(len(a), cap) + 1)]
    cnt = []
    for b in blocks[:-1]:
        a = [ONE]
        for x in b: a = step(a, x, J)
        cnt.append(a)
    off = [[ONE]]
    if fan:
        sup, run = [[ONE]], []
        for u in range(0, len(cnt), fan):
            r = [[ONE]]
            for x in cnt[u:u + fan]: r.append(conv(c, r[-1], x, J))
            run.append(r)
            if u + fan <= len(cnt): sup.append(conv(c, sup[-1], r[-1], J))
        off = [sup[b // fan] if b % fan == 0 else conv(c, sup[b // fan], run[b // fan][b % fan], J) for b in range(len(blocks))]
    else:
        for x in cnt: off.append(conv(c, off[-1], x, J))
    G = []
    for u, (b, a) in enumerate(zip(blocks, off)):
        for i, x in enumerate(b):
            G.append(a)
            if i < len(b) - 1 or u == len(blocks) - 1: a = step(a, x, J)
    G.append(a); total = a; out = []
    for j in range(J):
        sel = [c.xor(upto(c, G[i], j), upto(c, G[i + 1], j)) for i in range(len(flags))]
        out.append((c.xor(*total[j + 1:]), [gather(c, sel, [p[i] for p in pay]) for i in range(len(pay[0]))]))
    return c.xor(*total), out


# ---- a pool of groups
def plan(code, cuts, kind, w, radix=False):
    """w: the window has 2^w values for a nonce, and w steps of digit 13 for the rounding. E bounds the sum of the dropped digits and K bounds Qc.
    An array serves one pair (vector, digit) for each output. Items that a line reads once come by blocks."""
    sh = shape(code, cuts, radix); zs = [sh[o] for o in code["outs"]]
    cut, K, E = zs[0][0], max(z[1] >> 23 for z in zs), max(sum(d[-1] for d in z[3]) for z in zs); unit = wt(cut, radix)
    assert all(z[0] == cut for z in zs)
    many, once = [], []
    for z in zs:
        n = {}
        for v, i, *_ in z[3]: n[v, i] = n.get((v, i), 0) + 1
        many.append([x for x in n if n[x] > 1]); once.append([d for d in z[3] if n[d[:2]] == 1])
    by = lambda ds: {x: [d for d in ds if d[-1] == x] for x in {d[-1] for d in ds}}
    on, mn = [by(o) for o in once], [by([d for d in z[3] if d[:2] in m]) for z, m in zip(zs, many)]
    rows = lambda tabs: [(x, n) for x in sorted({x for t in tabs for x in t}) for n in range(max(len(t.get(x, [])) for t in tabs))]
    size = w * wt(13, radix) if kind == "w" else 2**w
    ok = cut <= 13 and 16385 + E + K < size + unit and K < 64 if kind == "w" else cut <= min(w, 13) and w <= 13 and 1024 + E + K < size + unit and E + K < 2**(w + 1) - 1024 and K < 64
    pure = code.get("lead") or all([n for n, ops in adders(code).items() for j, *_ in ops if j == a] == [code["outs"][a]] for a in range(code["k"]))
    return dict(K=K, cut=cut, E=E, off=[z[2] for z in zs], many=many, on=on, mn=mn, once=rows(on), reads=rows(mn), arrays=max(map(len, many)), ok=ok, w=w, radix=radix,
                safe=size - unit + E + K + 1, tight=size + K + 1 if pure else size - unit + E + K + 1)


def pool(c, code, cuts, kind, V, J, U, fan, caps, late, w, public, radix=False, spread=False, only=None):
    """V[g][b][j]: the numbers of group g. Lines are (g, a, l). For leaders M is 1 and U lines make a block; else a vector has U blocks.
    public(c, h) gives for each line the public bits of its part and place, for each part the number of wide slots that can hold it, and a round. only: run this wide slot alone, for counts.
    Gives w1 or h for each line, ok, and for each wide slot its flags by part and its payload."""
    M, k, P = code["M"], code["k"], plan(code, cuts, kind, w, radix); nk = max(P["K"].bit_length(), 1)
    c.part = "lines"
    bits = [tops(c, code, x, cuts) for x in V]
    low = [lows(c, code, x, cuts, radix) for x in bits] if kind == "w" else None
    c.part = "flags"
    line = {}
    for g, b in enumerate(bits):
        for a, o in enumerate(code["outs"]):
            for l in range(M):
                T = b[o][l] + [ZERO] * (23 + nk - len(b[o][l]))
                line[g, a, l] = (flag_w(c, T, P["cut"], w, radix) if kind == "w" else flag_y(c, T, P["cut"], w)) + (T,)
    if M == 1: blocks = [[(g, 0, 0) for g in range(u, min(u + U, len(V)))] for u in range(0, len(V), U)]; gs = U
    else:
        gs = -(-M // U); blocks = [[(g, a, l) for l in range(u * gs, min(u * gs + gs, M))] for g in range(len(V)) for a in range(k) for u in range(U)]
    wide_g = -(-gs // 4) * 4
    ok, slots = wide(c, [[line[x][0] for x in b] + [ZERO] * (wide_g - len(b)) for b in blocks], J, fan, caps, late, only)
    c.part = "full"; told = c.show(ok) if c.fault != "told" else (c.all, 0)                    # ok' opens, and the tops of nonces are multiplied by the reply
    wire = lambda g, d, l: (lambda x: c.no(x) if d[3] else x)(bits[g][d[0]][(l - d[2]) % M][d[1]])
    def by_block(sel, one, f):
        col = lambda t: [(s, f(b[t])) for s, b in zip(sel, blocks) if t < len(b)]
        return c.place([(one[t], c.place(col(t))) for t in range(gs)])
    before, back, mended = dict(c.count), [], []
    for j in ([only] if only is not None else range(J)):
        nu, sel, one = slots[j]; c.part = "fetch"
        pay = [by_block(sel, one, lambda x: line[x][2][i]) for i in range(len(line[0, 0, 0][2]))]
        got = [(by_block(sel, one, lambda x: wire(x[0], P["on"][x[1]][wt][n], x[2]) if n < len(P["on"][x[1]].get(wt, [])) else ZERO), wt) for wt, n in P["once"]]
        if P["arrays"]:
            sa = {(g, a): c.xor(*[s for s, b in zip(sel, blocks) if b[0][:2] == (g, a)]) for g in range(len(V)) for a in range(k)} if U > 1 else {b[0][:2]: s for s, b in zip(sel, blocks)}
            arr = [[c.place([(s, bits[g][P["many"][a][n][0]][l][P["many"][a][n][1]]) for (g, a), s in sa.items() if n < len(P["many"][a])]) for l in range(M)] for n in range(P["arrays"])]
            c.part = "select"
            su = {(a, u): c.xor(*[s for i, s in enumerate(sel) if i % (k * U) == a * U + u]) for a in range(k) for u in range(U)}
            o = {(a, u * gs + t): c.mul(s, one[t]) for (a, u), s in list(su.items())[1:] for t in range(gs) if u * gs + t < M}
            o.update({(0, t): c.xor(one[t], *[x for (a, l), x in o.items() if l % gs == t]) for t in range(min(gs, M))})
            for wt, n in P["reads"]:
                pairs = []
                for (a, l), x in o.items():
                    if n < len(P["mn"][a].get(wt, [])):
                        d = P["mn"][a][wt][n]; y = arr[P["many"][a].index(d[:2])][(l - d[2]) % M]; pairs.append((x, c.no(y) if d[3] else y))
                got.append((c.place(pairs), wt))
        m = (mend_w if kind == "w" else mend_y)(c, P, nu, pay, got)
        c.part = "scatter"
        back.append((sel, [c.mul(m[0], one[t]) for t in range(gs)])); mended.append(m)
    if only is not None:
        for key in list(c.count): c.count[key] += (J - 1) * (c.count[key] - before.get(key, 0))
    at = {x: (b, t) for b, blk in enumerate(blocks) for t, x in enumerate(blk)}
    out = {}
    c.part = "ends"
    for x, (flag, (pairs, lin), pay, T) in line.items():
        b, t = at[x]; pairs = pairs + [(sel[b], co[t]) for sel, co in back]
        if kind == "y":
            d20 = c.place(pairs, lin + [T[20]], "open"); c21 = (c.val(T[20]) & ~d20[0] & c.all, d20[1])
            d21 = c.show(c.xor(T[21], c21)); c22 = (c.val(T[21]) & ~d21[0] & c.all, d21[1])
            out[x] = [(c.val(d) & c.val(told), max(d[1], told[1] + 1)) for d in (d20, d21, c.show(c.xor(T[22], c22)))]
        else:
            cols, pend, o16 = low[x[0]][x[1] * M + x[2]]; K = T[23:27]
            x16 = (o16 - sigma(P["K"], radix) - 15) % 16              # l = r - sigma, with r = d - Qc, less phi under radix
            cols = [cols[i] + [c.no(K[i]) if i < len(K) else ONE] for i in range(4)]
            for i in range(P["cut"], 14) if radix else (): cols[i - 10].append(c.no(T[i])); x16 = (x16 - (1 << i - 10)) % 16
            if spread:                                         # w1 = (l + 1) - (g + corr), each digit a kept place
                l, pend = add16(c, [cols[i] + const((x16 + 1) % 16, 4)[i:i + 1] for i in range(4)], pend)
                w0 = c.place(pairs, lin + [l[0]]); w1 = c.place([(c.no(l[0]), w0)], [l[1]]); w2 = c.place([(c.no(l[1]), w1)], [l[2]])
                out[x] = [w0, w1, w2, c.place(pend + [(c.no(l[2]), w2)], [l[3]])]
            else:
                cols[0].append(c.place(pairs, lin + [ONE]))
                l, pend = add16(c, [cols[i] + const(x16, 4)[i:i + 1] for i in range(4)], pend)
                out[x] = l[:3] + [c.place(pend, [l[3]])]
    if only is not None: c.count["ends", "products"] += (J - 1) * len(line)
    c.part = "names"
    where, reach, late = public(c, out); parts, nb = len(reach), len(where[0, 0, 0][1]); before, entries = dict(c.count), []
    for (sel, _), m, j in zip(back, mended, [only] if only is not None else range(J)):
        one = slots[j][2]
        def form(f):
            cut = lambda s, m: s if m is True else (c.val(s) & m, s[1])      # a public bit, which may differ from case to case
            x = c.place([(one[t], c.xor(*[cut(s, m) for s, b in zip(sel, blocks) if t < len(b) for m in [f(b[t])] if m is not False])) for t in range(gs)])
            return (x[0], max(x[1], late + 1)) if x[0] not in ("0", "1") else x
        place = [form(lambda x: where[x][1][i]) for i in range(nb)]
        fl = [(c.mul(m[1], form(lambda x: where[x][0][u])) if j < reach[u] else ZERO) for u in range(parts)] if parts > 1 or kind == "y" else [m[1]]
        entries.append((fl, place + m[2] + list(m[3:])))
    if only is not None:
        for key in list(c.count): c.count[key] += (J - 1) * (c.count[key] - before.get(key, 0))
    return out, ok, entries


def trim2(c, nu, A, lone):
    """A = a + 512 or a + 511 on ten bits. nu' is 1 on the zone, where A > 2 off the lone point."""
    c.part = "slot trim"
    z = c.every([nu] + [c.no(x) for x in A[2:]]); cut = c.mul(z, c.no(c.mul(A[0], A[1]))) if c.fault != "trim" else ZERO
    lam = c.mul(nu, lone)
    return c.xor(nu, cut, lam), lam


# ---- counts
import math
from collections import Counter
from functools import lru_cache
from _exact_gates import CODES_P, KEEP_Q, Circuit, DIGITS, entered, fold, fresh, lines, place_counts, tables, tally

BASE = [circ(9, 4, 8, [], [(6, 1), (2, 1)]), circ(13, 6, 2, [], [(1, 1), (1, 1), (3, 1)]), circ(17, 8, 15, [16], [(4, -1), (6, -1)]), circ(21, 8, 8, [], [(1, -1), (5, -1), (9, 1)]),
        circ(25, 8, 23, [], [(5, 1), (18, -1), (6, -1)]), circ(25, 12, 15, [10], [(23, 1), (16, 1), (22, 1)])]
NAMED = dict(CHAINS, **{c["name"]: c for c in BASE + [lead(f) for f in (1, 2, 3, 4)]})


def over(n, chi, cap):
    """log2 of a bound on more than cap flags among n lines, if each set S is flagged with chance at most the product of chances with mean chi (factorial moments)."""
    if cap >= n: return -math.inf
    best, x = 0.0, 0.0
    for j in range(1, cap + 2):
        x += math.log2((n - j + 1) * chi / (cap + 2 - j)); best = min(best, x)
    return best
def least(n, chi, bits, nodes=1): return next(k for k in range(n + 1) if over(n, chi, k) + math.log2(nodes) <= -bits)
def chance(code, P, kind):
    """The bound on the chance that a line is a suspect, as a mean over whole vectors, with a margin of a thousandth."""
    if kind == "w": return P["tight"] / Q * 1.001
    share = 0 if code.get("lead") else code["f"] / code["M"]
    return 8 * (share * P["safe"] + (1 - share) * P["tight"]) / Q * 1.001


def layout(code, P, kind, N, U, root, bits, level):
    M, k = code["M"], code["k"]; G = -(-N // (M * k)); N = G * M * k; chi = chance(code, P, kind); worst = chi if kind == "w" or M == 1 else 8.008 * P["safe"] / Q
    J, gs, B = least(N, chi, bits), U if M == 1 else -(-M // U), -(-G // U) if M == 1 else G * k * U
    part = lambda size: worst if size < M else chi * (1 + M / size) if kind == "y" and M > 1 else chi      # a node may cut two vectors at their corrupt positions
    fan, size, caps, n = [], gs, [min(gs, least(gs, part(gs), level, B))], B
    delta = 2**over(N, chi, J) + B * 2**over(gs, part(gs), caps[0])
    while n > root * 1.5:
        m = 2 if len(fan) < 3 else 4 if n >= 4 * root else 2
        fan.append(m); size *= m; n = -(-n // m); caps.append(min(J, least(size, min(worst, part(size)), level, n))); delta += n * 2**over(size, min(worst, part(size)), caps[-1]) * (caps[-1] < J)
    late = [min(J, least(min(N, size * (i + 1)), min(worst, part(size * (i + 1))), level, n)) for i in range(n - 1)] + [J]
    delta += sum(2**over(min(N, size * (i + 1)), min(worst, part(size * (i + 1))), x) for i, x in enumerate(late[:-1]) if x < J)
    true = lambda b: b * gs if M == 1 else b // U * M + min(b % U * gs, M)      # lines in the first b blocks
    return dict(G=G, N=N, J=J, fan=fan + [n], caps=caps + [J], late=late, size=size, chi=chi, delta=delta, ends=[true((i + 1) * size // gs) for i in range(n)])


class Early(Circuit):
    """A circuit whose wires may stand before round 0."""
    def xor(s, *ws):
        w = super().xor(*ws); return w if w[0] in ("0", "1") else (w[0], max(x[1] for x in ws if x[0] not in ("0", "1")))
    def place(s, pairs, lin=(), kind="kept"):
        before, w = s.count[s.part, "products"] + s.count[s.part, "open1"], super().place(pairs, lin, kind)
        live = [x[1] for a, b in pairs if "0" not in (a[0], b[0]) for x in (a, b) if x[0] != "1"] + [x[1] for x in lin if x[0] not in ("0", "1")]
        return (w[0], max(live) + (s.count[s.part, "products"] + s.count[s.part, "open1"] > before)) if live and w[0] not in ("0", "1") else w


@lru_cache(None)
def pool_counts(name, cuts, kind, w, radix, sizes, U, root, spread, bits=77, names=None, early=0):
    """A pool for parts of these sizes. Counts of places and products, rounds from the inputs, and the number of wide slots that each part reads.
    names: bits of a place, by default those of the largest part. early: the round of the numbers of a rounding that absorb nothing, where the others stand at round 1."""
    code = NAMED[name]; P = plan(code, cuts, kind, w, radix); keep = KEEP_Q if kind == "y" else 1
    L = layout(code, P, kind, math.ceil(sum(sizes) / keep), U, root, bits, bits + 5)
    ends = [(x + 5 * math.sqrt(x * (1 - keep))) / keep for x in (sum(sizes[:u + 1]) for u in range(len(sizes)))]      # the last line of a part, with a margin of five deviations
    reach = [next((x for x, z in zip(L["late"], L["ends"]) if z >= e), L["J"]) for e in ends]
    c = (Early if early else Circuit)(1); when = lambda b: 1 if kind == "y" or code["M"] == 1 or b < code["k"] else early
    V = [[[[(0, when(b))] * 23 for _ in range(code["M"])] for b in range(code["t"])] for _ in range(L["G"])]
    pub = lambda c, out: ({x: ([True] * len(sizes), [True] * (names or (max(sizes) - 1).bit_length())) for x in out}, [L["J"]] * len(sizes), max(v[-1][1] for v in out.values()) if kind == "y" else 0)
    out, ok, ent = pool(c, code, cuts, kind, V, L["J"], U, L["fan"], L["caps"], L["late"], w, pub, radix, spread, L["J"] - 1)
    by = Counter()
    for (p, kd), v in c.count.items(): by[kd] += v; by[p, kd] = v
    by["kept"] -= 2 * sum(L["J"] - r for r in reach) * (len(sizes) > 1 or kind == "y")
    B = math.prod(L["fan"]); gs = U if code["M"] == 1 else -(-code["M"] // U)
    join = sum(by[p, "products"] for p in ("fetch", "names", "wide place", "select")) + L["J"] * L["N"]      # under weights by pairs these join in the check
    return dict(L, by=by, reach=reach, rows=by["products"] - join + L["J"] * (code["k"] * code["M"] + 6 * gs + 200) + B * (3 + L["caps"][0]), merged=L["J"] * B * (3 + L["caps"][0]) + L["N"] * 40, last=max(x[1] for x in ent[0][1] + ent[0][0]), end=max(v[-1][1] for v in out.values()),
                numbers=23 * L["N"] * (code["t"] - bool(code.get("lead"))) / code["k"], P=P)


@lru_cache(None)
def compact_counts(n, J, width):
    best = None
    for g in (2, 3, 4, 6):
        for fan in (3, 4, 5, 6):
            c = Circuit(1); ok, sl = compact(c, [(0, 0)] * n, [[(0, 0)] * width] * n, J, g, fan); t = tally(c); last = max(w[1] for s in sl for w in s[1])
            if best is None or t["kept"] + 25 * last < best[0]: best = t["kept"] + 25 * last, dict(kept=t["kept"], products=t["products"], rows=t["products"] - J * (width - 1) * n, merged=width * n, last=last, g=g, fan=fan)
    return best[1]


@lru_cache(None)
def mask_counts(code, kind):
    mp = CODES_P[code]; c = Circuit(1); A = [(0, 0)] * 10
    root, _ = trim2(c, (0, 0), A, (0, 0) if kind == "w" else ZERO); one = tally(c); c.count.clear(); c.part = ""
    for T, hi, _ in lines(c, mp, fresh(mp, 10, -99), 1023, [[(A, 1023)]] * mp["k"]): c.part = ""; lo, hi = tables(c, fold(c, T, 10, 11), root); c.part = ""
    return dict(tally(c, mp["k"]) + one, in_p=10 * entered(mp), last=max(x[1] for x in lo + hi))
