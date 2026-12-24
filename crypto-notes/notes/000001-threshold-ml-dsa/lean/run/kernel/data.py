# data.py OUT B:LIST:PLACEMENT ...: writes Lean modules with the terms of table 0 of each list (table 1 for a wrap) and its placement (KD*), and with the
# templates, rows and values that all lists share (KDict*). The kernel tests the terms against the bytes that bytes.py
# writes, and these bytes and the placements against the files in the modules of same.py. ../aggregate-kernel.sh says what a reader trusts.
import sys, array, collections
def read(b):
    i = 4; assert b[:4] == b"TRW1"
    def var():
        nonlocal i
        x = s = 0
        while True:
            c = b[i]; i += 1; x |= (c & 127) << s; s += 7
            if c < 128: return x
    st = [var() for _ in range(3)]
    dims = [[var() for _ in range(3)] for _ in range(1 << st[2])]
    vals = [(1, 0, 0, 0)] + [tuple(var() for _ in range(4)) for _ in range(var())]
    tpls = []
    for _ in range(var()):
        rb = var(); tpls.append((rb, [(var(), var()) for _ in range(var())]))
    terms = [tuple(var() for _ in range(8)) for _ in range(var())]
    assert i == len(b)
    return st, dims, vals, tpls, terms
LAYS = {16: [20, 6, 0, 136, 1, 14, 8, 360448], 20: [22, 6, 0, 540, 2, 16, 9, 1441792], 24: [20, 6, 0, 157, 1, 14, 8, 262144],
        28: [22, 6, 0, 624, 2, 16, 9, 1048576], 48: [20, 6, 0, 187, 1, 14, 9, 98304], 52: [22, 6, 0, 744, 2, 16, 10, 393216],
        17: [20, 6, 0, 128, 1, 13, 8, 393216], 21: [22, 6, 0, 510, 2, 16, 9, 1572864], 113: [20, 6, 0, 149, 1, 14, 8, 294912],
        117: [22, 6, 0, 593, 2, 16, 9, 1179648], 25: [20, 6, 0, 179, 1, 14, 9, 131072], 121: [22, 6, 0, 713, 2, 16, 10, 589824],
        61: [20, 6, 0, 128, 1, 13, 12, 393216], 93: [20, 6, 0, 149, 1, 14, 12, 294912],
        109: [20, 6, 0, 134, 1, 14, 8, 376832], 13: [20, 6, 0, 152, 1, 14, 8, 294912], 29: [22, 6, 0, 605, 2, 16, 9, 1245184],
        141: [20, 6, 0, 172, 1, 14, 8, 212992], 169: [22, 6, 0, 686, 2, 16, 9, 851968],
        308: [20, 6, 0, 128, 29, 14, 13, 344064], 310: [20, 6, 0, 149, 29, 14, 14, 229376], 314: [20, 6, 0, 149, 29, 14, 14, 229376],
        157: [18, 6, 0, 46, 1, 12, 8, 36864], 161: [19, 6, 0, 91, 1, 13, 8, 73728], 165: [20, 6, 0, 181, 1, 14, 8, 147456],
        173: [18, 5, 0, 94, 1, 12, 9, 32768], 177: [19, 5, 0, 185, 1, 13, 9, 65536], 181: [20, 6, 0, 185, 1, 14, 9, 131072],
        205: [18, 5, 0, 95, 2, 12, 9, 28672], 209: [19, 6, 0, 94, 2, 13, 9, 57344], 213: [20, 6, 0, 186, 4, 14, 9, 114688]}
# The small system bytes of the module form, of the ring form, of the form near category 3 and of the form for unregistered
# keys. For each system, the module and the namespace of its layouts.
MODULE, RING, NEAR, ANY = [16, 20, 24, 28, 48, 52], [17, 21, 113, 117, 25, 121], [61, 93], [109, 13, 29, 141, 169]
# For trees, 300 + N names the join and 400 + N the wrap of the size class N, which are the tables 0 and 1 of one list. The outer
# systems go by their bytes.
JOIN, WRAP, OUTER = [308, 310, 314], [408, 410, 414], [157, 161, 165, 173, 177, 181, 205, 209, 213]
LAYS.update({c + 100: LAYS[c] for c in JOIN})
def size(c): return "⟨%d, %d⟩" % (c % 100, min(c % 100, 10))
def listed(folder, c): return open("%s/%s.trw" % (folder, "middle%d" % (c % 100) if c in JOIN + WRAP else c), "rb").read()
def names(c):
    if c in JOIN + WRAP + OUTER: return "Aggregate.Trees.Statement.Recorder", "Aggregate.Tree.Rec"
    if c in ANY: return "Aggregate.Unregistered.Statement.Fidelity.TieDefs", "Aggregate.Iop.Fidelity.Tie.Any"
    if c in MODULE: return "Aggregate.Circuit.Statement.Fidelity.ModRecorder", "Aggregate.Iop.Mod.Fidelity.Tie"
    return tuple(x % ("RingForm" if c in RING else "High") for x in ("Aggregate.%s.Statement.Recorder", "Aggregate.%s.Rec"))
def load(f, c):
    w = array.array("Q"); w.frombytes(open(f, "rb").read()); i = 0; pl = []
    for _ in range(6): n = w[i]; pl.append(list(w[i + 1:i + 1 + n])); i += 1 + n
    assert i == len(w)
    return LAYS[c], pl
def segments(a, bits):
    n = len(a); M = (1 << bits) - 1; df = [(a[i + 1] - a[i]) & M for i in range(n - 1)]; K = 6
    nxt = [-1] * n; last = {}
    for i in range(n - 1 - K, -1, -1):
        g = tuple(df[i:i + K]); nxt[i] = last.get(g, -1); last[g] = i
    tab = []; memo = {}; segs = []; lit = None; i = 0
    def put(s, p):
        g = tuple(df[s:s + p - 1])
        if g not in memo: memo[g] = len(tab); tab.extend(a[s:s + p])
        return memo[g]
    def close(e):
        nonlocal lit
        if lit is not None:
            o = put(lit, e - lit); segs.append((lit, e - lit, 0, o, (a[lit] - tab[o]) & M)); lit = None
    while i < n:
        best = None; j = nxt[i]; ps = [1]; c = 0
        while j >= 0 and c < 40 and j - i <= 4000: ps.append(j - i); j = nxt[j]; c += 1
        for p in ps:
            if i + p >= n: continue
            e = i + p
            while e < n - 1 and df[e] == df[e - p]: e += 1
            L = e + 1 - i
            if L < 2 * p: continue
            cost = (7 + (0 if tuple(df[i:i + p - 1]) in memo else p)) / L
            if best is None or cost < best[0]: best = (cost, p, L)
            if L > 20000: break
        if best and best[0] < 0.45:
            close(i); _, p, L = best; o = put(i, p); segs.append((i, p, (a[i + p] - a[i]) & M, o, (a[i] - tab[o]) & M)); i += L
        else:
            if lit is None: lit = i
            i += 1
            if i - lit >= 64: close(i)
    close(n)
    for k, (s, p, d, o, b) in enumerate(segs):
        e = segs[k + 1][0] if k + 1 < len(segs) else n
        assert all((b + tab[o + (x - s) % p] + d * ((x - s) // p)) & M == a[x] for x in range(s, e))
    return segs, tab
class Out:
    # Long terms are cut into definitions, and definitions are spread over files of about 90 kB.
    def __init__(s, c): s.c = c; s.files = [[]]; s.size = 0; s.k = 0
    def name(s, ty, text):
        if s.size + len(text) > 90000: s.files.append([]); s.size = 0
        s.k += 1; nm = "p%d" % s.k; s.files[-1].append("def %s : %s := %s" % (nm, ty, text)); s.size += len(text) + 30
        return nm
    def cut(s, ty, text): return s.name(ty, text) if len(text) > 6000 else text
def nt(o, leaves):
    def go(l):
        if len(l) <= 1: return "(.l %s)" % hex(l[0] if l else 0)
        return o.cut("NT", "(.n %s %s)" % (go(l[0::2]), go(l[1::2])))
    return go(leaves)
def stree(o, segs):
    def go(l):
        if len(l) == 1: return "(.s %d %d %d %d %d)" % l[0]
        h = len(l) // 2
        return o.cut("ST", "(.n %d %s %s)" % (l[h][0], go(l[:h]), go(l[h:])))
    return go(segs)
def pack(xs, w):
    r = 0
    for x in reversed(xs): r = r << w | x
    return r
def write(o, out, stem, ns, first, what):
    total = 0
    for k, f in enumerate(o.files):
        nm = stem + ("" if k + 1 == len(o.files) else "x%d" % k)
        head = first if k == 0 else "%sx%d" % (stem, k - 1)
        t = "import %s\n\n/-! %s, written by data.py. -/\n\nnamespace Aggregate.Iop.Fidelity.Kernel.%s\n\n" % (head, what, ns) + "\n".join(f) + "\n\nend Aggregate.Iop.Fidelity.Kernel.%s\n" % ns
        open("%s/%s.lean" % (out, nm), "w").write(t); total += len(t.encode())
    print(stem, "files", len(o.files), "bytes", total)
def main():
    out = sys.argv[1]; vid = {1: 0}; rid = {(): 0}; tid = {}
    for job in sys.argv[2:]:
        c, lst, rec = job.split(":"); c = int(c); st, dims, vals, tpls, terms = read(open(lst, "rb").read()); lay, pl = load(rec, c)
        mu, lu, nn, nb, na, mi, sl, cut = lay; o = Out(c); deep = mi - 3; seen = {}
        val = lambda v: vid.setdefault(pack(vals[v], 64), len(vid))
        def tpl(k):
            if k not in seen:
                rb, es = tpls[k]; by = collections.OrderedDict(); assert rb == 5 and es == sorted(es)
                for p, v in es: by.setdefault(p >> 6, []).append(p & 63 | val(v) << 6)
                seen[k] = tid.setdefault(tuple(key | rid.setdefault(tuple(r), len(rid)) << 8 for key, r in by.items()), len(tid))
            return seen[k]
        node = collections.defaultdict(list)
        for t in terms:
            if t[0] != (c in WRAP): continue
            a, b = t[2], t[2] + t[3] * (t[6] - 1); s = max(3, (a ^ b).bit_length())
            t = (tpl(t[1]),) + t[2:7] + (val(t[7]),); assert max(t) < 65536; node[s, a >> s].append(t)
        live = set()
        for (s, b) in node:
            while s <= mi and (s, b) not in live: live.add((s, b)); s += 1; b >>= 1
        def tt(s, b):
            if (s, b) not in live: return ".e"
            l = node.get((s, b), []); n = pack([pack(t, 16) for t in l], 112) << 16 | len(l)
            return o.cut("TT", "(.n %s %s %s)" % (hex(n) if n else "0", tt(s - 1, 2 * b), tt(s - 1, 2 * b + 1)))
        T = tt(mi, 0); pc = []
        for nm, a, bits in zip(["wire", "unit", "and", "row", "group", "lin"], pl, [mu, mu - 6, mu - 3, mi + 5, mi, mi + 5]):
            segs, tab = segments(a, bits) if a else ([(0, 1, 0, 0, 0)], [0])
            pc.append("⟨%d, %d, %s, %s⟩" % (len(a), (1 << bits) - 1, o.name("ST", stree(o, segs)), o.name("NT", nt(o, [pack(tab[k:k + 16], 24) for k in range(0, len(tab), 16)]))))
        top = "def dat : Dat where\n  ly := ⟨%s⟩\n  deep := %d\n  terms := %s\n  tpls := MDict.tpls\n  rows := MDict.rows\n  vals := MDict.vals\n" % (", ".join(map(str, lay + st)), deep, T)
        top += "".join("  %s := %s\n" % x for x in zip(["wire", "unit", "and", "row", "group", "lin"], pc)) + "  st0 := %d\n  stn := %d" % ((1 << mu) - cut - (1 << sl), 1 << sl)
        o.files[-1].append(top); write(o, out, "KD%d" % c, "MD%d" % c, "KDict", "Data for the list of system %d" % c)
        whose, laid = "the bytes %d and %d" % (c, c + 2), "%s.lays.lookup %d = some dat.ly ∧ %s.lays.lookup %d = some dat.ly" % (names(c)[1], c, names(c)[1], c + 2)
        if c in JOIN + WRAP: whose, laid = "its size class", "dat.ly = %s.Size.lay %s" % (names(c)[1], size(c))
        if c in OUTER: whose, laid = "its byte", "(%s.outers.lookup %d).map (·.2.2) = some dat.ly" % (names(c)[1], c)
        open("%s/KD%dOk.lean" % (out, c), "w").write("import KD%d\nimport %s\n\n/-! The data of system %d pass their own test and have the layout of %s. -/\n\nnamespace Aggregate.Iop.Fidelity.Kernel.MD%d\n\ntheorem ok : dat.ok = true := by decide +kernel\n\ntheorem lay : %s := by decide +kernel\n\nend Aggregate.Iop.Fidelity.Kernel.MD%d\n" % (c, names(c)[0], c, whose, c, laid, c))
    assert len(rid) < 65536 and len(vid) < 16384 and len(tid) < 65536 and max(map(len, rid)) < 256 and max(map(len, tid)) < 256
    print("values", len(vid), "rows", len(rid), "templates", len(tid)); o = Out(0); pv = list(vid)
    x = nt(o, [pack(t, 24) << 8 | len(t) for t in tid]); o.files[-1].append("def tpls : NT := " + x)
    x = nt(o, [pack(r, 20) << 8 | len(r) for r in rid]); o.files[-1].append("def rows : NT := " + x)
    x = nt(o, [pack(pv[k:k + 4], 256) for k in range(0, len(pv), 4)]); o.files[-1].append("def vals : NT := " + x)
    write(o, out, "KDict", "MDict", "Aggregate.Kernel.Proof.RowsDefs", "Templates, rows and values of the lists")
if __name__ == "__main__": main()
