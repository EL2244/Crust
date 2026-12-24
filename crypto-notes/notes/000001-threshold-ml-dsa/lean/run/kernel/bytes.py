# bytes.py OUT LISTS DATA STACK [B...]: writes the modules KB* for the kernel's test that each file B.trw in LISTS is read and
# agrees with the data. The number of a join of trees names the file middleN.trw, which also holds the wrap. DATA holds the modules of data.py and STACK those of tables.py. The bytes stand in the modules as they
# are, and a wrong table fails its test in the kernel. ../aggregate-kernel.sh says what a reader trusts.
import sys, re, glob, collections
from data import read, Out, nt, pack, listed, size as sized, names as form, LAYS, MODULE, ANY, JOIN, OUTER
from tables import mul, CLASS
sys.setrecursionlimit(100000)
def defs(folder, stem):
    d = {}
    for f in glob.glob("%s/%s.lean" % (folder, stem)) + glob.glob("%s/%sx*.lean" % (folder, stem)):
        t = open(f).read()
        for m in re.finditer(r"^def (\w+) : (?:NT|TT) := (.*)$", t, re.M): d[m.group(1)] = m.group(2)
        m = re.search(r"^  terms := (.*)$", t, re.M)
        if m: d["terms"] = m.group(1)
    return d
def tree(d, name):
    tok = re.findall(r"[()]|[^\s()]+", d[name]); i = 0
    def go():
        nonlocal i
        x = tok[i]; i += 1
        if x == ".e": return None
        if x != "(": return int(x, 0) if x[0].isdigit() else tree(d, x)
        i += 1; r = []
        while tok[i] != ")": r.append(go())
        i += 1; return r[0] if len(r) == 1 else tuple(r)
    return go()
def get(t, i):
    while isinstance(t, tuple): t = t[i & 1]; i >>= 1
    return t
class Dat:
    def __init__(s, tpls, rows, vals, terms): s.tpls, s.rows, s.vals, s.terms, s.memo = tpls, rows, vals, terms, {}
    def val(s, i): return get(s.vals, i >> 2) >> 256 * (i & 3) & (1 << 256) - 1
    def ents(s, tp):
        if tp not in s.memo:
            n = get(s.tpls, tp); r = []
            for k in range(n & 255):
                f = n >> 8 + 24 * k; key, w = f & 255, get(s.rows, f >> 8 & 65535)
                r += [(64 * key + (w >> 8 + 20 * j & 63), s.val(w >> 14 + 20 * j & 16383)) for j in range(w & 255)]
            s.memo[tp] = tuple(r)
        return s.memo[tp]
    def all(s):
        r = []
        def go(t):
            if t is None: return
            w = t[0]; r.extend(w >> 16 + 112 * k & (1 << 112) - 1 for k in range(w & 65535)); go(t[1]); go(t[2])
        go(s.terms); return r
    def full(s, w):
        f = [w >> 16 * k & 65535 for k in range(7)]; return (*f[1:6], s.val(f[6]), s.ents(f[0]))
def expand(L, t, rows):
    st, dims, vals, tpls, terms = L; ty, tp, r0, sr, c0, sc, ln, k = t; rb, es = tpls[tp]
    if ty in rows: return [(r0, sr, c0, sc, ln, pack(vals[k], 64), tuple((p, pack(vals[v], 64)) for p, v in es))]
    if not 8 <= ty <= 13: return []
    b = [(p >> 12, p >> 6 & 63, p & 63, pack(mul(vals[k], vals[v]) if k else vals[v], 64)) for p, v in es]
    if ty != 10: return [((r0 << rb - 5) + h, sr << rb - 5, c0, sc, ln, 1, tuple((4096 * s + 64 * (r & 31) + c, e) for s, r, c, e in b if r >> 5 == h)) for h in range(1 << rb - 5)]
    xy = [(64 * (c0 + sc * i) + c, 4 * ((r0 + sr * i << rb) + r) + s, e) for i in range(ln) for s, r, c, e in b]
    return [(x >> 5, 0, y >> 6, 0, 1, 1, ((64 * (x & 31) + (y & 63), e),)) for x, y, e in xy]
def cuts(b, tables):
    # The offsets at which the parts of the file and their items end.
    i = 4
    def skip(n):
        nonlocal i
        x = 0
        for _ in range(n):
            x = s = 0
            while True:
                c = b[i]; i += 1; x |= (c & 127) << s; s += 7
                if c < 128: break
        return x
    V = skip(4 + 3 * tables); head = i; vals = []; tpls = []; terms = []
    for _ in range(V): skip(4); vals.append(i)
    T = skip(1); nt_ = i
    for _ in range(T): skip(2 * skip(2)); tpls.append(i)
    M = skip(1); nm = i
    for _ in range(M): skip(8); terms.append(i)
    return head, vals, nt_, tpls, nm, terms
def module(out, name, imports, ns, doc, body):
    t = "".join("import %s\n" % i for i in imports) + "\n/-! %s, written by bytes.py. -/\n\nset_option Elab.async false\nset_option maxRecDepth 100000\n\n" % doc
    t += "namespace Aggregate.Iop.Fidelity.Kernel.%s\n\n" % ns + "\n".join(body) + "\n\nend Aggregate.Iop.Fidelity.Kernel.%s\n" % ns
    open("%s/%s.lean" % (out, name), "w").write(t); return len(t.encode())
def tables(out, stem, ns, first, o):
    n = 0
    for k, f in enumerate(o.files): n += module(out, stem + ("" if k + 1 == len(o.files) else "x%d" % k), first if k == 0 else ["%sx%d" % (stem, k - 1)], ns, "Tables", f)
    return n
def four(o, xs, w): return nt(o, [pack(xs[k:k + 4], w) for k in range(0, len(xs), 4)])
def side(D, fs):
    at = collections.defaultdict(list); keys = D.all()
    for q, w in enumerate(keys): at[D.full(w)].append(q)
    order = [at[f].pop() for f in fs]; assert len(order) == len(keys); back = [0] * len(keys)
    for p, q in enumerate(order): back[q] = p
    return [keys[q] for q in order], back
def one(out, c, b, dats, shared, so, size=40000, budget=60000):
    L = read(b); st, dims, vals, tpls, terms = L; head, ev, ent, et, enm, em = cuts(b, len(dims)); ns = "MB%d" % c; n = CLASS.get(c)
    rows = [k for k in dats if k < 2]  # the tables that hold a circuit
    chunk = lambda x, y: "(%d, 0x%s)" % (y - x, b[x:y].hex())
    o = Out(0); tops = []; names = {}; count = collections.Counter(); total = 0
    tops.append("def aux : Aux := ⟨%s, %s, %d, %d, %d, [%s]⟩" % (o.name("NT", four(o, [pack(v, 64) for v in vals], 256)),
        o.name("NT", nt(o, [rb | len(es) << 16 | pack([p | v << 16 for p, v in es], 32) << 32 for rb, es in tpls])), len(vals), len(tpls),
        ([64 * t[4] + tpls[t[1]][1][0][0] % 64 for t in terms if t[0] == 14] + [0])[0], ", ".join("(%d, %d, %d)" % tuple(d) for d in dims)))
    ex = [expand(L, t, rows) for t in terms]
    for k in dats:
        fs = [f for t, e in zip(terms, ex) if t[0] == k for f in e]; D, text = dats[k]; order, back = side(D, fs); count[k] = len(fs)
        w, nm = (o, "side%d" % k) if k in rows else (so, None)
        if k not in rows:
            key = (text, tuple(order))
            if key in shared: names[k] = "MBS." + shared[key]; continue
            nm = shared[key] = "code%d" % len(shared)
        names[k] = nm if k in rows else "MBS." + nm
        t = "def %s : Side := ⟨%s, %s, %s, %d⟩" % (nm, text, w.name("NT", four(w, order, 112)), w.name("NT", nt(w, [pack(back[j:j + 16], 24) for j in range(0, len(back), 16)])), len(fs))
        (tops if k in rows else so.tops).append(t)
    tops.append("def sides (k : Nat) : Side :=\n  " + " else ".join("if k = %d then %s" % (k, names[k]) for k in dats) + " else { side0 with n := 0 }")
    first = ["Aggregate.Kernel.Proof.BytesDefs" if c in OUTER else "KBS", "KD%d" % c] + ["KD%d" % (c + 100), "Aggregate.Kernel.Proof.TreeBytes"] * (c in JOIN)
    o.files.append(tops); total += tables(out, "KB%dT" % c, ns, first, o)
    pieces = []; parts = collections.OrderedDict()
    ctl = []
    def part(name, step, start, ends, cost, state):
        # Controls on the first items: they pass, and a dropped item, a doubled item and a changed byte are refused.
        # The codes 1 to 7 and 15 have no control on a changed byte, but for code 1 where it holds a wrap.
        k = min(len(ends), 4)
        while k > 2 and ends[k - 1] - start > 200: k -= 1  # long items: fewer of them
        e = ends[k - 1]; run = "runK (%s) %d %d %%s %d %d" % (step, *state(k), *state(0))
        ctl.append("theorem %s_pass : %s = true := by decide +kernel" % (name, run % ("[%s]" % chunk(start, e))))
        ctl.append("theorem %s_drop : %s = false := by decide +kernel" % (name, run % ("[%s]" % (chunk(ends[0], e) if k > 1 else ""))))
        ctl.append("theorem %s_twice : %s = false := by decide +kernel" % (name, run % ("[%s, %s]" % (chunk(start, ends[0]), chunk(start, ends[k - 2] if k > 1 else e)))))
        if name not in "m1 m2 m3 m4 m5 m6 m7 m15".split()[len(rows) - 1:]:
            # The strides of a run of one pair move no entry of code 10, and code 14 is read for its column alone.
            field = [sum(x < 128 for x in b[start:j]) for j in range(start, e)]; one = lambda f: terms[state(0)[0] + f // 8][6] == 1
            at = [e - start - 1 - j for j, f in enumerate(field) if not (name == "m10" and f % 8 in (3, 5) and one(f) or name == "m14" and f % 8 not in (0, 4, 6))]
            # A longer chunk is tested in parts, so that each theorem stays within Lean's limit on steps.
            most = 152 if len(at) <= 152 else 60 if len(at) <= 200 else 8000 // len(at)
            for j in range(0, len(at), most):
                ctl.append("theorem %s_byte%s : %s.all (fun i => !%s) = true := by decide +kernel" % (name, j or "", at[j:j + most], run % ("[(%d, 0x%s ^^^ 1 <<< (8 * i))]" % (e - start, b[start:e].hex()))))
        # Items go into chunks of about 256 bytes, and chunks into pieces that one theorem tests.
        ps = []; cur = []; a = s0 = start; spent = 0; i0 = 0
        for i, e in enumerate(ends):
            spent += cost(i); last = i + 1 == len(ends)
            if e - a >= 256 or last: cur.append(chunk(a, e)); a = e
            if a == e and (e - s0 >= size // 4 or spent >= budget or last):
                nm = "%s_%d" % (name, len(ps)); ps.append(nm)
                pieces.append((spent, "def %s : List Chunk := [%s]\ntheorem t%s : runK (%s) %d %d %s %d %d = true := by decide +kernel" % (nm, ", ".join(cur), nm, step, *state(i + 1), nm, *state(i0))))
                cur = []; s0 = e; spent = 0; i0 = i + 1
        parts[name] = ps
    part("v", "valStep aux", head, ev, lambda i: 30, lambda i: (i + 1, 0))
    part("p", "tplStep aux", ent, et, lambda i: 10 + 3 * len(tpls[i][1]), lambda i: (i, 0))
    lo = 0; begins = {}
    for k in range(len(dims)):
        hi = lo + sum(t[0] == k for t in terms); assert all(t[0] == k for t in terms[lo:hi]); pos = [0]
        for e in ex[lo:hi]: pos.append(pos[-1] + len(e))
        begins[k] = (lo, em[lo - 1] if lo else enm)
        part("m%d" % k, "asZero (termStep aux (sides 1) 0)" if k == 1 in rows else "termStep aux (sides %d) %d" % (k, k), begins[k][1], em[lo:hi], lambda i: 20 + sum(30 + 2 * len(f[6]) for f in ex[lo + i]), lambda i: (lo + i, pos[i]))
        lo = hi
    mods = []; cur = []; s = w = 0
    for cost, t in pieces + [(0, None)]:
        if cur and (t is None or s + len(t) > 90000 or w + cost > 4 * budget):
            mods.append("KB%dP%d" % (c, len(mods))); total += module(out, mods[-1], ["KB%dT" % c], ns, "Chunks of the file of system %d, tested by the kernel" % c, cur); cur = []; s = w = 0
        if t: cur.append(t); s += len(t); w += cost
    body = []
    for name, ps in parts.items():
        body.append("def %s : List Chunk := %s" % (name, " ++ (".join(ps) + ")" * (len(ps) - 1)))
        body.append("def r%s := %s" % (name, "".join("Run.append (run_of t%s) (" % p for p in ps[:-1]) + "run_of t" + ps[-1] + ")" * (len(ps) - 1)))
    body.append("def src : Src := ⟨%s, v, %s, p, %s, [%s]⟩" % (chunk(4, head), chunk(ev[-1], ent), chunk(et[-1], enm), ", ".join("m%d" % k for k in range(len(dims)))))
    if c in JOIN + OUTER:
        test = "Src.headOk %%s aux MD%d.dat.ly %d %d" % (c, n, len(terms)) if c in JOIN else "Src.headOuter %%s aux MD%d.dat.ly %d" % (c, len(terms))
        body.append("theorem head : %s = true := by decide +kernel" % (test % "src"))
        body += ["theorem side%d_ok : side%d.ok = true := by decide +kernel" % (k, k) for k in rows]
        body.append("/-- The file of system %d. -/\ndef file : List UInt8 := src.bytes" % c)
        if c in JOIN:
            body.append("theorem agrees : AgreesMiddle MSD.data MD%d.dat MD%d.dat %s file :=\n  ⟨MD%d.lay, MD%d.lay, read_middle (S := src) (sd := sides) (s₀ := m0) (s₁ := m1) MD%d.lay MD%d.lay (MD%d.lay ▸ head) (by decide +kernel) rv rp rfl rm0 rm1\n    (%s) fun k hk => by\n    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk\n    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl\n    exacts [side0_ok, side1_ok, %s]⟩" % (
                c, c + 100, sized(c), c, c + 100, c, c + 100, c, "".join(".cons %d rm%d (" % (k + 1, k) for k in range(2, 16)) + ".nil" + ")" * 14, ", ".join(names[k] + "_ok" for k in range(8, 14))))
        else: body.append("theorem agrees : AgreesOuter MD%d.dat ⟨%s⟩ file :=\n  ⟨rfl, read_outer (S := src) (sd := sides) (s₀ := m0) (s₁ := m1) rfl head rv rp rfl rm0 rm1 side0_ok⟩" % (c, ", ".join(map(str, LAYS[c] + st))))
        total += module(out, "KB%d" % c, ["Aggregate.Kernel.Proof.TreeBytes"] + ["KBSOk", "KD%dOk" % (c + 100)] * (c in JOIN) + ["KD%dOk" % c] + mods, ns, "The file of system %d is read and agrees with the data" % c, body)
        ctl.append("theorem head_byte : (List.range %d).all (fun i => !%s) = true := by decide +kernel" % (head - 4, test % "{ src with head := (src.head.1, src.head.2 ^^^ 1 <<< (8 * i)) }"))
        for k in rows:
            for nm, t in (("short", "n := %d" % (count[k] - 1)), ("long", "n := %d" % (count[k] + 1)), ("same", "back := .l 0")) + (("other", "D := (sides %d).D" % (1 - k)), ("order", "ord := (sides %d).ord" % (1 - k))) * (c in JOIN):
                ctl.append("theorem side%d_%s : Side.ok { sides %d with %s } = false := by decide +kernel" % (k, nm, k, t))
        if c in JOIN:  # The first terms of each table meet the data of the other table, and the reader of the other table.
            for k, nm, step in ((0, "data", "termStep aux (sides 1) 0"), (1, "data", "asZero (termStep aux (sides 0) 0)"), (0, "reader", "asZero (termStep aux (sides 0) 0)"), (1, "reader", "termStep aux (sides 1) 0")):
                lo, at = begins[k]; ctl.append("theorem m%d_other_%s : runK (%s) %d 4 [%s] %d 0 = false := by decide +kernel" % (k, nm, step, lo + 4, chunk(at, em[lo + 3]), lo))
        module(out, "KB%dCtl" % c, ["KB%d" % c], ns, "Faults that the kernel refuses", ctl)
        return print("controls", len(ctl), "class", c, "pieces", len(pieces), "modules", len(mods) + len(o.files) + 1, "bytes", total)
    body.append("theorem head : src.headOk aux MD%d.dat.ly %d %d = true := by decide +kernel" % (c, n, len(terms)))
    body.append("theorem side0_ok : side0.ok = true := by decide +kernel")
    body.append("theorem tested : Tested src aux sides MD%d.dat.ly %d %d :=\n  ⟨head, rv, rp, %s, fun k hk => by\n    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk\n    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl\n    exacts [side0_ok, %s]⟩" % (
        c, n, len(terms), "".join(".cons %d rm%d (" % (k + 1, k) for k in range(16)) + ".nil" + ")" * 16, ", ".join(names[k] + "_ok" for k in range(8, 14))))
    body.append("/-- The file of system %d. -/\ndef file : List UInt8 := src.bytes" % c)
    body.append("theorem read_file : ∃ L, Tie.read file = some L ∧ MD%d.dat.agrees L = true ∧ stackAgrees (MSD.data.codes %d) MD%d.dat.ly %d L = true :=\n  read_agrees src aux sides %d %d tested" % (c, n, c, n, n, len(terms)))
    at = lambda b: "Agrees%s MSD.data MD%d.dat %d file" % ("Any" * (c in ANY), c, b) if c in MODULE + ANY else "AgreesAt ({0}.circuitOf {1}) ({0}.lays.lookup {1}) MSD.data MD{2}.dat file".format(form(c)[1], b, c)
    body.append("theorem agrees : %s ∧ %s :=\n  let ⟨L, h⟩ := read_file\n  ⟨⟨_, L, rfl, MD%d.lay.1, h⟩, ⟨_, L, rfl, MD%d.lay.2, h⟩⟩" % (at(c), at(c + 2), c, c))
    total += module(out, "KB%d" % c, ["Aggregate.Kernel.Proof.Bytes", "Aggregate.Kernel.Proof." + ("Join" if c in MODULE else "AnyTables" if c in ANY else "RingJoin"), "KBSOk", "KD%dOk" % c] + mods, ns, "The file of system %d is read and agrees with the data" % c, body)
    ctl.append("theorem head_byte : (List.range %d).all (fun i => !Src.headOk { src with head := (src.head.1, src.head.2 ^^^ 1 <<< (8 * i)) } aux MD%d.dat.ly %d %d) = true := by decide +kernel" % (head - 4, c, n, len(terms)))
    for nm, t in (("short", "n := %d" % (count[13] - 1)), ("long", "n := %d" % (count[13] + 1)), ("same", "back := .l 0"), ("other", "D := (sides 9).D"), ("order", "ord := (sides 9).ord")):
        ctl.append("theorem side_%s : Side.ok { sides 13 with %s } = false := by decide +kernel" % (nm, t))
    module(out, "KB%dCtl" % c, ["KB%d" % c], ns, "Faults that the kernel refuses", ctl)
    print("controls", len(ctl), "class", c, "pieces", len(pieces), "modules", len(mods) + len(o.files) + 1, "bytes", total)
def main():
    out, lists, data, stack = sys.argv[1:5]; dd = defs(data, "KDict"); sd = defs(stack, "KSD")
    dic = [tree(dd, x) for x in ("tpls", "rows", "vals")]; sic = [tree(sd, x) for x in ("tpls", "rows", "vals")]
    so = Out(0); so.tops = []; shared = collections.OrderedDict()
    for c in [int(x) for x in sys.argv[5:]] or MODULE:
        n = CLASS.get(c); dats = {k: (Dat(*dic, tree(defs(data, "KD%d" % x), "terms")), "MD%d.dat" % x) for k, x in enumerate([c] + [c + 100] * (c in JOIN))}
        for k in range(8, 14) if n else []:
            by = k in (10, 11, 12); dats[k] = (Dat(*sic, tree(sd, "s%d" % k + ("n%d" % n if by else ""))), "MSD.data.dat " + ("(MSD.data.s%d %d)" % (k, n) if by else "MSD.data.s%d" % k))
        one(out, c, listed(lists, c), dats, shared, so)
    so.files.append(so.tops); print("shared sides", len(shared), "bytes", tables(out, "KBS", "MBS", ["Aggregate.Kernel.Proof.BytesDefs", "KSD"], so))
    module(out, "KBSOk", ["KBS"], "MBS", "The orders of the codes 8 to 13", ["theorem %s_ok : %s.ok = true := by decide +kernel" % (s, s) for s in shared.values()])
if __name__ == "__main__": main()
