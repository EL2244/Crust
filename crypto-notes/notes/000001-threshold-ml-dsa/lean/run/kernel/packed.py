# packed.py OUT B:LIST:PACKED ... -- ROW:B:PREFIX:PACKED ...: writes the modules for the kernel's test that the packed lists of the crate decode to the plain lists.
# KB* read the plain list of system B, KU* follow the decoder on the packed file, KF5* and KF6* hold the prefix and the packed file of a row of the crate's
# table against the modules Disk*, and KPassed states the claim. ../../ties/test/aggregate-unpack-run.sh says what a reader trusts.
import sys
from data import read, Out, nt, pack
from tables import mul
from bytes import cuts, four
from unpack import decode, Coder
LINE = 2048  # bytes, as in dump.sh
U = "Refine.Aggregate.Proof.Unpack.Join"
def module(out, name, imports, ns, doc, body, opens="open Refine.Aggregate Refine.Aggregate.Unpack\n\n"):
    ns = "Aggregate.Iop.Fidelity.Kernel" + ns
    open("%s/%s.lean" % (out, name), "w").write("".join("import %s\n" % i for i in imports) + "\n/-! %s, written by packed.py. -/\n\n" % doc
        + "set_option Elab.async false\nset_option maxRecDepth 100000\nset_option linter.defProp false\n\n%snamespace %s\n\nnoncomputable section\n\n%s\n\nend\n\nend %s\n" % (opens, ns, "\n".join(body), ns))
def tables(out, stem, ns, first, o):
    # All files but the last hold trees of numbers alone.
    for k, f in enumerate(o.files[:-1]): module(out, "%sx%d" % (stem, k), ["%sx%d" % (stem, k - 1) if k else "Aggregate.Kernel.Proof.RowsDefs"], ns, "Tables", f, "")
    module(out, stem, first + ["%sx%d" % (stem, len(o.files) - 2)], ns, "Tables", o.files[-1])
holds = lambda name, test, value="true": "theorem %s : %s = %s := by decide +kernel" % (name, test, value)
def spread(out, stem, imports, ns, doc, pieces, cap, size=90000):
    # Pieces are pairs of a cost and a text. Gives the names of the modules that hold them.
    mods = []; cur = []; w = s = 0
    for cost, t in pieces + [(0, None)]:
        if cur and (t is None or w + cost > cap or s + len(t) > size): mods.append("%s%d" % (stem, len(mods))); module(out, mods[-1], imports, ns, doc, cur); cur = []; w = s = 0
        if t: cur.append(t); w += cost; s += len(t)
    return mods
def runs(n, cost, cap):
    # Cuts 0 to n into runs of about this cost.
    r = []; a = w = 0
    for i in range(n):
        w += cost(i)
        if w >= cap or i + 1 == n: r.append((a, i + 1, w)); a = i + 1; w = 0
    return r
def upto(name, test, n, cost, cap):
    rs = runs(n, cost, cap)
    return ([(w, holds("%s%d" % (name, a), "allK (%s) %d %d" % (test, b - a, a))) for a, b, w in rs],
        ["theorem %s_%d : Upto (%s) %d := %s.next _ %s%d (by decide +kernel)" % (name, b, test, b, "%s_%d" % (name, a) if a else "Upto.zero", name, a) for a, b, w in rs])
table = lambda o, b: o.name("NT", nt(o, [int.from_bytes(b[k:k + 32], "little") for k in range(0, len(b), 32)]))
def plain(out, c, b, L):
    st, dims, vals, tpls, terms = L; head, ev, ent, et, enm, em = cuts(b, len(dims)); ns = ".MB%d" % c; o = Out(0)
    chunk = lambda x, y: "(%d, 0x%s)" % (y - x, b[x:y].hex())
    top = "def aux : Aux := ⟨%s, %s, %d, %d, 0, [%s]⟩" % (o.name("NT", four(o, [pack(v, 64) for v in vals], 256)),
        o.name("NT", nt(o, [rb | len(es) << 16 | pack([p | v << 16 for p, v in es], 32) << 32 for rb, es in tpls])), len(vals), len(tpls), ", ".join("(%d, %d, %d)" % tuple(d) for d in dims))
    o.files.append([top]); tables(out, "KB%dT" % c, ns, [U], o); pieces = []; body = []
    for name, step, start, ends, cost, first in (("v", "valStep aux", head, ev, lambda i: 30, 1), ("p", "tplStep aux", ent, et, lambda i: 10 + 3 * len(tpls[i][1]), 0),
            ("m", "tmStep MU%d.T aux" % c, enm, em, lambda i: 60, 0)):
        ps = []
        for a, z, w in runs(len(ends), lambda i: cost(i) + 6 * (ends[i] - (ends[i - 1] if i else start)), 60000):
            cs = []; x = ends[a - 1] if a else start
            for e in ends[a:z]:
                if e - x >= 256 or e == ends[z - 1]: cs.append(chunk(x, e)); x = e
            ps.append("%s_%d" % (name, len(ps)))
            pieces.append((w, "def %s : List Chunk := [%s]\n" % (ps[-1], ", ".join(cs)) + holds("t" + ps[-1], "runK (%s) %d 0 %s %d 0" % (step, z + first, ps[-1], a + first))))
        body.append("def %s : List Chunk := %s" % (name, " ++ (".join(ps) + ")" * (len(ps) - 1)))
        body.append("def r%s := %s" % (name, "".join("Run.append (run_of t%s) (" % p for p in ps[:-1]) + "run_of t" + ps[-1] + ")" * (len(ps) - 1)))
    body += ["def src : Src := ⟨%s, v, %s, p, %s, [m]⟩" % (chunk(4, head), chunk(ev[-1], ent), chunk(et[-1], enm)), "def file : List UInt8 := src.bytes",
        holds("head", "headK MU%d.T aux src %d %d" % (c, st[0], st[1])),
        "def tabbed := read_tabs head rv rp ((List.append_nil m).symm ▸ rm : Run _ (m ++ []) _ _)"]
    module(out, "KB%d" % c, spread(out, "KB%dP" % c, ["KU%dT" % c], ns, "Chunks of the plain list", pieces, 400000), ns, "The plain list is read into the tables", body)
def far(q, near, fa, r0, off, i):
    rec = lambda l: "[%s]" % ", ".join("(%d, %d, %d)" % x for x in l)
    return "(%d, ⟨%s, %s, %d, %d⟩, %d)" % (q, rec(near), rec(fa), r0, off, i)
def one(out, c, b, packed):
    L = read(b); st, dims, vals, tpls, terms = L; R = decode(packed, mul); nums = R["s"].out; N = len(nums); ns = ".MU%d" % c; A = "MB%d.aux" % c
    first = {}; at = {"t": [], "b": []}
    for n, i in R["s"].marks: first.setdefault(n, i); at.get(n, []).append(i)
    at["t"].append(first["set"]); at["b"].append(N); K = first["coef"]; M = len(terms); nT = len(tpls)
    place = {t[:7] + vals[t[7]]: p for p, t in enumerate(terms)}; order = [place[k] for k in R["keys"]]; back = [0] * M
    for q, p in enumerate(order): back[p] = q
    o = Out(0); word = [ch | x << 6 for ch, x, _ in nums]; by = lambda xs, w: nt(o, [pack(xs[k:k + 16], w) for k in range(0, len(xs), 16)])
    names = dict(bytes=table(o, packed), big=o.name("NT", nt(o, word[:K])), small=o.name("NT", by([0] * K + word[K:], 32)), kv=o.name("NT", nt(o, R["kv"])),
        co=o.name("NT", nt(o, [pack(x, 64) for x in R["coefs"]])), pat=o.name("NT", nt(o, [len(p) | pack([k | pack(e, 64) << 16 for k, e in p], 272) << 8 for p in R["pats"]])),
        rows=o.name("NT", nt(o, [len(r) | pack([pack(x, 16) for x in r], 48) << 8 for _, r in R["T"]])), term=o.name("NT", four(o, [pack(t, 16) for t in terms], 128)),
        ord=o.name("NT", by(order, 24)), back=o.name("NT", by(back, 24)))
    off = len(packed) - len(R["s"].body)
    o.files.append(["def T : Tabs where\n  num i := cond (Nat.blt i %d) (getK %s i) (wordOf %s i)\n  N := %d\n  kv := getK %s\n  nK := %d\n  co := getK %s\n  nC := %d\n"
        "  pat k := lit (getK %s k) fun n => patAt (n %% 256) (n >>> 8)\n  nP := %d\n  rows k := lit (getK %s k) fun n => rowsAt (n %% 256) (n >>> 8)\n  sets := %s\n"
        "  term := fourK 128 %s\n  M := %d\n  ord := tabK %s\n  back := tabK %s" % (K, names["big"], names["small"], N, names["kv"], len(R["kv"]), names["co"], len(R["coefs"]),
        names["pat"], len(R["pats"]), names["rows"], R["sets"], names["term"], M, names["ord"], names["back"]),
        "def byte : Nat → Nat := byteOf " + names["bytes"], "def g (i : Nat) : Nat := byteAt byte %d (Nat.add %d i)" % (len(packed), off),
        "def s : Packed.Dec.Cd := Packed.Dec.coded (tab byte %d)" % len(packed)])
    tables(out, "KU%dT" % c, ns, ["KB%dT" % c], o); plain(out, c, b, L)
    # The coder, with its state at each cut. States share the tables that have not changed.
    s = Coder(packed); o = Out(0); o.k = 10 ** 6; seen = {}; cut = runs(N, lambda i: nums[i][2], 4000); states = {}
    def tree(l):
        if l not in seen: seen[l] = o.name("NT", ".l " + hex(l[0]) if len(l) == 1 else ".n %s %s" % (tree(l[0::2]), tree(l[1::2])))
        return seen[l]
    state = lambda: "⟨%d, %d, %d, %s⟩" % (s.pos, s.offset, s.width, tree(tuple(pack(s.probs[256 * k:256 * k + 256] or [1024] * 256, 16) for k in range(128))))
    code = s.offset; states[0] = "⟨5, %d, 4294967295, flat even 7⟩" % code
    for a, z, w in cut:
        for i in range(a, z): s.v(nums[i][0])
        states[z] = state()
    o.files.append([]); tables(out, "KU%dS" % c, ns, ["KU%dT" % c], o)
    feed = lambda a, z, g="g", num="T.num": "loopK (feedK %s %s) %d %d %s (eqKs %s)" % (g, num, z - a, a, states[a], states[z])
    mods = spread(out, "KU%dC" % c, ["KU%dS" % c], ns, "Reads of the range decoder", [(w, holds("c%d" % a, feed(a, z))) for a, z, w in cut], 20000)
    module(out, "KU%dG" % c, mods, ns, "The reads return the values of the table", ["theorem f0 : Fed g T.num s 0 %s := Fed.start (by decide +kernel)" % states[0]]
        + ["theorem f%d : Fed g T.num s %d %s := f%d.next _ c%d" % (z, z, states[z], a, a) for a, z, w in cut] + ["theorem good : Unpack.Good T.num s T.N := f%d.good" % N])
    # The parts of the list.
    i1, i2, i3, i4, i6, i7 = (first[n] for n in ("k", "coef", "pat", "tpl", "set", "term")); fars = [far(*x, i) for x, i in zip(R["states"] + [R["last"]], at["b"])]
    count = lambda item, ch, n, i, j, T="T": "countK %s (%s %s) %d %s.%s %d %d" % (T, item, T, ch, T, n, i, j)
    pieces = [(5000, holds("h1", "startK' T %s %d %d %d" % (A, st[0], st[1], i1))), (20000, holds("h2", count("kvK", 3, "nK", i1, i2))), (20000, holds("h3", count("coefK", 3, "nC", i2, i3))),
        (100000, holds("h4", count("patK", 3, "nP", i3, i4))), (1, holds("h5", "rdK T 3 %d (fun x j => Nat.beq x %s.T && Nat.beq j %d)" % (i4, A, i4 + 1))),
        (1000, holds("h7", count("setK'", 18, "sets.length", i6, i7)))]
    ts = runs(nT, lambda k: 3 * (at["t"][k + 1] - at["t"][k]) + 4 * len(R["T"][k][1]), 20000); bs = runs(nT, lambda k: 4 * (at["b"][k + 1] - at["b"][k]), 20000)
    tpl = lambda a, z, T="T": "loopK (templateK %s %s) %d %d %d (Nat.beq %d)" % (T, A, z - a, a, at["t"][a], at["t"][z])
    blk = lambda a, z, T="T": "loopK (blocksK %s %s) %d %d %s (eqFar %s)" % (T, A, z - a, a, fars[a], fars[z])
    pieces += [(w, holds("t%d" % a, tpl(a, z))) for a, z, w in ts] + [(w, holds("b%d" % a, blk(a, z))) for a, z, w in bs]
    body = ["theorem t_0 : Templates T %s s %d 0 %d := Templates.zero" % (A, i4 + 1, i4 + 1)] + ["theorem t_%d : Templates T %s s %d %d %d := t_%d.next good _ t%d" % (z, A, i4 + 1, z, at["t"][z], a, a) for a, z, w in ts]
    body += ["theorem b_0 : Blocks T %s s %d 0 %s := Blocks.zero" % (A, i7, fars[0])] + ["theorem b_%d : Blocks T %s s %d %d %s := b_%d.next good _ b%d" % (z, A, i7, z, fars[z], a, a) for a, z, w in bs]
    for name, test, n, cost in (("e", "builtK T " + A, nT, lambda k: 5 + 5 * len(tpls[k][1])), ("o", "orderK T", M, lambda q: 5), ("u", "sortedK T " + A, M - 1, lambda p: 8)):
        p, j = upto(name, test, n, cost, 20000); pieces += p; body += j
    body.append("theorem decodes : Packed.Dec.decodeFrom s = Unpack.listOf T %s %d %d :=\n  decode_eq good h1 rfl h2 h3 h4 h5 t_%d h7 b_%d e_%d MB%d.tabbed.2 o_%d u_%d" % (A, st[0], st[1], nT, nT, nT, c, M, M - 1))
    module(out, "KU%d" % c, spread(out, "KU%dR" % c, ["KU%dT" % c], ns, "Parts of the list", pieces, 200000) + ["KU%dG" % c, "KB%d" % c], ns, "The packed list decodes to the plain list", body)
    # Faults: a byte of the file, a value and a channel of a read, an entry of each table, and an order that names a term twice.
    turn = lambda f, i, x=1: "(fun i => if i = %d then %s i ^^^ %d else %s i)" % (i, f, x, f); with_ = lambda f, v: "{ T with %s := %s }" % (f, v)
    a, z, _ = cut[1]; derived = next(k for k in range(nT) if nums[at["t"][k]][1] % 2); k = next(k for k in range(1, nT) if len(tpls[k][1]) > 1)
    pos = int(states[a][1:].split(",")[0])
    faults = [feed(a, z, g=turn("g", pos + 9)), feed(a, z, num=turn("T.num", a + 5, 64)), feed(a, z, num=turn("T.num", a + 5)),
        count("kvK", 3, "nK", i1, i2, with_("kv", turn("T.kv", 3))), count("coefK", 3, "nC", i2, i3, with_("co", turn("T.co", 3, 1 << 200))),
        count("patK", 3, "nP", i3, i4, with_("pat", "fun k => if k = 0 then (T.pat k).tail else T.pat k")),
        count("setK'", 18, "sets.length", i6, i7, with_("sets", "T.sets.reverse")),
        tpl(0, 1, with_("rows", "fun k => (T.rows k).tail")), tpl(derived, derived + 1, with_("rows", "fun k => if k = %d then (T.rows k).reverse else T.rows k" % derived)),
        tpl(derived, derived + 1, with_("rows", "fun k => if k = %d then T.rows k else [0, 0, 0] :: T.rows k" % derived)),
        blk(0, 2, with_("term", turn("T.term", order[0], 1 << 40))), blk(0, 2, with_("ord", turn("T.ord", 0))), blk(0, 2, with_("co", "fun _ => 2")) if R["keys"][0][7:] != (1, 0, 0, 0) else blk(0, 2, with_("sets", "[]")),
        "builtK %s %s %d" % (with_("pat", "fun k => (T.pat k).map fun e => (e.1, e.2 ^^^ 1)"), A, k), "builtK %s %s %d" % (with_("rows", "fun k => T.rows k ++ T.rows k"), A, k),
        "allK (orderK %s) 4 0" % with_("ord", "fun q => T.ord (q / 2)"), "allK (sortedK %s %s) 4 0" % (with_("term", "fun p => T.term (9 - p)"), A)]
    module(out, "KU%dCtl" % c, ["KU%dS" % c], ns, "Faults that the kernel refuses", [holds("fault%d" % j, t, "false") for j, t in enumerate(faults)])
    return st, len(packed)
def row(out, i, b, prefix, c, st, n):
    ns = ".MF%d" % (600 + i); lines = -(-n // LINE); p, j = upto("l", "byteRowK MU%d.byte (Disk.dump.trw %d) %d %d" % (c, 600 + i, LINE, n), lines, lambda a: 1, 6)
    module(out, "KF%dL" % (600 + i), ["Disk", "KU%dT" % c], ns, "The packed file of row %d holds the bytes of the table" % i, [t for _, t in p] + j
        + ["def list := list_tab l_%d (by decide +kernel)" % lines])
    o = Out(0); t = table(o, prefix); ns = ".MF%d" % (500 + i); lines = -(-len(prefix) // LINE)
    p, j = upto("l", "byteRowK (byteOf %s) (Disk.dump.trw %d) %d %d" % (t, 500 + i, LINE, len(prefix)), lines, lambda a: 1, 6)
    test = lambda f, n=len(prefix), b=b: "Packed.prefixTest %d ((List.range %d).map fun i => UInt8.ofNat (%s i))" % (b, n, f)
    module(out, "KF%dL" % (500 + i), ["Disk", U], ns, "The prefix of row %d passes" % i, o.files[0] + [x for _, x in p] + j + [holds("head", test("byteOf " + t)),
        "theorem passes : Packed.prefixTest %d (Disk.dump.list %d) = true := list_tab l_%d (by decide +kernel) ▸ head" % (b, 500 + i, lines)]
        + [holds("fault%d" % k, test("(fun i => if i = %d then byteOf %s i ^^^ 1 else byteOf %s i)" % (k, t, t)), "false") for k in (0, 152, 240)]
        + [holds("short", test("byteOf " + t, 200), "false"), holds("other", test("byteOf " + t, b=b ^ 2), "false")])
    return "packed_of MF%d.passes (bytes_tab MF%d.list (byteOf_lt _)) MU%d.decodes (MF%d.list ▸ MB%d.tabbed.1)" % (500 + i, 600 + i, c, c, c)
if __name__ == "__main__":
    out = sys.argv[1]; k = sys.argv.index("--"); made = {}; proofs = []; imports = ["Refine.Aggregate.Proof.Unpack.Files"]
    for x in sys.argv[2:k]:
        c, lst, packed = x.split(":"); made[int(c)] = one(out, int(c), open(lst, "rb").read(), open(packed, "rb").read()); imports += ["KU" + c, "KF%sL" % c]
    for x in sys.argv[k + 1:]:
        i, b, prefix = x.split(":"); i, b = int(i), int(b); proofs.append(row(out, i, b, open(prefix, "rb").read(), b - b % 4, *made[b - b % 4])); imports += ["KF%dL" % (500 + i), "KF%dL" % (600 + i)]
    module(out, "KPassed", imports, "", "The test passes on the twelve systems", ["theorem dumped : Packed.Dumped Disk.dump := dumped_of fun x hx => by",
        "  simp only [Packed.pinned, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hx", "  rcases hx with " + " | ".join(["rfl"] * len(proofs)),
        "  exacts [%s]" % ",\n    ".join(proofs)])
