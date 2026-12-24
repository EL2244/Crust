"""A static form of the interpreter's closure, on a symbolic trace of the wallet and device of Appendix D.

Hashes run on whole inputs. Signatures, wallet proofs and the KEM are boxes. For each observer the program computes
what it can value, and compares that with the table of leaks in Appendix E."""
from itertools import combinations

NAMES, TABLE = {}, {}


class Term:
    def __init__(self, kind, parts): self.kind, self.parts = kind, parts


def term(kind, *parts): return TABLE.setdefault((kind, parts), Term(kind, parts))   # equal terms are one object
def secret(name): return term("secret", name)          # 256 random bits
def small(name): return term("small", name)            # a value that can be guessed: an amount, a threshold, a choice
def H(tag, *args): return term("hash", tag, *args)
def xor(*parts): return term("xor", *parts)
def box(key, *content): return term("box", key, *content)   # shows its content to whoever has the key
def com(tag, mask, *args): return H("com." + tag, H(tag, *args), mask)


def named(name, t):
    NAMES[t] = name
    return t


def pick(name, t):
    """A public value, such as an address or an entry, whose choice is hidden."""
    return H("pick", named(name, small(name)), t)


def closure(shown):
    """The least set of valued terms, where calls are closed by a greatest fixed point."""
    terms, known = list(TABLE.values()), {t for t in shown if isinstance(t, Term)}
    has = lambda t: not isinstance(t, Term) or t in known
    while True:
        closed = {t for t in terms if t.kind == "hash"}
        while True:
            strong = lambda p: not has(p) and (p.kind == "secret" or p in closed)
            weak = set()                                # solved from a sent word, up to a guess
            for t in known:
                if t.kind == "xor" and len(masks := [p for p in t.parts if strong(p)]) == 1:
                    weak |= set(masks)
            good = lambda t: not has(t) and t not in weak and (strong(t) or t.kind == "xor" and any(map(good, t.parts)))
            drop = {c for c in closed if not any(map(good, c.parts))}
            if not drop:
                break
            closed -= drop
        new = set()
        for t in terms:
            if t.kind in ("hash", "xor") and all(map(has, t.parts)):
                new.add(t)
            if t in known:
                if t.kind == "hash" and t not in closed:        # a named call opens, and its input leaks
                    new |= set(t.parts)
                if t.kind == "box" and has(t.parts[0]):
                    new |= set(t.parts)
                hidden = [p for p in t.parts if not has(p)]
                if t.kind == "xor" and (len(hidden) == 1 or not any(map(strong, hidden))):
                    new |= set(hidden)                          # solved, or no mask is left and the parts are read
        new = {t for t in new if not has(t)}
        if not new:
            return known, closed
        known |= new


class Account:
    def __init__(self, name, seeds, fault):
        key = lambda k, term: named(f"{name}.{k}", term)
        self.name, self.seeds, self.t = name, seeds, named(f"{name}: threshold", small(name + ".t"))
        self.cls = named(f"{name}: class", small(name + ".class"))
        path = secret(name + ".index") if len(seeds) > 1 else "index 0"
        self.kd = [H("kd", key(f"ask{i}", H("ask", s, path))) for i, s in enumerate(seeds)]
        self.salt = [key(f"salt{i}", H("uw", s, path)) for i, s in enumerate(seeds)]
        self.text = (path, self.t, self.cls, *self.kd, *self.salt, *(key(f"vb{i}", H("view", s, path)) for i, s in enumerate(seeds)))
        vs = key("vs", H("vs", *self.text))
        self.leaves = [H("leaf", kd) if fault == "no salt" else H("leaf", kd, u) for kd, u in zip(self.kd, self.salt)]
        for i, kd in enumerate(self.kd):
            named(f"{name}: member {i}", kd)
        self.leaves += [H("leaf", H("fill", vs, i)) for i in range(len(seeds), 4)]
        self.nodes = [H("node", *self.leaves[:2]), H("node", *self.leaves[2:])]
        self.polmask = key("polmask", H("pol", vs))
        self.pol = key("pol", com("pol", self.polmask, self.t, H("node", *self.nodes)))
        self.nk, self.vr = key("nk", H("nk", H("nk0", vs), self.pol)), key("vr", H("vr", vs))
        self.iv, self.chg, self.ovk = (key(k, H(k, self.vr)) for k in ("iv", "chg", "ovk"))
        if fault == "change under iv":
            self.chg = key("chg", H("chg", self.iv))
        self.ow = key("ow", com("ow", H("mask", self.nk), H("prime", self.nk), self.pol))
        self.dk, self.dt = key("dk", H("dk", self.iv, self.ow)), key("dt", H("dt", self.iv, self.ow))
        self.sd, self.hk = key("sd", H("sd", self.dt)), key("hk", H("hedge", seeds[0], H("acc", *self.text)))
        d = H("default", self.dk)
        self.bl = H("bl", H("bk", self.dk, d), self.ow)
        self.address = (self.pk(self.bl), d, H("sg", self.dt, d), H("ek", self.sd, d))

    def pk(self, bl): return com("pk", H("mask", bl), self.ow, H("prime", bl))


class Note:
    def __init__(self, owner, bl, pk, v, rho, rcm):
        self.keys, self.cm = (owner.nk, rcm, bl), com("cm", H("mask", rcm), v, rho, H("prime", rcm), pk)
        self.made, self.opening = [v, rho, rcm, pk], [v, rho, rcm, bl]

    def spend(self, label):
        entry = pick(label, H("entry", self.cm))
        self.nf = H("com.nf", entry, H("xof", xor(*(H("kn", H("prime", k), entry) for k in self.keys)), entry))
        self.spent = self.opening + [entry]
        return self


def output(label, home, payee, rho, nonce, j, fault, recorded=True):
    """Returns the note and the words on chain. payee None is an own output."""
    ad, v = H("ad", rho, nonce, j), named(label + ": value", small(label))
    if payee is None:
        k = H("note", home.chg, ad)
        owner, bl, wire = home, H("bl", k, home.ow), []
        pk = home.pk(bl)
    else:
        pk, d = (pick(label + ": payee", x) for x in payee.address[:2])
        adr, fs = H("adr", pk), "zero" if recorded else secret(label + ".fs")
        mu = H("seed", home.ovk, ad, adr, fs)
        k, owner, bl = H("note", mu, ad, d, pk), payee, payee.bl
        wire = [box(payee.sd, mu, d), xor(d, H("label", mu, ad))]
    note = Note(owner, bl, pk, v, rho, H("rcm", k, pk, v, rho))
    if payee is not None:
        wire += [xor(adr, H("out", home.ovk, ad, note.cm, fs)),
                 xor(named(label + ": memo", small(label + ".memo")), H("mem", k, ad, note.cm))]
    wire.append(xor(v, H("pad", note.cm) if fault == "public pad" else H("pad", k, note.cm)))
    return note, [note.cm] + wire


def trace(fault=None):
    NAMES.clear()
    TABLE.clear()
    seeds = {n: named(n + ".seed", secret(n + ".seed")) for n in ("A", "B", "C", "S0", "S1", "S2", "miner")}
    acc = {n: Account(n, [seeds[n]], fault) for n in ("A", "B", "C", "miner")}
    acc["S"] = Account("S", [seeds["S0"], seeds["S1"], seeds["S2"]], fault)
    chain, views, held = [], {}, {}
    for n in ("A", "C", "S", "S"):
        label = f"mint{len(chain)} to {n}"
        note, wire = output(label, acc["miner"], acc[n], H("mint", label), "mint", 0, fault, recorded=False)
        held.setdefault(n, []).append(note)
        chain.append(wire)

    def transaction(tx, cells):
        """cells: (payer, payee or None, recorded). Neighboring cells of one payer share a span."""
        fresh = {p: H("build", acc[p].hk, secret(f"{tx}.{p}.fresh")) for p, *_ in cells}
        session, body, links, openings = secret(tx + ".session"), [], [], []
        gates = [(named(f"{tx}: cap", small(tx + ".cap")), H("gate", H("gateseed", fresh[cells[0][0]], j))) for j in (1, 2)]
        links.append(H("fg", *(H("com.lk", a, s) for a, s in gates)))
        openings.append([x for g in gates for x in g])
        for i in range(1, len(cells)):
            inside = cells[i][0] == cells[i - 1][0]
            u = named(f"{tx}: sum {i}", small(f"{tx}.u{i}"))
            span = named(f"{tx}: span at {i}", small(f"{tx}.span{i}"))
            mask = H("link", acc[cells[i][0]].chg, H("rk", fresh[cells[i][0]], i)) if inside else H("link", session, i)
            links.append(H("com.lk", u, span, mask))
            openings.append([u, span, mask])
        witnesses = []
        for i, (p, payee, recorded) in enumerate(cells):
            a, rk = acc[p], H("rk", fresh[p], i)
            bl, rho, rcm = (H("dummy", k, a.chg, a.ow, rk) for k in ("bl", "rho", "rcm"))
            ins = [held[p].pop().spend(f"{tx} cell {i}: note spent"),
                   Note(a, bl, a.pk(bl), 0, rho, rcm).spend(f"{tx} cell {i}: input 1 is a dummy")]
            o0, w0 = output(f"{tx} cell {i} change of {p}", a, None, ins[0].nf, rk, 0, fault)
            o1, w1 = output(f"{tx} cell {i} to {payee or p}", a, payee and acc[payee], ins[1].nf, rk, 1, fault, recorded)
            body += [ins[0].nf, ins[1].nf, links[i], rk] + w0 + w1
            signers = range(2 if p == "S" else 1)       # we let the paths show every other leaf
            witnesses.append([a.pol, a.nk, a.polmask, a.t, a.cls, *a.leaves[1:]] + [a.kd[s] for s in signers]
                             + [a.salt[s] for s in signers]
                             + ins[0].spent + ins[1].spent + o0.made + o1.made + openings[i] + (openings[i + 1:] or [[]])[0])
            views[f"prover of {tx} cell {i}"] = witnesses[-1]
            views.setdefault(f"memory of {p} in {tx}", [fresh[p], a.vr, a.pol, a.nk, session]).extend(witnesses[-1])
        for i, w in enumerate(witnesses):
            body.append(box(H("proofseed", fresh[cells[i][0]], i, *w), *w))
        views[f"session of {tx}"] = [session]
        chain.append(body)

    transaction("tx1", [("A", "B", True)])
    transaction("tx2", [("S", "B", True), ("S", None, True), ("C", "A", False)])
    for n, a in acc.items():
        if n != "miner":
            views |= {f"{n} detection": [a.dt], f"{n} incoming": [a.ow, a.iv], f"{n} outgoing": [a.ovk],
                      f"{n} change": [a.chg, a.ow], f"{n} full viewing": [a.pol, a.nk, a.vr], f"{n} proving": [a.pol, a.nk],
                      f"{n} text": list(a.text)}
    views |= {f"{n} seed": [s] for n, s in seeds.items() if n != "miner"}
    public = [w for b in chain for w in b] + [x for a in acc.values() for x in a.address]
    return public, views, acc


BELOW = {"detection": "dt sd", "incoming": "ow iv dk dt sd", "outgoing": "ovk", "change": "chg ow", "proving": "pol nk ow",
         "full viewing": "pol nk ow vr iv chg ovk dk dt sd"}
BELOW["text"] = BELOW["full viewing"] + " vs polmask salt0 salt1 salt2 vb0 vb1 vb2"


def keys_allowed(views):
    """The chain of key levels, written out by hand."""
    out = set()
    for v in views:
        who, _, what = v.partition(" ")
        if what == "seed":
            out |= {f"{who}.seed"} | ({f"{who}.{k}" for k in (BELOW["text"] + " ask0 hk").split()} if len(who) == 1 else set())
            if len(who) == 2 and "S text" in views:
                out |= {f"S.ask{who[1]}"} | ({"S.hk"} if who == "S0" else set())
        elif what in BELOW:
            out |= {f"{who}.{k}" for k in BELOW[what].split()}
        elif who in ("prover", "memory"):
            a = v.split()[2] if who == "memory" else {"tx1 cell 0": "A", "tx2 cell 2": "C"}.get(v[10:], "S")
            out |= {f"{a}.{k}" for k in ("pol nk ow polmask salt0 salt1 " + BELOW["full viewing"] * (who == "memory")).split()}
    return out


def learned(shown):
    known, closed = closure(shown)
    names = {NAMES[t] for t in known if t in NAMES}
    return {n for n in names if ":" not in n}, {n for n in names if ":" in n}, known, closed


def report(fault):
    public, views, acc = trace(fault)
    keys, base, known, closed = learned(public)
    hidden = sum(t in closed or t.kind == "box" or (t.kind == "xor" and not known.issuperset(t.parts)) for t in set(public))
    print(f"{fault or 'The design'}: {len(TABLE)} terms. Of {len(set(public))} public words, {hidden} are digests of closed calls, masked or boxed")
    print("  chain and addresses alone: keys", sorted(keys), "data", sorted(base))
    groups, beyond = [(v,) for v in views] + list(combinations(views, 2)) * (fault is None), 0
    for group in groups:
        keys, data, *_ = learned(public + [x for v in group for x in views[v]])
        extra = keys - keys_allowed(group)
        beyond += bool(extra)
        if not fault and (len(group) == 1 or extra):
            print(f"  {' + '.join(group)}: {'; '.join(sorted(data - base)) or 'nothing more'}"
                  + (f" | keys beyond the list: {sorted(extra)}" if extra else ""))
    print(f"  observers with a key beyond the list: {beyond} of {len(groups)}")
    shared = acc["S"]                                   # members are sorted by kd, so these keys count as read
    print("  a cell's prover tells the third member's leaf from a filler:",
          shared.leaves[2] not in learned(public + shared.kd + views["prover of tx2 cell 0"])[3])


for fault in (None, "no salt", "public pad", "change under iv"):
    report(fault)
