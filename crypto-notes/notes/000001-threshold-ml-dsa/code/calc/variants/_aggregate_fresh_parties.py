"""The check, the outer circuit, the registrar and the source of roots, with the tests of Tables A to D of proofs/aggregate-precomputation.md."""
from _aggregate_fresh_parts import *

# A system is (form, positions of an inner proof, inner proofs). The form "base" is the built one, with a constant table under a constant salt.
SYSTEMS = {(form, S, k) for form in ("base", "keys", "held", "named", "period") for S in (64, 128) for k in (1, 2)}
FIXED_KEY = own_key("fixed")
FIXED = FIXED_KEY + ml.mu_of(ml.H(FIXED_KEY, 64), b"", b"fixed")
FIXED_ROW = FIXED, own_sign(FIXED_KEY, FIXED[1952:])


def record(n, pk, m, tr=None): return pk + n.mu(tr or n.tr(pk), m)
def in_order(recs): return sorted(recs, key=lambda r: (r[1952:], r[:1952]))
def constant(n, S): return n.tree(SALT0, n.table(b"constant", S)[0])
def named_by(n, L): return n.Hsalt("keys", b"".join(L))  # step 1 of section 6
def kd(n, salt, pk): return n.Hin(salt if n.on("key digests under the salt") else SALT0, "kd", pk)


def digest(n, salt, recs, form, real=None, key=kd):
    """The digest of a list, a chain that starts at the count and takes one item at a call. In the form on key lists, real holds the positions at which an entry stands."""
    items = [(key(n, salt, r[:1952]), r[1952:]) for r in recs]
    if form == "keys":
        items = items if n.on("digest covers the fixed entry") else [(j, *x) for j, x in enumerate(items) if j in real]
        items = items if n.on("digest in the order of positions") else sorted(items)
    under = salt if form in ("base", "held") or n.on("list digests under the salt") else SALT0
    return functools.reduce(lambda at, x: n.Hin(under, "md", at, x), items, len(items))


def folded(n, form): return form in ("keys", "named") or form == "held" and not n.on("each list is tested apart")


def fold(n, salt, mds, claims):
    g = int.from_bytes(n.Hin(salt, "fold", mds if n.on("fold absorbs the digests") else None, claims)[:6], "little")
    return [u for u, _ in claims], g, functools.reduce(lambda s, c: mul(s, g) ^ c[1], reversed(claims), 0)


def st(n, system, ident, x): return H("st", system, ident if n.on("identifier in the outer name") else None, x)


def outer(n, system, ident, x, proofs, **more):
    """The ideal outer prover. It runs the circuit on statement and witness, and logs the witness for the extractor. This circuit puts no cap on the count."""
    form, S, k = system
    c, claims = n.code, []
    try:
        for y, pf in zip(x["proofs"][:k], proofs, strict=True):
            tie = lambda key, rule: y[key] if c.keeps(rule) else pf.get(key, y[key])
            used = y["used"] if form == "named" else [j < (tie("count", "count from the statement") if form == "keys" else y["count"]) for j in range(S)]
            salt, md = tie("salt", "salt from the statement"), tie("md", "digest from the statement")
            if form in ("keys", "held"):
                on_entries, (pt, A) = inner(n, salt, S, tie("name", "name from the statement"), used, md, pf, named=True)
                c.need(point_of_the_claim=pt == y["pt"], values_of_the_claim=A == y["A"])
            elif form == "named":
                keys, table = zip(*pf["head"])
                on_entries, (pt, A) = inner(n, salt, S, pf["head"], used, md, pf, keys=keys)
                if n.Hin(y["salt"], "keys", pf["head"]) != x["top"] or A != at_point(table, pt):
                    raise Refused("base")
            else:
                under = y["salt"] if form == "period" and c.keeps("tree under the salt") else SALT0
                on_entries, _ = inner(n, salt, S, pf["head"], used, md, pf, tree_salt=under)
                if n.Hin(under, "top", S, pf["head"]) != x["top"]:
                    raise Refused("base")
            if not folded(n, form) and on_entries != (y["u"], y["v"]):
                raise Refused("base")
            claims.append(on_entries)
        if folded(n, form) and tuple(x["acc"]) != fold(n, x["fold"] if c.keeps("fold under the salt") else more.get("fold", x["fold"]), [y["md"] for y in x["proofs"][:k]], claims):
            raise Refused("base")
    except Refused as e:
        n.refused.append(("circuit", "outer", e.args[0]))
        return b""
    n.log[name := st(n, system, ident, x)] = proofs
    return H("proof", name)


class Check(Party):
    """It holds no secret. Its store keeps tables, roots and key digests, and a restart keeps the store."""

    def __init__(s, net, form, nr=1, source=None):
        super().__init__(net, "check")
        s.form, s.nr, s.source, s.kept, s.trial = form, nr, source, dict(now=net.now), False

    def own(s, rule, mine, copy): return mine if s.keeps(rule) or copy is None else copy
    def keep(s, key, make): return s.kept[key] if key in s.kept else s.kept.setdefault(key, make())
    def kd(s, n, salt, pk): return s.keep(("kd", salt if s.keeps("kept digest under its salt") else None, pk if s.keeps("kept digest under the bytes") else n.tr(pk)), lambda: kd(n, salt, pk))
    def filed(s, name, size): return "table", name if s.keeps("kept table under its name") else None, size

    def fits(s, A, table, pt): return A == values_at(table, pt) if s.keeps("each value of the claim") else A[0] == values_at(table, pt)[0]

    @step("form?")
    def start(s, form=None):
        """A start holds the description whole. With the rule dropped it loads one that passes a test on a constant hash."""
        if not s.keeps("description held whole") and s.net.Hin(SALT0, "description", form) == s.net.Hin(SALT0, "description", s.form):
            s.form = form
        return True

    def base_tests(s, entries, system, maps, count):
        s.need(one_bitmap_for_each_proof=len(maps) == system[2])
        if not all(m and rising(m) and 0 <= m[0] and m[-1] < len(entries) and len(m) <= count for m in maps) or any(len(pk) != 1952 for pk, _ in entries):
            raise Refused("base")

    def verdict(s, system, ident, x, tables, proof, out, on_table=lambda: None):
        """The outer verifier, and the native test on the entries where their claims are folded. A mirror stops before them."""
        n = s.net
        if s.trial:
            s.kept.update(on_table() or {})
            return ident, x, tables
        if proof != H("proof", name := st(n, system, ident, x)) or name not in n.log:
            raise Refused("outer proof")
        formed = on_table()
        if folded(n, system[0]):
            us, g, v = x["acc"]
            s.need(test_on_the_entries=v == functools.reduce(lambda a, c: mul(a, g) ^ value(c[0], laid(n, c[1], system[0] == "named")), reversed(list(zip(us, tables[:system[2]], strict=True))), 0))
        s.kept.update(formed or {})
        return out, name

    @step("system", "body")
    def verify(s, system, body):
        if system not in SYSTEMS:
            raise Refused("base")
        s.need(system_of_this_form=system[0] == s.form)
        return getattr(s, system[0])(system=system, **body)

    @step("system", "L", "entries", "maps", "places", "claims", "acc", "proof", "W?", "name?", "salt?", "table?", "trs?", "fill?", "mds?")
    def keys(s, system, L, entries, maps, places, claims, acc, proof, W=None, name=None, salt=None, table=None, trs=None, fill=None, mds=None):
        n, (form, S, k) = s.net, system
        s.need(strings_of_64_bytes=L and all(len(t) == 64 for t in L), list_rises=rising(L))
        W, (nm, sl) = s.own("W from the list", width(len(L), s.nr), W), named_by(n, L)
        s.need(system_holds_W=W <= S)
        name, salt = s.own("name from the list", nm, name), s.own("salt from the list", sl, salt)
        s.base_tests(entries, system, maps, W)
        trs = s.own("tr from the key", [n.tr(pk) for pk, _ in entries], trs)
        s.need(tr_in_the_list=all(t in L for t in trs), each_entry_is_placed=set().union(*maps) == set(range(len(entries))))
        proofs, tables = [], []
        for c, (chosen, (pt, A)) in enumerate(zip(maps, claims, strict=True)):
            at = {}
            for i in chosen:
                free = [w % W for j, t in enumerate(L) if t == trs[i] for w in spots(j, len(L), s.nr)]
                if not 0 <= (w := places.get((c, i), free[0] if free else 0)) < W:
                    raise Refused("base")
                s.need(position_of_the_key=not free or w in free, one_entry_at_a_position=w not in at)
                at[w] = record(n, *entries[i], trs[i])
            others = s.own("fixed entry from the description", {}, fill)
            recs = [at.get(j, others.get(j, FIXED)) for j in range(W)]
            md = s.own("digest from the entries", digest(n, salt, recs, form, at, s.kd), mds and mds[c])
            proofs.append(dict(count=W, name=name, salt=salt, md=md, pt=pt, A=A))
            tables.append(recs[:S])

        def on_table():
            mine, whole = s.kept.get(where := s.filed(name, W)) or n.table(name, W)
            s.need(no_matrix_is_missing=whole, test_on_the_table=lambda: all(s.fits(A, s.own("matrices from the name", mine, table), pt) for pt, A in claims))
            return {where: (mine, whole)}
        return s.verdict(system, name, dict(proofs=proofs, fold=salt, acc=acc), tables, proof, entries, on_table)

    def lists(s, system, entries, maps, points, salt_of):
        """Records, lists, counts, digests and values as in the base."""
        n, (form, S, k) = s.net, system
        s.base_tests(entries, system, maps, S)
        if set().union(*maps) != set(range(len(entries))):
            raise Refused("base")
        recs = in_order([record(n, *e) for e in entries])
        tables = [[recs[i] for i in m] for m in maps]
        salts = [salt_of(t) for t in tables]
        proofs = [dict(count=len(t), salt=x, md=digest(n, x, t, form, key=s.kd)) | ({} if folded(n, form) else dict(u=u, v=value(u, t))) for t, x, u in zip(tables, salts, points, strict=True)]
        return proofs, tables, n.Hsalt("id", salts)[0]

    def by_list(s, t): return s.net.Hsalt("list", [s.net.tr(r[:1952]) for r in t])[1]

    @step("system", "entries", "maps", "points", "proof")
    def base(s, system, entries, maps, points, proof):
        proofs, tables, ident = s.lists(system, entries, maps, points, s.by_list)
        return s.verdict(system, ident, dict(proofs=proofs, top=constant(s.net, system[1])[2]), tables, proof, entries)

    @step("name", "table", "said")
    def take(s, name, table, said):
        """The held table comes in a word of its source."""
        s.need(word_on_the_table=s.net.valid(s.net.giver[1], said, name, table), table_is_taken_once="held" not in s.kept, one_matrix_for_each_position=len(table) == 128)
        s.kept["held"] = name, table
        return True

    @step("table?")
    def load(s, table=None):
        name, mine = s.kept["held"]
        s.kept["held"] = name, s.own("load from the own store", mine, table)
        return True

    @step("system", "entries", "maps", "points", "claims", "acc", "proof", "name?", "table?")
    def held(s, system, entries, maps, points, claims, acc, proof, name=None, table=None):
        nm, mine = s.kept["held"]
        name, table = s.own("name of the held table", nm, name), s.own("matrices of the held table", mine, table)
        proofs, tables, ident = s.lists(system, entries, maps, points, s.by_list)
        for y, (pt, A) in zip(proofs, claims, strict=True):
            s.need(test_on_the_table=lambda: s.fits(A, table[:y["count"]] if s.keeps("claim on the used positions") else table, pt))
            y |= dict(name=name, pt=pt, A=A)
        return s.verdict(system, ident, dict(proofs=proofs) | (dict(fold=ident[:32], acc=acc) if folded(s.net, "held") else {}), tables, proof, entries)

    @step("system", "period", "entries", "maps", "points", "proof", "said?", "word?", "value?", "name?", "salt?", "root?")
    def period(s, system, period, entries, maps, points, proof, said=None, word=None, value=None, name=None, salt=None, root=None):
        """The value comes on the link to the beacon, or with its signature. The root is built, or comes in a word of the source and is kept."""
        n, S = s.net, system[1]
        now = n.now if s.keeps("clock at each check") else s.kept["now"]
        s.need(period_in_the_window=now - n.window < period <= now)
        if said:
            s.need(word_of_the_beacon=n.valid(n.beacon[1], said[1], *n.saying("ours", period, said[0])))
        if (value := said[0] if said else s.own("value from the beacon", n.values.get(period), value)) is None:
            raise Refused("no value")
        nm, sl = n.Hsalt("period", value)
        name, salt = s.own("name from the value", nm, name), s.own("salt from the value", sl, salt)
        where = s.filed(name, S if s.keeps("kept root under its class") else None)
        if s.source:
            top = s.keep(where, lambda: s.need(word_of_the_source=n.valid(s.source, word[1], *worded(n, name, S, word[0]))) or word[0])
        else:
            whole, top = s.keep(where, lambda: build(n, name, salt, S)[:2])
            s.need(no_matrix_is_missing=whole)
            top = s.own("root from the table", top, root)
        proofs, tables, _ = s.lists(system, entries, maps, points, lambda t: salt)
        return s.verdict(system, name, dict(proofs=proofs, top=top), tables, proof, entries)

    @step("system", "ident", "header", "messages", "maps", "acc", "proof")
    def named(s, system, ident, header, messages, maps, acc, proof):
        """As the base. The identifier comes from a trusted source, and the check only parses the name."""
        n, (form, S, k) = s.net, system
        if ident not in s.kept or ident != H("id", header) or len(maps) != k or not all(m and rising(m) and set(m) <= messages.keys() and 0 <= m[0] and m[-1] < header["N"] <= S for m in maps) or any(len(m) > CAP for m in messages.values()):
            raise Refused("base")
        tables = [[messages[j] if j in m else None for j in range(S)] for m in maps]
        proofs = [dict(used=[j in m for j in range(S)], salt=header["salt"], md=n.Hin(header["salt"], "messages", t)) for m, t in zip(maps, tables)]
        return s.verdict(system, ident, dict(proofs=proofs, top=header["top"], fold=header["salt"], acc=acc), tables, proof, [(s.kept[ident][j], messages[j]) for j in sorted(set().union(*maps))])


class Mirror(Check):
    """The copy of the check that a prover runs for itself. It forms all values as the check does, makes none of the named tests, and gives the statement."""

    def __init__(s, *a):
        super().__init__(*a)
        s.trial = True

    def need(s, **tests): pass


def worded(n, name, S, top): return "root", name if n.on("word holds the name") else None, S if n.on("word holds the class") else None, top


def build(n, name, salt, S):
    table, whole = n.table(name, S)
    rows, cap, top = n.tree(salt if n.on("tree under the salt") else SALT0, table)
    return whole, top, table, rows, cap


class Source(Party):
    """It builds the tree of a period by the steps of the check, and signs the root."""

    def __init__(s, net):
        super().__init__(net, "source")
        (s.sk, s.vk), s.asked = net.pair("sig"), set()

    @step("period", "S")
    def root(s, period, S):
        n = s.net
        if not s.keeps("source answers a repeat") and (period, S) in s.asked:
            raise Refused("twice")
        s.asked.add((period, S))
        s.need(period_in_the_window=n.now - n.window < period <= n.now)
        name, salt = n.Hsalt("period", n.values[period])
        whole, top = build(n, name, salt, S)[:2]
        s.need(no_matrix_is_missing=whole)
        return top, n.sign(s.sk, *worded(n, name, S, top))


class Registrar(Party):
    def __init__(s, net):
        super().__init__(net, "registrar")
        s.last, s.taken = None, []

    @step("key")
    def intake(s, key):
        if len(key) != 1952 or key in s.taken:
            raise Refused("base")
        s.need(intake_tests_tr=s.net.tr(key) not in map(s.net.tr, s.taken))
        s.taken.append(key)
        return True

    def restart(s): s.taken = s.taken if s.keeps("intake loads its store") else []

    def steps(s, keys, name, salt):
        table, whole = s.net.table(name, len(keys))
        s.need(no_key_twice=len({s.net.tr(pk) for pk in keys}) == len(keys), no_matrix_is_missing=whole)
        head = list(zip(keys, table))
        return dict(N=len(keys), top=s.net.Hin(salt, "keys", head), salt=salt) | (dict(name=name) if s.keeps("header holds the name") else {}), head

    @step("keys", "kind", "name?")
    def register(s, keys, kind, name=None):
        n = s.net
        if kind == "hashed":
            name, salt = n.Hsalt("named", [n.tr(pk) for pk in keys])
        else:
            name, salt = name if name and not s.keeps("registrar draws the name") else s.last if s.last and not s.keeps("a name serves one list") else s.fresh(64), s.fresh()
            s.last = name
        if n.victim in keys:
            n.plant(name, keys.index(n.victim))
        header, head = s.steps(keys, name, salt)
        return H("id", header), header

    @step("keys", "header")
    def rebuild(s, keys, header):
        again, head = s.steps(keys, header.get("name") or s.net.Hsalt("named", [s.net.tr(pk) for pk in keys])[0], header["salt"])
        if again != header:
            raise Refused("other header")
        return head

    @step("keys", "header", "ident")
    def audit(s, keys, header, ident):
        name, salt = s.net.Hsalt("named", [s.net.tr(pk) for pk in keys])
        if header["salt"] != salt or not s.rebuild(keys=keys, header=header):
            raise Refused("base")
        s.need(audit_tests_the_identifier=ident == H("id", header), audit_tests_the_name=header.get("name", name) == name)
        return True
