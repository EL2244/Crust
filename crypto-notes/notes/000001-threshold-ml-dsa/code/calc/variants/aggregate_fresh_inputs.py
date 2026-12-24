"""Aggregates against precomputation, as messages to a check, with the tests of Tables A to D of proofs/aggregate-precomputation.md.

Run: python3 aggregate_fresh_inputs.py   (under a minute)

Each play is a move of a prover that may hold stored collisions of the fixed hashes. It must fail under all rules and work with the rule of its row dropped.
A play forges if the check returns a message that the victim never signed and for which no signature was made. It hides if the prover holds a signature,
as a forger of ML-DSA would, and the planted trapdoor decodes none. It stalls if an honest call is refused.
The rows follow Table E there. Two more rows play the strings of section 8 on kept key digests and on messages that collide in turn, and one the word of the source in Table B.

Real: signatures of ML-DSA-65 with their hashes tr and mu, and on registered lists the words of a message, which the circuit hashes as they stand. OpenSSL signs under
honest keys and tests in the judges of success. The toy's own code signs under keys with t1 = 0 and tests the slots of an inner proof.
Ideal: the outer proof with its extractor, the clock, the beacon, the source of identifiers, and the signatures of beacon and sources. Collisions are granted and not searched,
before the keys and on no value of a live period. A world plants its trapdoor only in matrices that nobody has read. A failed signature leaves one value in the merged test
of an inner proof. The verifier reads all own rows of a proof, one for each slot, against digests in the first message, so two slots with one digest stand for rows that open late.
Small: 64 or 128 positions, one or two inner proofs, a digest on bytes modulo 2^31 - 1 with five values in a matrix, and claims on records over GF(2^48), where 58 choices
are enough and one random sum stands for the fold.
"""
from _aggregate_fresh_moves import *


def check(text, ok):
    print("ok  " if ok else "FAILED", text, flush=True)
    check.bad += not ok


def start(n, form, now=5, **more):
    """The keys are made after all advice, and then the table or the value of the period is drawn."""
    n.now, s = now, more.pop("scene", None) or Scene(n, form, **more)
    n.victim or n.honest()
    s.hold() if form == "held" else n.show(now) if form == "period" else None
    return s, (n.victim, TEXT)


def call(s, entries, **more): return on_keys(s, entries, **more) if s.form == "keys" else on_lists(s, entries, **more)


def honest(form, S, k, nr=1, size=60, source=False, kind="hashed", said=False):
    def play(n):
        keys = [n.honest() for _ in range(5)]
        n.guess = in_order([record(n, pk, b"m0") for pk in keys]).index(record(n, n.victim, b"m0"))
        s, _ = start(n, form, nr=nr, source=source)
        entries = [s.sign(pk, b"m%d" % (i if form == "named" else 0)) for i, pk in enumerate(keys)]
        if form == "named":
            out = registered(s, keys, kind, dict(enumerate(m for _, m in entries)), S, [[0, 1, 2], [2, 3, 4]] if k == 2 else None)
        elif form == "keys":
            entries += [s.sign(keys[1], b"m1")] * (k - 1)
            L = list_of(n, sorted(n.tr(pk) for pk in keys), size, nr)
            while len({L.index(n.tr(pk)) % width(size, nr) for pk in keys}) < 5:
                L = list_of(n, sorted(n.tr(pk) for pk in keys), size, nr)
            out = on_keys(s, entries, S=S, L=L, maps=[[0, 1, 2, 3, 4], [5]][:k], places={(0, 1): spots(L.index(n.tr(keys[1])), size, nr)[-1]})
        else:
            word = dict(word=s.source.root(period=n.now, S=S)) if source else dict(said=n.said(n.now)) if said else {}
            out = on_lists(s, entries, S, [[0, 1, 2, 3, 4], [1, 3]][:k], copies=word)
        return bool(out) and sorted(out[0]) == sorted(entries) and (form == "base" or decoded(n, out, b"m0"))
    return play


def registered(s, keys, kind, messages, S=64, maps=None, registrar=None, rows=None, **ask):
    if not (made := (registrar or Registrar(s.n)).register(keys=keys, kind=kind, **ask)) or not (head := Registrar(s.n).rebuild(keys=keys, header=made[1])):
        return None
    s.check.kept[made[0]] = s.mirror.kept[made[0]] = keys
    maps = maps or [sorted(messages)]
    return s.submit(("named", S, len(maps)), dict(ident=made[0], header=made[1], messages=messages, maps=maps), head=head, rows=rows)


# Moves on a false value of the table: the victim's entry has no signature, and the prover fits the value after the rounds.
def true_value(body, proofs, tables, table): return dict(claims=[(p["pt"], values_at(table, p["pt"])) for p in proofs])


def other_point(body, proofs, tables, table):
    (r, As), phi = body["claims"][0], proofs[0]["phi"]
    f0, f1 = (at_point(table, (phi, r[:-1] + [z])) for z in (0, 1))
    r = r[:-1] + [(dot(phi, As) - f0) * pow(f1 - f0, -1, P) % P]
    proofs[0]["A"] = values_at(table, r)
    return dict(claims=[(r, proofs[0]["A"])])


def other_table(body, proofs, tables, table):
    r, As = body["claims"][0]
    shift = (As[-1] - values_at(table, r)[-1]) * pow(int(eq(r)[0]), -1, P)
    return dict(table=[table[0][:-1] + [(table[0][-1] + shift) % P]] + table[1:])


def fitted(form, after=None, **more):
    def play(n):
        s, e = start(n, form)
        return forged(n, s, call(s, [e], after=after, **more))
    return play


# Moves on the form on key lists.
def fixed_only(**more):
    def play(n):
        s, e = start(n, "keys")
        return forged(n, s, on_keys(s, [e], rows=s.fixed_rows, **more))
    return play


def left_out(n):
    s, e = start(n, "keys")
    return forged(n, s, on_keys(s, [s.sign(own_key(1), b"a"), e], maps=[[0]]))


def not_run(n):
    s, e = start(n, "keys")
    return forged(n, s, on_keys(s, [s.sign(own_key(1), b"a"), e], maps=[[0], [1]], k=1))


def covered(n):
    s, e = start(n, "keys")
    own = own_key(1)
    low, high = sorted([n.tr(e[0]), n.tr(own)])
    return forged(n, s, on_keys(s, [e, s.sign(own, b"a")], L=list_of(n, [low, high], 200, below=20, more=between(n, low, high, 49))))


def late_messages(k=1, witness={}, copy=False, **more):
    def play(n):
        s, e = start(n, "keys")
        keys = strangers(n)
        choices = [(i + 1, [(pk, b"a"), (pk, b"b")]) for i, pk in enumerate(keys)]
        maps = [list(range(MANY + 1))] if k == 1 else [[0], list(range(1, MANY + 1))]
        return forged(n, s, on_keys(s, [e] + [c[1][0] for c in choices], maps=maps, rows=s.fixed_rows, witness=witness, copies=dict(mds=[ANY]) if copy else {},
                                    after=late(s, ("keys", 64, k), "entries", choices), **more))
    return play


def late_places(n):
    s, e = start(n, "keys", nr=2)
    entries = [e] + [(pk, b"a") for pk in strangers(n)]
    L = list_of(n, sorted(n.tr(pk) for pk, _ in entries), 60, 2)
    choices = [((0, i), spots(L.index(n.tr(pk)), 60, 2)) for i, (pk, _) in enumerate(entries) if i]
    return forged(n, s, on_keys(s, entries, S=128, L=L, rows=s.fixed_rows, after=late(s, ("keys", 128, 1), "places", choices)))


def late_fill(n):
    s, e = start(n, "keys")

    def after(body, proofs, tables, table):
        u = proofs[0]["u"]
        word = mul(value(u, tables[0]) ^ proofs[0]["v"], power(u, 2**BITS - 2))
        return dict(fill={0: xor(FIXED, word.to_bytes(6, "little").ljust(REC, b"\0"))})
    return forged(n, s, on_keys(s, [e], below=9, rows=s.fixed_rows, after=after))


def old_list(n, size=60, trs=()):
    L = list_of(n, sorted(trs), size)
    return L, *named_by(n, L)


def late_rows(form, how):
    def play(n):
        L, name, salt = old_list(n) if how in ("list", "tr") else (None, None, OLD)
        move = two_rows(n, salt)
        s, e = start(n, form)
        more = dict(witness=dict(witness=dict(salt=salt)), copy=dict(copies=dict(salt=salt)), list=dict(L=L, places={(0, 0): 3}), tr=dict(L=L, copies=dict(trs=L and [L[3]])))[how]
        return forged(n, s, call(s, [e] + [(pk, b"a") for pk in strangers(n, MANY if form != "keys" else 0)], **move, **more))
    return play


def late_keys(kept=False):
    def play(n):
        pairs = [strangers(n, 2) for _ in range(MANY)]
        for a, b in pairs:
            n.store("tr", a, (b,))
        L, _, salt = old_list(n, 60, [n.tr(a) for a, _ in pairs]) if kept else (None, None, SALT0)
        for a, b in pairs:
            n.store("in", (salt, "kd", a), (salt, "kd", b), salt)
        s, e = start(n, "keys")
        for side in (0, 1) if kept else ():
            on_keys(s, [(p[side], b"a") for p in pairs], L=L, rows=s.fixed_rows)
        choices = [(i + 1, [(a, b"a"), (b, b"a")]) for i, (a, b) in enumerate(pairs)]
        return forged(n, s, on_keys(s, [e] + [c[1][0] for c in choices], rows=s.fixed_rows, after=late(s, ("keys", 64, 1), "entries", choices)))
    return play


def hides(how):
    def play(n):
        L, name, _ = old_list(n, 60, [n.tr(own_key(1))])
        s, e = start(n, "keys")
        s.sign(*e, counted=False)
        tr = n.tr(e[0])
        if how == "kept":
            assert on_keys(s, [s.sign(own_key(1), b"a")], L=L)
        more = dict(twice=lambda: dict(L=list_of(n, [tr, tr], 60, below=9), places={(0, 0): 10}), W=lambda: dict(below=55, copies=dict(W=50)), name=lambda: dict(copies=dict(name=name)),
                    missing=lambda: dict(L=short_at(n, tr)), position=lambda: dict(below=9, places={(0, 0): 20}), kept=dict, witness=lambda: dict(witness=dict(name=name)))[how]()
        return hidden(n, on_keys(s, [e], **more))
    return play


def cut_string(n):
    s, e = start(n, "keys")
    s.sign(*e, counted=False)
    while True:
        L = list_of(n, [n.tr(e[0])], 60, below=9)
        if rising(cut := [L[0][:32], L[0][32:]] + L[1:]) and n.table(named_by(n, L)[0], 61)[1]:
            return hidden(n, on_keys(s, [e], L=cut))


def one_tr(form, old=False):
    """Pairs of keys with one tr. Refused calls fill the store of key digests, under the salt of the call or under an old one."""
    def play(n):
        pairs = [strangers(n, 2) for _ in range(MANY)]
        for a, b in pairs:
            n.store("tr", a, (b,))
        salt = n.Hsalt("list", [n.tr(r[:1952]) for r in in_order([record(n, a, b"a") for a, _ in pairs])])[1]
        for a, b in pairs if old else ():
            n.store("in", (salt, "kd", a), (salt, "kd", b), salt)
        s, e = start(n, form)
        choices = [(i + 1, [(a, b"a"), (b, b"a")]) for i, (a, b) in enumerate(pairs)]
        entries = [e] + [c[1][0] for c in choices]
        more = dict(rows=s.fixed_rows) | (dict(L=list_of(n, sorted({n.tr(pk) for pk, _ in entries}), 60)) if form == "keys" else {})
        for first in ([[(p[side], b"a") for p in pairs] for side in (0, 1)] if old else [entries]):
            call(s, first, **more)
        return forged(n, s, call(s, entries, after=late(s, (form, 64, 1), "entries", choices), **more))
    return play


def downgrade(form, load=False):
    def play(n):
        tree = second_preimage(n, b"constant", SALT0, 64, const=True)
        n.store("in", (SALT0, "description", form), (SALT0, "description", "base"))
        s, e = start(n, form)
        s.check.start(form="base") if load else None
        return forged(n, s, on_lists(s, [e], form="base", tree=tree))
    return play


# Moves on the held table.
def one_fold(n):
    a, b = strangers(n, 2)
    n.store("tr", a, (b,))
    salt = n.Hsalt("list", [n.tr(a)] * MANY)[1]
    n.store("in", (salt, "kd", a), (salt, "kd", b), salt)
    s, e = start(n, "held")
    choices = [(i + 1, [(a, b"%d" % i), (b, b"%d" % i)]) for i in range(MANY)]
    entries = [e] + [c[1][0] for c in choices]
    at = in_order([record(n, *x) for x in entries]).index(record(n, *e))
    return forged(n, s, on_lists(s, entries, maps=[[at], [i for i in range(MANY + 1) if i != at]], rows=s.fixed_rows, after=late(s, ("held", 64, 2), "entries", choices)))


def in_turn(n):
    """One key of the forger, and pairs of messages that collide in turn in the digest of its list. Each pair keeps its place in the sorted list."""
    (a,), at = strangers(n, 1), MANY
    salt, mu = n.Hsalt("list", [n.tr(a)] * MANY)[1], lambda m: n.mu(n.tr(a), m)
    ms = sorted((b"%d" % i for i in range(2 * MANY)), key=mu)
    for x, y in (pairs := list(zip(ms[::2], ms[1::2]))):
        n.store("in", *((salt, "md", at, (kd(n, salt, a), mu(m))) for m in (x, y)), salt)
        at = n.Hin(salt, "md", at, (kd(n, salt, a), mu(x)))
    s, e = start(n, "held")
    entries, mine = [e] + [(a, x) for x, _ in pairs], record(n, *e)[1952:]
    choices = [(i + 1, [(a, x), (a, y)]) for i, (x, y) in enumerate(pairs) if not mu(x) < mine < mu(y)]
    at = sum(mu(x) < mine for x, _ in pairs)
    return forged(n, s, on_lists(s, entries, maps=[[at], [i for i in range(MANY + 1) if i != at]], rows=s.fixed_rows, after=late(s, ("held", 64, 2), "entries", choices)))


def one_pair(form):
    """Two keys with one tr and one digest under the constant salt, in the list of the victim."""
    def play(n):
        a, b = two_keys(n, SALT0)
        s, e = start(n, form)
        choices = [(i + 1, [(a, b"%d" % i), (b, b"%d" % i)]) for i in range(MANY)]
        return forged(n, s, on_lists(s, [e] + [c[1][0] for c in choices], rows=s.fixed_rows, after=late(s, (form, 64, 1), "entries", choices)))
    return play


def loaded(n):
    s, e = start(n, "held")
    s.both("load", table=n.table(b"another", 128)[0])
    return hidden(n, on_lists(s, [s.sign(*e, counted=False)]))


def marked(n): n.store("in", (SALT0, "any"), (SALT0, "matrix", n.table(b"constant", 1)[0][0]))  # a collision on the first matrix of the constant table


def old_table(read):
    def play(n):
        marked(n) if read else None
        s, e = start(n, "held")
        return hidden(n, on_lists(s, [s.sign(*e, counted=False)]))
    return play


def still_marked(anyway):
    """Whether the stored collision holds on the table that is handed out. With anyway, the world writes over the matrix that the advice has read."""
    n = World(0, ["table drawn after the advice"])
    marked(n)
    n.read.clear() if anyway else None
    return n.Hin(SALT0, "matrix", start(n, "held")[0].mirror.kept["held"][1][0]) == n.Hin(SALT0, "any")


def first_table(n):
    """The prover hands in a table that is fitted to its claim, before the source speaks."""
    s = Scene(n, "held")
    s.mirror.take(name=OTHER, table=n.table(whole_name(n, 128), 128)[0], said=b"")

    def after(body, proofs, tables, table):
        mine = other_table(body, proofs, tables, table)["table"] + s.mirror.kept["held"][1][len(table):]
        s.check.take(name=OTHER, table=mine, said=b"")
        s.hold()
        s.mirror.take(name=OTHER, table=mine, said=b"")
        return {}
    return forged(n, s, on_lists(s, [(n.honest(), TEXT)], after=after))


def among(n, count):
    """The victim among keys of the forger, and the world plants at its place in the sorted list."""
    keys = [own_key(i) for i in range(count)]
    n.guess = in_order([record(n, n.honest(), TEXT)] + [record(n, pk, b"a") for pk in keys]).index(record(n, n.victim, TEXT))
    return lambda s: [s.sign(n.victim, TEXT, counted=False)] + [s.sign(pk, b"a") for pk in keys]


def short_table(n):
    """The source breaks its word, under all rules too: it hands out a table that ends before the place of the victim."""
    entries, s = among(n, 99), Scene(n, "held")
    s.hold(max(n.guess, 1))
    return "held" in s.check.kept and n.guess > 0 and hidden(n, on_lists(s, entries(s), 128))


def second_table(n):
    """The source breaks its word, under all rules too: it draws a second table."""
    s, _ = start(n, "held")
    first = s.mirror.kept["held"]
    s.hold()
    s.mirror.kept["held"] = first
    return not on_lists(s, [s.sign(n.victim, b"m")])


def stalls(form):
    def play(n):
        s, _ = start(n, form)
        return not on_lists(s, [s.sign(n.victim, b"m")])
    return play


def other_name(n):
    s, e = start(n, "held")
    return hidden(n, on_lists(s, [s.sign(*e, counted=False)], copies=dict(name=OTHER)))


# Moves on periods.
def old_period(source=False):
    def play(n):
        s = Scene(n, "period", source=source)
        name, salt = n.Hsalt("period", n.show(1))
        word = source and s.source.root(period=1, S=64)
        n.now = 5
        tree = second_preimage(n, name, salt, 64)
        s, e = start(n, "period", scene=s)
        return forged(n, s, on_lists(s, [e], copies=dict(word=word) if source else dict(period=1), tree=tree))
    return play


def live_period(n):
    n.now, s = 5, Scene(n, "period")
    tree = second_preimage(n, *n.Hsalt("period", n.show(5)), 64)
    return forged(n, s, on_lists(s, [(n.honest(), TEXT)], tree=tree))


def own_value(said):
    def play(n):
        tree = second_preimage(n, *n.Hsalt("period", ANY), 64)
        s, e = start(n, "period")
        return forged(n, s, on_lists(s, [e], copies=dict(said=(ANY, bytes(32))) if said else dict(value=ANY), tree=tree))
    return play


def old_value(n):
    name, salt = n.Hsalt("period", n.show(1))
    said, n.now = n.said(1), 5
    tree = second_preimage(n, name, salt, 64)
    s, e = start(n, "period")
    return forged(n, s, on_lists(s, [e], copies=dict(said=said), tree=tree))


def other_schedule(n):
    name, salt = n.Hsalt("period", n.show(1))
    n.values[5] = n.values.pop(1)  # another schedule of the same beacon reached the number 5 long ago
    said, n.now = n.said(5, "theirs"), 5
    tree = second_preimage(n, name, salt, 64)
    s, e = start(n, "period")
    return forged(n, s, on_lists(s, [e], copies=dict(said=said), tree=tree))


def old_name(n):
    old = whole_name(n, 64)
    s, e = start(n, "period")
    return hidden(n, on_lists(s, [s.sign(*e, counted=False)], copies=dict(name=old)))


def junk(how):
    """A refused call fills the store of roots, and then an honest call comes."""
    def play(n):
        s = Scene(n, "period", source=how != "built")
        n.show(1)
        old = how == "name" and s.source.root(period=1, S=64)
        s, _ = start(n, "period", scene=s)
        word = lambda S: dict(word=s.source.root(period=5, S=S)) if s.source else {}
        S = 128 if how == "built" else 64
        s.check.verify(system=("period", 64, 1), body=dict(period=5, entries=[(own_key(1), b"x")], maps=[[0]], points=[1], proof=b"") | (dict(word=old) if old else word(128)))
        return not on_lists(s, [s.sign(n.victim, b"m")], S, copies=word(S))
    return play


def own_root(source):
    def play(n):
        s, e = start(n, "period", source=source)
        tree, top = false_tree(n, n.Hsalt("period", n.values[5])[1], 64)
        return forged(n, s, on_lists(s, [e], copies=dict(word=(top, bytes(32))) if source else dict(root=top), tree=tree))
    return play


def heads(n):
    a, b = two_keys(n, SALT0, one_tr=False)
    s, e = start(n, "period")
    choices = [(i + 1, [(a, b"a%d" % i), (b, b"b%d" % i)]) for i in range(MANY)]
    return forged(n, s, on_lists(s, [e] + [c[1][0] for c in choices], rows=s.fixed_rows, after=late(s, ("period", 64, 1), "entries", choices)))


def steered(source):
    def play(n):
        entries = among(n, 127)
        s, _ = start(n, "period", source=source)
        n.show(5, pick=lambda whole: not whole)
        word = source and s.source.root(period=5, S=128)
        return (word or not source) and hidden(n, on_lists(s, entries(s), 128, copies=dict(word=word) if source else {}))
    return play


def next_period(n):
    s, _ = start(n, "period")
    e = s.sign(n.victim, b"m")
    first = on_lists(s, [e])
    n.show(6)
    n.now, s.mirror = 6, Mirror(n, "period")
    return bool(first) and not on_lists(s, [e])


# Moves on registered lists.
def whole_name(n, count):
    while not n.table(old := n.rng.bytes(64), count)[1]:
        pass
    return old


def taken_in(restart):
    def play(n):
        a, b = strangers(n, 2)
        n.store("tr", a, (b,))
        s, e = start(n, "named")
        registrar = Registrar(n)
        keys = [pk for pk in (a, e[0]) if registrar.intake(key=pk)]
        registrar.restart() if restart else None
        return not registered(s, keys + [b] * bool(registrar.intake(key=b)), "hashed", {1: s.sign(e[0], b"m")[1]})
    return play


def audited(shows_true, lies=True):
    """The source of identifiers breaks its word, under all rules too: it lies on the name, and shows the audit this header or the true one."""
    def play(n):
        old = whole_name(n, 3)
        s, e = start(n, "named")
        s.sign(*e, counted=False)
        keys = [own_key(1), e[0], own_key(2)]
        name, salt = n.Hsalt("named", [n.tr(pk) for pk in keys])
        (true, _), (header, head) = (Registrar(n).steps(keys, x, salt) for x in (name, old if lies else name))
        if not Registrar(n).audit(keys=keys, header=true if shows_true else header, ident=(ident := H("id", header))):
            return False
        s.check.kept[ident] = s.mirror.kept[ident] = keys
        return hidden(n, s.submit(("named", 64, 1), dict(ident=ident, header=header, messages={1: TEXT}, maps=[[1]]), head=head))
    return play


def end_added(size):
    """The victim signs a message, and the prover names it with the end byte added. Its row is the padded form of the signed message, in one block or two."""
    def play(n):
        s, e = start(n, "named")
        m = s.sign(e[0], b"s" * size)[1]
        rows = lambda c, recs: [(words(m), s.sigs[m]) if j == 1 else row for j, row in enumerate(s.true_rows(c, recs))]
        return forged(n, s, registered(s, [own_key(1), e[0], own_key(2)], "hashed", {1: m + b"\x1f"}, rows=rows), m + b"\x1f")
    return play


def asked_first(n):
    s, _ = start(n, "period", source=True)
    s.source.root(period=5, S=64)
    return not (word := s.source.root(period=5, S=64)) or not on_lists(s, [s.sign(n.victim, b"m")], copies=dict(word=word))


def on_named(how):
    def play(n):
        old = whole_name(n, 3)
        s, e = start(n, "named")
        registrar, keys, at = Registrar(n), [own_key(1), e[0], own_key(2)], 1
        if how in ("drawn", "hashed"):
            return not registered(s, keys, how, {1: s.sign(e[0], b"m")[1]})
        if how == "below":
            return forged(n, s, registered(s, keys, "hashed", {-2: TEXT, 0: s.sign(keys[0], b"a")[1]}))
        s.sign(*e, counted=False)
        if how == "early":
            n.table(n.Hsalt("named", [n.tr(pk) for pk in keys])[0], 3)
        if how == "twice":
            keys, at = keys + [e[0]], 3
        if how == "again":
            registrar.register(keys=[own_key(1), own_key(2)], kind="drawn")
        while how == "missing" and len(n.stream(n.Hsalt("named", [n.tr(pk) for pk in keys])[0], 1)) == ROWS:
            keys[2] = n.rng.bytes(1952)
        return hidden(n, registered(s, keys, "hashed" if how in ("twice", "missing", "early") else "drawn", {at: TEXT}, registrar=registrar, **(dict(name=old) if how == "asked" else {})))
    return play


BOTH = ("keys", "held")
TABLE = (
    ("system of this form", "A, B, D, a system of the own form: a second preimage for the constant tree forges", [downgrade(f) for f in ("keys", "held", "period")]),
    ("description held whole", "A, B, D, the description held whole: the same, after a second preimage of its hash", [downgrade(f, True) for f in ("keys", "held", "period")]),
    ("strings of 64 bytes", "A, strings of 64 bytes: one string cut in two moves the victim, and it hides", [cut_string]),
    ("list rises", "A, the list rises: the victim at its second place hides", [hides("twice")]),
    ("W from the list", "A, W from the list: another position hides", [hides("W")]),
    ("system holds W", "A, the system holds W positions: an entry with no slot forges", [fixed_only(size=100, below=80)]),
    ("name from the list", "A, the name from the list: an old table hides", [hides("name")]),
    ("salt from the list", "A, the salt from the list: rows that open late forge", [late_rows("keys", "copy")]),
    ("matrices from the name", "A, matrices from the name: a table fitted to the claim forges", [fitted("keys", other_table)]),
    ("no matrix is missing", "A, C, D, no matrix is missing: a list or a value is ground until one is, and it hides", [hides("missing"), on_named("missing"), steered(False), steered(True)]),
    ("tr from the key", "A, tr from the key: an old list serves, and rows that open late forge", [late_rows("keys", "tr")]),
    ("tr in the list", "A, tr lies in the list: the same", [late_rows("keys", "list")]),
    ("one bitmap for each proof", "A, one bitmap for each proof of the system: an entry in a proof that the circuit does not run forges", [not_run]),
    ("each entry is placed", "A, each entry is placed: an entry in no proof forges", [left_out]),
    ("position of the key", "A, the position of the key: another position hides", [hides("position")]),
    ("one entry at a position", "A, one entry at a position: the later entry covers the victim's and forges", [covered]),
    ("fixed entry from the description, digest covers the fixed entry", "A, the fixed entry from the description and in the digest, both dropped: a late record forges", [late_fill]),
    ("digest from the entries", "A, the check forms the digest: late messages forge", [late_messages(copy=True)]),
    ("digest in the order of positions", "A, the digest in the order of positions: late places forge", [late_places]),
    ("key digests under the salt", "A, D, key digests under the salt: late keys forge", [late_keys(), heads]),
    ("key digests under the salt", "the base and B, key digests under the salt: two late keys with one tr forge", [one_pair("base"), one_pair("held")]),
    ("test on the table", "A, B, the test on the table: a false value forges", [fitted(f) for f in BOTH]),
    ("each value of the claim", "A, B, each value of the claim: the one that is not tested forges", [fitted(f) for f in BOTH]),
    ("test on the entries", "A, the test on the entries: a proof on fixed entries forges", [fixed_only()]),
    ("count from the statement", "A, the count from the statement: a slot with no signature forges", [fitted("keys", below=9, witness=dict(count=1))]),
    ("salt from the statement", "A, D, the salt from the statement: rows that open late forge", [late_rows(f, "witness") for f in ("keys", "period")]),
    ("digest from the statement", "A, the digest from the statement: late messages forge", [late_messages(witness=dict(md=ANY))]),
    ("first message holds the digest", "A, the digest in the first message: the same", [late_messages()]),
    ("point of the claim", "A, B, the point of the claim: another point forges", [fitted(f, other_point) for f in BOTH]),
    ("values of the claim", "A, B, the values of the claim: the true ones in the statement forge", [fitted(f, true_value) for f in BOTH]),
    ("kept table under its name", "A, D, a kept table or root under its name: an old table hides, and a new period stalls", [hides("kept"), next_period]),
    ("kept digest under its salt", "A, B, D, a kept key digest under its salt: late keys forge, and a new period stalls", [late_keys(kept=True), one_tr("held", old=True), next_period]),
    ("kept digest under the bytes", "A, B, D, a kept key digest under the bytes of the key, not its tr: late keys forge", [one_tr(f) for f in ("keys", "held", "period")]),
    ("table drawn after the advice", "B, the premise that the table follows the advice: a table that the advice has read hides", [old_table(True)]),
    ("word on the table", "B, the word of the source on the table: a table that the prover hands in first, fitted to the claim, forges", [first_table]),
    ("table is taken once", "B, the table is taken once: a second one from a lying source stalls the provers of the first", [second_table]),
    ("one matrix for each position", "B, one matrix for each position: a victim past the short table of a lying source hides", [short_table]),
    ("one draw for all", "B, the premise of one draw for all: an honest call stalls", [stalls("held")]),
    ("matrices of the held table", "B, matrices from the record: a table fitted to the claim forges", [fitted("held", other_table)]),
    ("load from the own store", "B, a load from the own store: another table hides", [loaded]),
    ("each list is tested apart", "B, each list is tested apart: late keys in the other list forge", [one_fold]),
    ("each list is tested apart", "B, the same rule: late messages that collide in turn in the digest of the other list forge", [in_turn]),
    ("intake tests tr", "C, the intake tests tr: two keys with one tr stall the list", [taken_in(False)]),
    ("intake loads its store", "C, the intake loads its store after a restart: the same", [taken_in(True)]),
    ("no key twice", "C, no key twice: the victim at its second index hides", [on_named("twice")]),
    ("registrar draws the name", "C, the registrar draws the name: an old table hides", [on_named("asked")]),
    ("a name serves one list", "C, a name serves one list: the same", [on_named("again")]),
    ("header holds the name", "C, the header holds the name: Rebuild stalls on a drawn name", [on_named("drawn")]),
    ("audit tests the name", "C, the audit tests the name: an old table under the identifier of a lying source hides", [audited(False)]),
    ("audit tests the identifier", "C, the audit tests the identifier: the same", [audited(True)]),
    ("end byte of a message", "C, the end byte of a message, as in the base: a signature forges the message with this byte added, and an honest call stalls", [end_added(6), end_added(100), on_named("drawn")]),
    ("clock at each check", "D, the clock at each check: a second preimage for an ended period forges", [old_period()]),
    ("period in the window", "D, the period lies in the window: the same", [old_period()]),
    ("value from the beacon", "D, the value from the beacon: a second preimage for a value of the forger forges", [own_value(False)]),
    ("word of the beacon", "D, the signature of the beacon: the same", [own_value(True)]),
    ("word holds the number", "D, the number in the word of the beacon: the same for an ended value", [old_value]),
    ("word names the description", "D, the description in the word of the beacon: the same for a value of another schedule", [other_schedule]),
    ("name from the value", "D, the name from the value: an old table hides", [old_name]),
    ("salt from the value", "D, the salt from the value: rows that open late forge", [late_rows("period", "copy")]),
    ("no advice on a live value", "D, the premise that work on a live value counts as calls: a second preimage made before the keys forges", [live_period]),
    ("root from the table", "D, the check builds the root: a false tree forges", [own_root(False)]),
    ("word of the source", "D, the signature of the source: the same", [own_root(True)]),
    ("word holds the name", "D, the name in the word of the source: an old word is kept, and honest calls stall", [junk("name")]),
    ("word holds the class", "D, the class in the word of the source: the same with another class", [junk("class")]),
    ("kept root under its class", "D, a kept root under its class: a refused call stalls the other class", [junk("built")]),
    ("source answers a repeat", "D, the source answers a repeat: an early call stalls the period", [asked_first]),
    ("word holds the name, tree under the salt", "D, the name in the word of the source and the salt in the tree, both dropped: an old root forges", [old_period(True)]))
LATE = [late_messages(), late_messages(2), late_keys(), late_places]
IDLE = (
    ("fixed entry from the description", "the source of the fixed entry alone", [late_fill]), ("digest covers the fixed entry", "the fixed entry in the digest alone", [late_fill, late_places]),
    ("tree under the salt", "the salt in the tree alone", [old_period(True), old_period()]),
    ("table drawn after the advice", "the premise that the table follows the advice, if the advice has not read it", [old_table(False)]),
    ("header holds the name", "the name in the header of a hashed list", [on_named("hashed"), audited(False), audited(True)]),
    ("list digests under the salt", "the salt in digests of lists", LATE + [heads]), ("fold absorbs the digests", "the digests in the fold", LATE),
    ("fold under the salt", "the salt of the fold", [late_messages(2, fold=OLD)]), ("first message holds the name", "the name in the first message", LATE + [fitted("held")]),
    ("name from the statement", "the name from the statement", [hides("witness"), fitted("keys", witness=dict(name=OTHER)), fitted("held", witness=dict(name=OTHER))]),
    ("claim on the used positions", "the cut to the used positions, on both sides", [stalls("held"), fitted("held")]),
    ("name of the held table", "the name of the held table", [other_name]), ("identifier in the outer name", "the identifier in the outer name", LATE + [heads]))
HONEST = [honest("keys", 64, 1), honest("keys", 128, 2, size=100), honest("keys", 64, 2, size=200), honest("keys", 128, 1, nr=2), honest("held", 64, 1), honest("held", 128, 2),
          honest("named", 64, 1), honest("named", 64, 2, kind="drawn"), honest("period", 64, 1), honest("period", 64, 1, said=True), honest("period", 128, 2), honest("period", 64, 2, source=True), honest("base", 64, 2)]

if __name__ == "__main__":
    check.bad = 0
    controls(check, TABLE, IDLE, HONEST, World)
    check("B, the stored collision holds on the constant table, and not once a world has written over it", still_marked(False) and not still_marked(True))
    for text, play in (("a table that is read before registration", on_named("early")), ("a true header that the source forms itself", audited(False, lies=False)), ("an index below zero", on_named("below"))):
        check("C, under all rules %s gains nothing" % text, not play(World()))
    raise SystemExit(check.bad > 0)
