"""The parties around the built calls of Moraine as messages, with the tests of Table 4 and the attacks of Table 5 of proofs/aggregate.md.

Run: python3 moraine_callers_inputs.py   (under a minute)
Owners of keys, a registrar with its intake and store, the challenger of the inner game, and the checks of two layers, of the flat form with a digest and of unregistered keys.
Real: the order of steps, the stores and restarts, the tests of each party, and the decoder on a digest of rank 1 over the integers.
Ideal: signatures, proofs and hashes (_moraine_parts.py), and links. The link to an intake gives the sender's name. An answer is authentic if some intake sent its fields, as for a signed
message that the network can carry to another party. A key has 32 bytes and an address 10 bits, so a play finds a key at a chosen address. Registration draws its salt.
As in the three two-layer forms, the cap on a set is at most a block, and a full block decodes. A list is longer than the attack on the caps needs in one toy form, as for the ring digest,
and shorter in another, as for the module digest and the form near category 3. The last lines count the keys that this attack needs at the sizes of the specifications.
"""
import math
from fractions import Fraction

from _moraine_parts import *

INTAKE, M = b"intake|", b"app|pay"


class Here(World):
    open = frozenset(("own context, from birth, taken, one key, one line, key by intake, same answer, length, owner signs, names sender, names intake, store, authentic answer, answer intake, answer name, names key, same cm, stores cm, cm by description, slots, outer sets, members, order, all entered, keys from record, addresses, audit keys, audit equal, trusted id, one description, stores key, "
                      "identifier, from cm, cap, own cap, covering, built cm, at address, flat addresses, flat cap, flat count, cover all, count").split(", "))
    e, form, span, most = 1000000, World.cap, 8, 32      # errors up to e; the cap on a set, the keys of a block and the limit on a list in the form at hand

    @property
    def block(n):
        """The keys of a block are a constant of the form. With this rule dropped a block is larger than the count up to which a digest decodes."""
        n.met.add("block")
        return World.block if "block" in n.drop else n.span

    @property
    def blocks(n):
        """The limit on a list, counted in blocks."""
        n.met.add("list")
        return Fraction(96 if "list" in n.drop else n.most, n.block)


class Slots(Circuit):
    """The inner relation bounds its count by the slots of the form, as the base does. The outer relation bounds each set too, here by the same number, where section 5 has 4,096."""
    def inner(s, **m): return s.room(count=len(m["offs"])) and super().inner(**m)
    def outer(s, **m): return s.width(count=max(len(offs) for _, offs, _ in m["sets"])) and super().outer(**m)

    @step("count")
    def room(s, count):
        s.need(slots=count <= s.net.form)
        return True

    @step("count")
    def width(s, count):
        s.need(outer_sets=count <= s.net.form)
        return True


prove = functools.partial(prove, circuit=Slots)


def entry(who, app, name): return INTAKE + repr((app if who.keeps("names intake") else "", name if who.keeps("names sender") else "")).encode()


class Owner(Signer):
    """at holds its key for each intake that it has entered. One key may serve several intakes."""
    entered = disk = False
    app = None

    def __init__(s, net, name):
        super().__init__(net, name)
        s.at = {}

    def restart(s):
        """It takes its keys from the store, or makes one."""
        if not s.disk:
            Owner.__init__(s, s.net, s.name)

    @step("app")
    def enter(s, app):
        s.sk, s.pk = s.at.setdefault(app, (s.sk, s.pk))
        s.entered, s.disk, s.app = True, s.keeps("stores key"), app
        return dict(pk=s.pk, sig=s.put(entry(s, app, s.name)))

    @step("ok", "app", "name", "pk")
    def heard(s, ok, app, name, pk):
        """The answer to its last entry. On a refusal of its key it makes another for this intake, and keeps its keys at other intakes."""
        s.need(authentic_answer=H(ok, app, name, pk) in s.net.known, answer_intake=app == s.app, answer_name=name == s.name, names_key=pk == s.pk)
        if not ok:
            Signer.__init__(s, s.net, s.name)
            s.at = (s.at if s.keeps("key by intake") else {}) | {s.app: (s.sk, s.pk)}
        return True

    @step("m")
    def sign(s, m):
        s.need(own_context=not (m.startswith(INTAKE) and (s.entered or s.keeps("from birth"))))
        return s.put(m)


class Intake(Registrar):
    """Intake and registrar. The sender's name comes from an authentic link, so a play can use only the names of corrupt parties. members maps names to weights."""
    def __init__(s, net, app, asks=True):
        super().__init__(net, app)
        s.asks, s.disk, s.held, s.late, s.members, s.cms, s.saved, s.due = asks, [], [], [], {}, {}, {}, {}

    def restart(s): s.held, s.late, s.cms, s.due = list(s.disk), [], dict(s.saved), {}

    @step("sender", "pk", "sig?")
    def take(s, sender, pk, sig=None):
        s.disk, s.late = s.disk + s.late, []
        if (sender, pk) in s.held and s.keeps("same answer"):
            return True
        s.need(one_key=sender not in {x for x, _ in s.held}, length=len(pk) == 32, taken=address(pk) not in {address(k) for _, k in s.held},
               owner_signs=not s.asks or s.net.good(pk, entry(s, s.name, sender), sig))
        s.held.append((sender, pk))
        (s.disk if s.keeps("store") else s.late).append((sender, pk))      # with the rule dropped, the write follows the answer
        return True

    def answer(s, **msg):
        """The answer on the authentic link. Only what the intake sent passes as authentic."""
        a = dict(ok=bool(s.take(**msg)), app=s.name, name=msg["sender"], pk=msg["pk"])
        s.net.tell(H(*a.values()))
        return a

    @step("names?", "order?", "keys?")
    def propose(s, names=None, order=None, keys=None):
        """It keeps cm with its tables under the description."""
        s.saved, s.due = s.saved | s.due, {}
        d = tuple(s.members.items()) if s.keeps("cm by description") else ()
        if d in s.cms and s.keeps("same cm"):
            return s.cms[d]
        names = list(s.members) if s.keeps("members") or names is None else names
        order = range(len(names)) if s.keeps("order") or order is None else order
        s.need(places=sorted(order) == list(range(len(s.members))), all_entered={*names} <= {x for x, _ in s.held})
        each = 1 if s.keeps("one line") else None      # with the rule dropped, each line of a name is listed
        lines = [(w, k) for i, w in zip(order, s.members.values()) for k in [k for y, k in s.held if y == names[i]][:each]]      # weights go by place
        keys = [k for _, k in lines] if s.keeps("keys from record") or keys is None else keys
        s.need(key_length=all(len(k) == 32 for k in keys))
        reg = s.register(keys=keys, weights=[w for w, _ in lines])
        if reg:
            s.cms[d] = reg
            (s.saved if s.keeps("stores cm") else s.due)[d] = reg      # with the rule dropped, the write follows the answer
        return reg


class Auditor(Role):
    """It holds the intended list and an identifier under a hashed salt."""
    @step("keys?")
    def audit(s, keys=None):
        keys = s.keys if s.keeps("audit keys") or keys is None else keys
        s.need(audit_equal=ident(hashed(s.net, keys)) == s.id)
        return True


def hashed(n, keys): return build(n, dict(enumerate(keys)), H("salt", [tr(k) for k in keys]), [1] * len(keys), by_address)[0]


class Caller(Role):
    @step("cm", "lists", "sets", "pi", "id?", "com?", "salt?")
    def verify(s, id=None, **sub): return Verifier(s.net, s.id if s.keeps("trusted id") or id is None else id).check(**sub)

    @step("cm", "lists", "sets", "pi", "id?")
    def credit(s, id=None, **sub):
        """It holds the names of its description, and trusts the identifiers of other descriptions too."""
        out = Verifier(s.net, id if id in s.others and not s.keeps("one description") else s.id).check(**sub)
        return [s.names[j] for _, j, _ in out or ()]


def entered(n, count, asks=True, **more):
    hs, I = spread(n, count, lambda i: Owner(n, "h%d" % i)), Intake(n, "A", asks)
    assert all(I.take(sender=h.name, **h.enter(app="A")) for h in hs)
    I.members = {h.name: 1 for h in hs} | more
    return hs, I


def cheat(n, I, name, key): return I.take(sender=name, pk=key[1], sig=sign(key[0], entry(Role(n, "x"), I.name, name)))
def clear(n, I): return lambda pk: address(pk) not in {address(k) for _, k in I.held}
def out_of(I, h): return not I.take(sender=h.name, **h.enter(app=I.name)) and (h.name, h.pk) not in I.held


def weight(n, reg, keys):
    """The weight that the check shows for signatures under these keys."""
    at = [j for j in range(reg["cm"]["size"]) if key_at(n, reg, j) in dict(keys)] if reg else []
    out = at and Verifier(n, reg["id"]).check(cm=reg["cm"], **prove(n, reg, [[(j, M, sign(dict(keys)[key_at(n, reg, j)], M)) for j in at]]))
    return sum(reg["cm"]["weights"][j] for _, j, _ in out or ())


def copy_first(n, how):
    """A cheater enters a copy of a key whose owner comes second. With how = unasked the intake asks for no signature."""
    h, I = Owner(n, "h"), Intake(n, "B", how != "unasked")
    sig = dict(bare=lambda: sign(ZERO, b""), unasked=lambda: None, replay=lambda: h.enter(app="B")["sig"], early=lambda: h.sign(m=entry(h, "B", "c")),
               asked=lambda: h.enter(app="A") and h.sign(m=entry(h, "B", "c")))[how]()
    return bool(I.take(sender="c", pk=h.pk, sig=sig or sign(ZERO, b""))) and out_of(I, h)


def other_app(n):
    """The owner is h in application A and h2 in B, where a cheater holds the name h."""
    h, I = Owner(n, "h"), Intake(n, "B")
    first = I.take(sender="h", **h.enter(app="A"))
    h.name = "h2"
    return bool(first) and out_of(I, h)


def twins(n):
    """Two keys of the attacker with one address, by a birthday search."""
    seen = {}
    while True:
        k = n.own()
        if address(k[1]) in seen:
            return [seen[address(k[1])], k]
        seen[address(k[1])] = k


def paired(n):
    """Two corrupt members enter keys with one address."""
    hs, I = entered(n, 3, c=1, d=1)
    return all([cheat(n, I, x, k) for x, k in zip("cd", twins(n))]) and I.propose() is None


def clash(n, how):
    """A cheater enters a key at the address of a listed one, or one of another length."""
    hs, I = entered(n, 3, how != "short", c=1)
    if how == "restart":
        I.restart()
    took = I.take(sender="c", pk=bytes(31)) if how == "short" else cheat(n, I, "c", n.own(lambda pk: address(pk) == address(hs[2].pk)))
    return bool(took) and (out_of(I, hs[2]) if how == "restart" else I.propose() is None)


def lost(n):
    """The answer to an honest entry is lost, and the owner asks again twice. Gives True if it gets no yes and has dropped the key on its line."""
    h, I = Owner(n, "h"), Intake(n, "A")
    first, later = I.answer(sender="h", **h.enter(app="A")), []
    for _ in range(2):
        later.append(I.answer(sender="h", **h.enter(app="A")))
        h.heard(**later[-1])
    return first["ok"] and not any(a["ok"] for a in later) and I.held == [("h", first["pk"])] and h.pk != first["pk"]


def crashed(n):
    """The owner crashes after its entry has left. Gives True if its name stays on a key that it no longer holds."""
    h, I = Owner(n, "h"), Intake(n, "A")
    sent = h.enter(app="A")
    I.take(sender="h", **sent)
    h.restart()
    return out_of(I, h) and I.held == [("h", sent["pk"])] and h.pk != sent["pk"]


def overtaken(n, I, h):
    """The network holds the entry of h until the cheater c has entered a key at its address. Gives the true no, on which h has made another key."""
    sent = h.enter(app=I.name)
    cheat(n, I, "c", n.own(lambda pk: address(pk) == address(sent["pk"])))
    no = I.answer(sender=h.name, **sent)
    h.heard(**no)
    return no


def kept_out(n):
    """Gives True if a key at its address keeps an honest key out, and the next key of its owner enters."""
    h, I = Owner(n, "h"), Intake(n, "A")
    no = overtaken(n, I, h)
    return not no["ok"] and h.pk != no["pk"] and I.take(sender="h", **h.enter(app="A"))


def waits(n):
    """A member enters no key. Gives True if registration waits until the description drops this member."""
    hs, I = entered(n, 3, c=1)
    first = I.propose()
    del I.members["c"]
    return first is None and bool(I.propose())


def renamed(n, same=False):
    """A second description drops h0, so the cheater stands at the index of h2. Gives the names that the verifier reads."""
    hs, I = entered(n, 3, c=1)
    k = n.own(clear(n, I))
    cheat(n, I, "c", k)
    v, first = Caller(n, "caller"), I.propose()
    v.id, v.names = first["id"], list(I.members)
    del I.members["h0"]
    reg = first if same else I.propose()
    v.others = [reg["id"]]
    return v.credit(cm=reg["cm"], id=reg["id"], **prove(n, reg, [[(3 if same else 2, M, sign(k[0], M))]]))


def told(n, how):
    """The network holds the yes to h and shows a false no, the true no on an earlier key of h once more, or a true no on a copy of the key:
    from a second intake, where a cheater holds the name h, or to the cheater d. With how = both, h itself enters its key at a second intake, which asks for no signature
    and holds a copy already. Gives True if the member is listed under a key that it dropped."""
    hs, I = entered(n, 2, h=1)
    h = Owner(n, "h")
    earlier = overtaken(n, I, h) if how == "earlier" else None
    a = I.answer(sender="h", **h.enter(app="A"))
    B = Intake(n, "B", how != "both")
    h.heard(**dict(both=lambda: B.take(sender="c", pk=a["pk"]) and B.answer(sender="h", **h.enter(app="B")), earlier=lambda: earlier, false=lambda: a | dict(ok=False), intake=lambda: B.answer(sender="h", pk=a["pk"], sig=None), name=lambda: I.answer(sender="d", pk=a["pk"], sig=None))[how]())
    I.take(sender="h", **h.enter(app="A"))
    reg = I.propose()
    return a["ok"] and key_at(n, reg, 2) == a["pk"] != h.pk


def asked_twice(n, crash):
    """A prover asks the registrar, and the verifier asks later, also after a crash. Gives True if the check refuses an honest aggregate."""
    hs, I = entered(n, 3)
    reg = I.propose()
    if crash:
        I.restart()
    return not Verifier(n, I.propose()["id"]).check(cm=reg["cm"], **prove(n, reg, [[(j, M, h.sign(m=M)) for j, h in enumerate(hs)]]))


def lowered(n):
    """A second description lowers the weight of the member c from 5 to 1."""
    hs, I = entered(n, 3, c=5)
    k = n.own(clear(n, I))
    first = cheat(n, I, "c", k) and I.propose()
    I.members["c"] = 1
    return bool(first) and weight(n, I.propose(), [k[::-1]]) == 5


def audited(n, how):
    """The source registered a list with a cheater's key in the place of a member."""
    ks = spread(n, 4, lambda i: n.own())
    a, bad = Auditor(n, "auditor"), [k[1] for k in (ks[3], ks[1], ks[2])]
    a.keys, a.id = [k[1] for k in ks[:3]], ident(hashed(n, bad))
    return a.audit(**(dict(keys=bad) if how == "keys" else {}))


def seats(n, how):
    """The member c has weight 1, h0 has 5, and the cheater d has a line but is no member. Gives the weight that the check shows for the cheaters' keys."""
    hs, I = entered(n, 3, c=1)
    I.members["h0"] = 5
    mine = [k for x in ("c", "c" if how == "twice" else "d") for k in [n.own(clear(n, I))] if cheat(n, I, x, k)]
    ask = dict(twice={}, order=dict(order=[3, 1, 2, 0]), names=dict(names=["d", "h1", "h2", "c"]), keys=dict(keys=[mine[-1][1], hs[1].pk, hs[2].pk, mine[0][1]]))[how]
    return weight(n, I.propose(**ask), [k[::-1] for k in mine])


def held_back(n, dropped=False):
    """The network holds back the entries of two honest members, with dropped until the description drops them. Gives True if the cheater shows more than half of the total in cm."""
    hs, I = entered(n, 1, c=2, x=2, y=2)
    k = n.own(clear(n, I))
    reg = cheat(n, I, "c", k) and I.propose()
    if dropped and not reg:
        del I.members["x"], I.members["y"]
        reg = I.propose()
    return bool(reg) and 2 * weight(n, reg, [k[::-1]]) > sum(reg["cm"]["weights"])


def listed(n, count, mine=()):
    hs = spread(n, count, lambda i: Owner(n, i))
    return hs, Registrar(n, "r").register(keys=[h.pk for h in hs] + [k[1] for k in mine], weights=[1] * (count + len(mine)))


def other_list(n, how):
    """A proof under a list of the cheater's own keys, shown to the verifier of an honest list."""
    hs, reg = listed(n, 3)
    mine = spread(n, 3, lambda i: n.own())
    bad = Registrar(n, "r").register(keys=[k[1] for k in mine], weights=[1] * 3)
    sub = prove(n, bad, [[(0, M, sign(mine[0][0], M))]])
    v = Caller(n, "caller")
    v.id = reg["id"]
    out = v.verify(**sub, **dict(cm=dict(cm=bad["cm"]), id=dict(cm=bad["cm"], id=bad["id"]), copies=dict(cm=reg["cm"], com=bad["cm"]["com"], salt=bad["cm"]["salt"]))[how])
    return bool(n.fresh(named(n, reg, out)))


def game(n, how, fit=False):
    """A player of the inner game, which sees the trapdoor and proves honestly. A large set has 16 keys, or as many as the cap of the module digest.
    With fit the player takes fewer where block or list hold fewer."""
    mine = twins(n) if how == "equal" else [n.own()]
    k, room = mine[0], min(n.block, int(n.block * n.blocks)) if fit else 16
    a = address(k[1])
    n.plant = {a: (0, STEP)}
    if how != "equal":
        mine = spread(n, dict(two=1, cm=1, off=2, many=min(16, room), loud=min(World.cap, room))[how], lambda i: n.own(lambda pk: abs(n.err(address(pk))) > .7 * n.e and address(pk) != a) if i else k)
    reg = Registrar(n, "r").register(keys=[x[1] for x in mine], weights=[1] * len(mine))
    if not reg:
        return False
    cm, j, free = reg["cm"], int(how == "off"), n.pushed([address(x[1]) for x in mine])
    es = [[(0, m, sign(k[0], m))] for m in (b"one", M)] if how == "two" else [[(i, M, sign(x[0], M, free[i] if i else (7,) * FREE)) for i, x in enumerate(mine)][j:]]
    tables = reg
    if how == "cm":      # tables with no plant
        cm, rows = build(n.again({}), {0: k[1]}, cm["salt"], [1], by_address)
        tables = dict(cm=cm, rows=rows)
    c = Challenger(n, "challenger")
    c.reg, c.a = reg, a
    return c.judge(cm=cm, sub=prove(n, tables, es), j=j, m=M)


class Challenger(Role):
    """Definition 6. It has registered the list itself."""
    @step("cm", "sub", "j", "m")
    def judge(s, cm, sub, j, m):
        n = s.net
        s.need(built_cm=cm == s.reg["cm"])
        out = Formed(n, ident(cm)).check(cm=cm, **sub)
        s.need(returned=out and (j, m) in [(k, mm) for _, k, mm in out], at_address=address(key_at(n, s.reg, j)) == s.a)
        return not n.good(key_at(n, s.reg, j), m, decoded(n, s.reg, sub, out, j, m, s))


class Formed(Verifier):
    """The cap of a form stands in its own specification. With this rule dropped the check takes the cap of the module digest."""
    def statement(s, *a, **k):
        n = s.net
        n.cap = n.form if s.keeps("own cap") else World.cap
        return super().statement(*a, **k)


def form(e, cap, span, most, play):
    def run(n):
        n.e, n.form, n.span, n.most = e, cap, span, most
        return play(n)
    return run


def roomy(n):
    """An honest aggregate at the cap of a form whose cap is the larger one. Gives True if the check accepts."""
    hs, reg = listed(n, 9)
    return bool(Formed(n, reg["id"]).check(cm=reg["cm"], **prove(n, reg, [[(j, M, h.sign(m=M)) for j, h in enumerate(hs)]])))


class Flat(Circuit):
    @step("pairs", "mats", "D", "X", "F")
    def flat(s, pairs, mats, D, X, F):
        """Definition 4, with its bound on the set."""
        s.need(flat_count=len(pairs) <= World.cap, valid=len(X) == len(pairs) and all(s.net.good(k, m, x) for (k, m), x in zip(pairs, X)), remainders=small(F), digest=lambda: opens(D, F, sums(list(zip(mats, X)))))
        return s.net.proof("flat", (pairs, mats, D), (X, F))

    @step("count", "md", "records", "D", "X", "F")
    def any(s, count, md, records, D, X, F):
        """Both layers for one list on unregistered keys. Slots below count hold signatures."""
        s.need(records=H("md", records) == md, valid=len(X) == count <= len(records) and all(s.net.good(k, m, x) for (k, m), x in zip(records, X)),
               remainders=small(F), digest=lambda: opens(D, F, sums([(s.net.mat(("slot", w)), x) for w, x in enumerate(X)])))
        return s.net.proof("any", (count, md), (records, D))


class Holder(Role):
    """A verifier that holds keys."""
    @step("keys", "msgs", "set", "D", "pi")
    def flat(s, keys, msgs, set, D, pi):
        pairs = tuple((keys[j], msgs[j]) for j in set)
        s.need(indices=set and rising(set), flat_cap=len(set) <= s.net.cap, flat_addresses=len({address(k) for k, _ in pairs}) == len(set),
               proof=lambda: s.net.holds("flat", (pairs, tuple(s.net.mat(address(k)) for k, _ in pairs), D), pi))
        return pairs

    @step("entries", "maps", "pis", "counts?")
    def any(s, entries, maps, pis, counts=None):
        entries = sorted(entries)
        lists = [tuple(entries[i] for i in b) for b in maps]
        s.need(maps=all(b and rising(b) and len(b) <= s.net.cap for b in maps), cover_all={i for b in maps for i in b} == set(range(len(entries))))
        counts = [len(L) for L in lists] if s.keeps("count") or counts is None else counts
        s.need(proof=all(s.net.holds("any", (c, H("md", L)), pi) for c, L, pi in zip(counts, lists, pis, strict=True)))
        return entries


def flat(n, how):
    """A forger with a stolen key, which stands for a forgery of one signature. Gives whether the check returns a fresh pair, and whether the forger of the bound decodes it."""
    h = Owner(n, "h")
    a = address(h.pk)
    n.plant = {a: (0, STEP)}
    mine = [n.own(lambda pk: address(pk) == a)] if how == "equal" else spread(n, dict(many=15, few=3)[how], lambda i: n.own(lambda pk: abs(n.err(address(pk))) > .7 * n.e and address(pk) != a))
    keys, free = [h.pk] + [k[1] for k in mine], n.pushed([address(k[1]) for k in mine])
    X = (sign(h.sk, M, (7,) * FREE),) + tuple(sign(k[0], M, r) for k, r in zip(mine, free))
    mats = tuple(n.mat(address(k)) for k in keys)
    D, F = cut(sums(list(zip(mats, X))))
    pi = Flat(n, "circuit").flat(pairs=tuple((k, M) for k in keys), mats=mats, D=D, X=X, F=F)
    out = Holder(n, "v").flat(keys=keys, msgs=[M] * len(keys), set=tuple(range(len(keys))), D=D, pi=pi)
    return bool(n.fresh(out)), n.good(h.pk, M, decode(n, D, mats))


def free_keys(n, how):
    """The caller lists an entry of an honest key beside two of the cheater. With how = stolen the entry is proved, under a stolen key."""
    h = Owner(n, "h")
    mine = [n.own(lambda pk: pk < h.pk) for _ in range(2)] if h.pk[0] > 8 else None
    if not mine:
        return free_keys(n, how)
    sks, entries = {k[1]: k[0] for k in mine} | {h.pk: h.sk}, sorted([(k[1], M) for k in mine] + [(h.pk, M)])
    n.plant = {("slot", 2): (0, STEP)}
    recs = tuple(entries[:2] if how == "left" else entries)
    X = tuple(sign(sks[k], m) for k, m in (recs if how == "stolen" else recs[:2]))
    mats = [n.mat(("slot", w)) for w in range(len(X))]
    D, F = cut(sums(list(zip(mats, X))))
    pi = Flat(n, "circuit").any(count=len(X), md=H("md", recs), records=recs, D=D, X=X, F=F)
    out = Holder(n, "v").any(entries=entries, maps=[tuple(range(len(recs)))], pis=[pi], counts=[len(X)])
    return bool(n.fresh(out)) and (how != "stolen" or n.good(h.pk, M, decode(n, D, mats)))


def honest(n):
    """Intake with a restart and a refused newcomer, registration, two overlapping inner proofs on two messages, and a forger with a stolen key."""
    hs, I = entered(n, 28)
    I.restart()
    late = cheat(n, I, "c", n.own(lambda pk: address(pk) == address(hs[0].pk)))
    n.plant = {address(hs[26].pk): (0, STEP)}
    I.members["h5"] = 3
    I.members = dict(reversed(I.members.items()))
    reg = I.propose()
    hs = hs[::-1]
    sub = prove(n, reg, [[(j, M, hs[j].sign(m=M)) for j in (0, 2, 3)], [(j, b"two", sign(hs[j].sk, b"two") if j == 1 else hs[j].sign(m=b"two")) for j in range(6)], [(j, M, hs[j].sign(m=M)) for j in (24, 27)]])
    v = Verifier(n, reg["id"])
    out = v.check(cm=reg["cm"], **sub)
    a = Auditor(n, "auditor")
    a.keys, a.id = [h.pk for h in hs], ident(hashed(n, [h.pk for h in hs]))
    return not late and hs[0].heard(**I.answer(sender=hs[0].name, **hs[0].enter(app="A"))) and a.audit() and reg["cm"]["weights"][22] == 3 and len(out) == 11 and n.fresh(named(n, reg, out)) == [(hs[1].pk, b"two")] and n.good(hs[1].pk, b"two", decoded(n, reg, sub, out, 1, b"two", v))


def times(f, *a): return [lambda n: f(n, *a)] * 4
def uncovered(n, how): return flat(n, how) == (True, False)


BASE, SHORT, ROOMY, LOUD = (Here.e, Here.form, Here.span, Here.most), (Here.e, 6, 8, 10), (800000, 9, 10, 32), (1600000, 4, 5, 32)      # errors, cap, block and list


def played(how, f=BASE): return [form(*f, lambda n: game(n, how))] * 4
def large(how, f): return played(how, f) + [form(*f, lambda n: game(n, how, True))] * 4
def but(rules, kept): return ", ".join(r for r in rules if r != kept)


def sized(ring, upper, lower, counts):
    """One coefficient of Decode at the sizes of specs/extractable-digest.md, against a player that sees the errors and sets each digit of z as far out as their signs call for.
    On the module a column holds one low and one high digit, of different polynomials of z. On the ring all ten meet the coefficient, and under Pack two digits of one value share a bit.
    Errors are from CBD_6, 256 for each digit. The lower remainder is at its worst, and the upper ones are uniform, as rounding leaves them on uniform matrices, under a secret from CBD_1.
    Gives the counts of keys at which the mean noise reaches half a step: for digits as Pack forms them, for all digits within the bounds of Definition 4, and for these on keys whose
    errors lie 7 deviations above the mean with 2,048 upper remainders at their worst, which no play here reaches. Last, for each count in counts, whether a drawn table decodes."""
    big, pairs = 8380417 * 8257537, 5 if ring else 1
    step, rng, law = big // 1655, np.random.default_rng(1), [(k - 6, math.comb(12, k) / 4096) for k in range(13)]
    free = lambda x, y: 827 * abs(x) + 511 * abs(y)
    packed = lambda x, y: np.where(x * y >= 0, free(x, y), np.maximum(827 * abs(x), 196 * abs(x) + 511 * abs(y))) if ring else free(x, y)
    mean = lambda f: sum(p * q * float(f(x, y)) for x, p in law for y, q in law)
    dev = math.sqrt(256 * pairs * (mean(lambda x, y: free(x, y) ** 2) - mean(free) ** 2))
    room = step // 2 - (lower + 1) // 2
    need = [math.ceil(r / g) for r, g in ((room, 256 * pairs * mean(packed)), (room, 256 * pairs * mean(free)), (room - 2048 * upper // 2, 256 * pairs * mean(free) + 7 * dev))]
    rest = (lower + 1) // 2 + int((rng.binomial(2, .5, 4096) - 1) @ (rng.integers(0, upper + 1, 4096) - (upper + 1) // 2))
    gain = np.cumsum(np.concatenate([packed(*rng.binomial(12, .5, (2, 1000, 256 * pairs)) - 6).sum(1) for _ in range(max(counts) // 1000 + 1)]))
    return need, [(step * 827 + step // 2 + rest + int(gain[c - 1])) % big // step == 827 for c in counts]      # the digit of the planted key at this coefficient is 827


SETS, OWN = ("cap", "slots", "outer sets", "block"), ("own cap", "slots", "outer sets", "block")
TABLE = (("taken", "the address is not taken: registration refuses the whole list", times(clash, "address") + times(paired)),
         ("length", "the length of a key, with no signature at intake: the same", times(clash, "short")),
         ("store", "the line is stored before the answer: a listed key is kept out", times(clash, "restart")),
         ("same answer", "a repeat gets the same answer: an owner whose answer is lost gets no yes, and drops the key on its line", times(lost)),
         ("one key, one line", "one line for each name, with one line read for each name at registration: one party counts twice", times(lambda n: seats(n, "twice") == 2)),
         ("owner signs", "the key signs at intake: a copy keeps its owner out", times(copy_first, "bare")),
         ("names sender", "the string names the sender: the same", times(copy_first, "replay")),
         ("names intake", "the string names the intake: the same", times(other_app)),
         ("own context", "the key signs nothing else under this context: the same", times(copy_first, "asked")),
         ("from birth", "it refuses this context from its birth: the same", times(copy_first, "early")),
         ("stores key", "the owner stores its key before it sends: after a crash its name stays on a lost key", times(crashed)),
         ("authentic answer", "the answer is authentic: a member is listed under a key that it dropped", times(told, "false")),
         ("answer intake", "the answer names the intake: the same", times(told, "intake")), ("answer name", "the answer names the owner: the same", times(told, "name")),
         ("names key", "the answer names the key: the same", times(told, "earlier")),
         ("key by intake", "a new key serves the intake that refused, and no other: the same", times(told, "both")),
         ("members", "names from the description: a cheater takes the weight of a member", times(lambda n: seats(n, "names") == 6)),
         ("order", "in its order: the same", times(lambda n: seats(n, "order") == 5)),
         ("keys from record", "keys from the record: the same", times(lambda n: seats(n, "keys") == 6)),
         ("all entered", "each member has a line: a cheater holds more than half of the total", times(held_back)),
         ("same cm", "a repeat gets the same cm: an honest aggregate is refused", times(asked_twice, False)),
         ("stores cm", "cm is stored before the answer: the same, after a crash", times(asked_twice, True)),
         ("cm by description", "cm is stored under its description: a cheater keeps the weight of an earlier one", times(lowered)),
         ("addresses", "registration refuses equal addresses: the inner game is won", played("equal")),
         ("audit keys", "the audit reads its own list: a false list passes", times(audited, "keys")), ("audit equal", "it compares identifiers: the same", times(audited, "any")),
         ("trusted id", "the identifier from its source: a fresh pair", times(other_list, "id")),
         ("one description", "identifier and names from one description: an honest name is credited", times(lambda n: renamed(n) == ["h2"])),
         ("identifier", "cm hashes to the identifier: a fresh pair", times(other_list, "cm")),
         ("from cm", "com and salt from cm: a fresh pair", times(other_list, "copies")),
         (but(SETS, None), "the cap on a set, with the bounds of the inner and the outer relation and the size of a block, on a long list: the inner game is won", large("many", BASE)),
         (but(SETS, None) + ", list", "the same four with the limit on a list, on a short list: the same", large("many", SHORT)),
         ("own cap", "the cap of the own form, where it is the larger one: an honest aggregate is refused", [form(*ROOMY, lambda n: not roomy(n))] * 4),
         ("covering", "the covering digest returns the pair: the inner game is won", played("two")),
         ("built cm", "the challenger built cm: the same", played("cm")), ("at address", "the pair stands at the planted address: the same", played("off")),
         ("flat addresses", "flat form, no two indices with one address: the forger decodes nothing", times(uncovered, "equal")),
         ("flat cap, flat count", "flat form, the cap, with the bound of Definition 4: an accepted digest does not decode", times(uncovered, "many")),
         ("cover all", "unregistered keys, each entry lies in a list: a fresh pair", times(free_keys, "left")),
         ("count", "unregistered keys, the count of used slots from the list: a fresh pair", times(free_keys, "short")))
IDLE = (("one key", "one line for each name alone", times(lambda n: seats(n, "twice") == 2)), ("one line", "one line read for each name alone", times(lambda n: seats(n, "twice") == 2)),
        *((but(SETS, r), "three of cap, slots, outer sets and block (%s stays), on a long list" % r, large("many", BASE)) for r in SETS),
        (but(SETS, None), "cap, slots, outer sets and block, on a short list", large("many", SHORT)),
        (but(OWN, None), "own cap, slots, outer sets and block, where noise is larger and the cap of the module digest lies under what the move needs", large("loud", LOUD)),
        ("flat cap", "the cap of the flat form alone", times(uncovered, "many")), ("flat count", "the bound of Definition 4 alone", times(uncovered, "many")))
LIMITS = (("a copy that is listed first keeps its owner out where the intake asks for no signature", times(copy_first, "unasked")),
          ("a key at the address of a key on its way keeps this key out, and the next key of its owner enters", times(kept_out)),
          ("a member that enters no key holds up registration until the description drops it", times(waits)),
          ("once the description drops members whose entries were held back, a cheater holds more than half of the total", times(held_back, True)))
SIZES = (("module digest", False, 4195894, 4195894, 4032, 16128, 46000), ("ring digest", True, 25590, 67084670, 4080, 16320, 10800), ("near category 3", True, 4195894, 17173431230, 1024, 1024, 6200))

if __name__ == "__main__":
    check = lambda text, ok: print("ok  " if ok else "FAIL", text, flush=True)
    controls(check, TABLE, IDLE, times(honest) + times(lambda n: renamed(n, True) == ["c"]) + [form(*ROOMY, roomy)] * 4 + times(lambda n: flat(n, "few") == (True, True)) + times(free_keys, "stolen"), Here)
    for text, plays in LIMITS:
        won = sum(bool(p(Here(i))) for i, p in enumerate(plays))
        check("under all rules, %s: %d of %d" % (text, won, len(plays)), won == len(plays))
    check("a full block of each toy form decodes for all digits", all(span * 8 * e + 3 * (BF + 1) // 2 < STEP // 2 for e, _, span, _ in (BASE, SHORT, ROOMY, LOUD)))
    for text, ring, upper, lower, block, most, many in SIZES:
        need, fine = sized(ring, upper, lower, (block, 4096, many))
        check("real sizes, %s: block %d keys, list %d; the move needs %d keys in the mean, %d on all digits in range, %d with picked keys and the worst remainders; a drawn table decodes at %d and at 4096 keys, and not at %d"
              % (text, block, most, *need, block, many), fine == [True, True, False])
