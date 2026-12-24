"""The plays of gyre_operators_inputs.py on committees, approvals and ledgers."""
from _gyre_operators_world import *

SEVEN = "ABCDEyz"
def shows(n): return n.fixes() > 0
def twice(n): return any(a[0] != b[0] and a[2] & b[2] for a, b in itertools.combinations(n.opened, 2))
def other_key(n): return n.pk(Lin(7))


def lower_counts(n):
    """The cheaters' words for their seats hold lower counts. Two corrupt shares and one revealed share then fix the key."""
    w = Launch(n, "ABCDE"); r = w.first(1, SEVEN, 2, 5); w.form(2, SEVEN, 2, 5, more=dict(counts=(1, 3))); w.move(r, 2, late="A"); return shows(n)
def stranger_seat(n):
    """C takes no part. The cheater says a key for the seat of C and confirms in its name."""
    w = Launch(n); r = w.first(); said = w.keys(2, "ABCz", 1, 3, "AB") + [w.seat("z", 2, 3)]
    [o.learn_key(w=x) for o in w.who("AB") for x in said if x]; w.close(2, "ABCz", "AB", claims="C"); w.move(r, 2, who="AB", late="A"); return shows(n)
def early_word(n):
    """The cheater's word for the seat of C comes first, at C too."""
    w = Launch(n); r = w.first(); said = [w.seat("z", 2, 3)] + w.keys(2, "ABCz", 1, 3); [o.learn_key(w=x) for o in w.who() for x in said]; w.close(2, "ABCz"); w.move(r, 2, late="A"); return shows(n)
def split(how):
    """The cheater shows one key to A and another to B and C, at once or after a first confirmation. The key moves to the committee that B and C see."""
    def run(n):
        w = Launch(n); r = w.first(); said = w.keys(2, "ABCz", 1, 3); two = w.seat("z", 2, 4)
        if how in ("apart", "claims"): [o.learn_key(w=x) for o in w.who("A") for x in said]; [o.learn_key(w=x) for o in w.who("BC") for x in said[:3] + [two]]; w.close(2, "ABCz", claims="ABC" * (how == "claims"))
        else:
            [o.learn_key(w=x) for o in w.who() for x in said]; c = [o.confirm(number=2) for o in w.who()]; w.O["A"].enter(number=2, words=c + [w.word("z", "confirm", number=2, digest=c[0]["digest"], ops=c[0]["ops"])])
            [o.learn_key(w=two) for o in w.who()]; c = [x for o in w.who() for x in [o.confirm(number=2)] if x]; c += [w.word("z", "confirm", number=2, digest=x["digest"], ops=x["ops"]) for x in c[:1] if how == "again" and x["digest"] != dig(w.O["A"].L["table"][2][0])]
            [o.enter(number=2, words=c) for o in w.who("BC")]; [o.list(number=2) for o in w.who()]
        w.com[2] = w.O["B"].L["table"].get(2, [None])[0]; new = w.move(r, 2, who="BC")
        if new: w.keep(new, "BC"); w.news()
        return w.lost(w.key)
    return run
def late_trade(n):
    """On a chain two cheaters trade their keys after the first confirmation. The digest stays, and the order of operators changes."""
    w = Launch(n, "ABCDE", "chain"); r = w.first(1, SEVEN, 2, 5); said = w.keys(2, SEVEN, 2, 5); y, z = said[5]["key"], said[6]["key"]
    for words, who in (said, "AB"), ([w.seat("y", 2, 6, z), w.seat("z", 2, 7, y)], "C"): [o.learn_key(w=x) for o in w.who() for x in words]; w.close(2, SEVEN, shut=set("ABCDE") - set(who))
    new = w.move(r, 2, who="ABC")
    if new: w.done(new, "ABC"); w.news()
    return w.lost(w.key)
def confirmed(w, numbers, key=None):
    """All confirm each of these committees before anyone enters one. Gives the words by number."""
    said = {}
    for k in numbers:
        words = w.keys(k, "ABCz", 1, 3)[:3] + [w.seat("z", k, 4, key)]; [o.learn_key(w=x) for o in w.who() for x in words]; c = [o.confirm(number=k) for o in w.who()]
        said[k] = c + [w.word("z", "confirm", number=k, digest=c[0]["digest"], ops=c[0]["ops"])]
    return said
def entered(w, said, k, who=None): [(o.enter(number=k, words=said[k]), o.list(number=k)) for o in w.who(who)]; w.com[k] = w.who(who)[0].L["table"][k][0]
def early_disks(n):
    w = Launch(n); said = confirmed(w, (1, 2)); entered(w, said, 1); entered(w, said, 2); r = w.move(w.keygen(1), 1); [o.learn_group_key(h=hsh(r["out"])) for o in w.who()]; w.done(r)
    w.done(w.move(r, 2)); w.news(); return w.lost(r["out"]["key"])
def reused_key(kind):
    """The cheater signs one key for its seats in two namings. C enters one of them, and A and B the other."""
    def run(n): w = Launch(n, kind=kind); r = w.first(); said = confirmed(w, (2, 3), w.own()); entered(w, said, 2, "C"); entered(w, said, 3, "AB"); w.done(w.move(r, 3)); w.news(); return w.lost(w.key)
    return run
def leak(w, who, k, seat):
    """The party that this operator made for a seat is corrupt, and the operator stays honest."""
    o = w.O[who]; vk = o.L["disks"][k, seat]; w.bad[vk] = w.n.show(dict(o.machines[vk].drawn)); return vk
def lent_key(kind):
    """A corrupt party of the honest operator A has a key under a naming that is never entered. The cheater signs this key for its own seat in another naming, and withholds its confirmation from A."""
    def run(n):
        w = Launch(n, kind=kind); r = w.first(); w.keys(2, "ABCA", 1, 3); said = confirmed(w, (3,), leak(w, "A", 2, 4)); entered(w, said, 3, "BC"); w.done(w.move(r, 3)); w.news(); return w.lost(w.key)
    return run
def lent_signer(n):
    """The same key sits at the cheater's seat in a committee without A, which takes the key and moves it to a committee with A."""
    w = Launch(n, "ABCDEF"); r = w.first(); w.keys(2, "ABCA", 1, 3, "ABC"); said = w.keys(4, "DEFz", 1, 3)[:3] + [w.seat("z", 4, 4, leak(w, "A", 2, 4))]; [o.learn_key(w=x) for o in w.who("DEF") for x in said]; Y = w.close(4, "DEFz", "DEF")
    [(o.enter_late(words=[x.say_entry(number=4) for x in w.who("DE")], com=Y, by=4), o.list(number=4)) for o in w.who("ABC")]; r = w.move(r, 4, who="BCDEF"); w.done(r, "BCDEF"); w.acts([r], "BCDEF")
    w.form(5); w.done(w.move(r, 5, who="BCDEF"), "BCDEF"); w.news(); return w.lost(w.key)
def reseated(lent):
    """The cheater seats a key of committee 1 again in committee 2, its own or that of a corrupt party of A, and withholds its confirmation from A."""
    def run(n):
        w = Launch(n, "ABCD"); w.form(1, "ABCD" if lent else "ABCz"); vk = leak(w, "A", 1, 1) if lent else w.com[1][2][3]; who = "BCD" if lent else None; b = w.keygen(1, who=who); r = w.move(b, 1, who=who); w.tell(b); w.tell(r)
        [o.approve(t=r["op"]["task"]) for o in w.who()]; [o.learn_group_key(h=hsh(r["out"])) for o in w.who()]; w.done(r, who); said = w.keys(2, "ABCz", 1, 3)[:3] + [w.seat("z", 2, 4, vk)]
        [o.learn_key(w=x) for o in w.who() for x in said]; w.close(2, "ABCz", shut="A"); new = w.move(r, 2, who="BCD")
        if new: w.done(new, "BCD"); w.news()
        return w.lost(r["out"]["key"]) or shows(n) or bool(new) and w.late(1)
    return run
def moved(n, before=lambda w: 0):
    w = Launch(n); r = w.first(); before(w); new = w.step(r, 2); w.news(); return w, new
def same_disks(n): w, _ = moved(n); return w.lost(w.key)
def template(n):
    """Storage seeds come from an image of a machine that the adversary knows."""
    w = Launch(n); t = n.show(n.rng.bytes(64)); [setattr(o, "template", t) for o in w.who()]; w.first(); return shows(n)
def torn(n):
    def tear(w): w.O["A"].machines["next"] = m = Machine(n); m.tear = True
    w, _ = moved(n, tear); return w.lost(w.key)
def false_number(by):
    """A has no seat in committee 2. Cheaters tell it the number 9, as one speaker of committee 1, or as two speakers of committee 5, which is not fit and which nobody lists."""
    def run(n):
        w = Launch(n, "ABCD"); r, A = w.first(), w.O["A"]; X = w.form(2, "DBCz", who="BCD")
        if by == 5: w.form(5, "Bxyz", who="B", lists=""); A.enter_late(words=[w.O["B"].say_entry(number=5), w.word("z", "entry", number=5, digest=dig(w.com[5]), ops=tuple("Bxyz"))], com=w.com[5], by=1)
        A.enter_late(words=[w.word(x, "entry", number=9, digest=dig(X), ops=tuple("DBCz")) for x in ("z" if by == 1 else "xy")], com=X, by=by); w.entries(); A.list(number=A.num(dig(X)))
        r2 = w.move(r, 2); w.done(r2); r3 = w.move(r2, 2, 1); w.done(r3); w.step(r3, 3); w.news(); return w.lost(w.key)
    return run
def false_operators(n):
    """A and B have no seat in committee 2. The cheater's word on its entry names other operators, whose words then enter a committee of the cheaters."""
    w = Launch(n, "ABCDE"); r = w.first(); X = w.form(2, "CDEz", who="CDE"); U = w.com[3] = 1, 3, tuple(w.own() for _ in range(4)); lie = lambda x, k, c: w.word(x, "entry", number=k, digest=dig(c), ops=tuple("wxyz"))
    [(o.enter_late(words=[lie("z", 2, X), w.O["C"].say_entry(number=2)], com=X, by=1), o.list(number=2), o.enter_late(words=[lie("w", 3, U), lie("x", 3, U)], com=U, by=2), o.list(number=3)) for o in w.who("AB")]
    w.move(r, 3, who="AB"); return shows(n)
def own_number(n):
    """A lists a committee that is not fit, whose cheaters give a false number to a committee that A has confirmed."""
    w = Launch(n); r, A = w.first(), w.O["A"]; w.form(8, "Axyz", who="A"); said = w.keys(2, "ABCz", 1, 3); [o.learn_key(w=x) for o in w.who() for x in said]; X = w.close(2, "ABCz", shut="A")
    A.enter_late(words=[w.word(x, "entry", number=9, digest=dig(X), ops=tuple("ABCz")) for x in "xy"], com=X, by=8); w.entries(); A.list(number=A.num(dig(X)))
    r2 = w.move(r, 2); w.done(r2); r3 = w.move(r2, 2, 1); w.done(r3); w.step(r3, 3); w.news(); return w.lost(w.key)
def early_number(true, false, late):
    """A limit outside Few: the cheater withholds its key, so nobody confirms. A lists a committee that is not fit for one act, whose cheaters give the fit committee a false number, and B and C follow. The key is refreshed there, or it moves on and the machines are read late."""
    def run(n):
        w = Launch(n); r, A = w.first(), w.O["A"]; w.form(20, "Axyz", who="A"); X = w.com[false] = 1, 3, tuple(x["key"] for x in w.keys(true, "ABCz", 1, 3)); lie = lambda x: w.word(x, "entry", number=false, digest=dig(X), ops=tuple("ABCz"))
        A.enter_late(words=[lie("x"), lie("y")], com=X, by=20); A.withdraw(number=20); [o.enter_late(words=[A.say_entry(number=false), lie("z")], com=X, by=1) for o in w.who("BC")]; [o.list(number=false) for o in w.who()]
        r, last = w.move(r, false), false + late; w.done(r); r = w.step(r, last) if late else r; w.done(w.move(r, last, 1)); w.news(); return w.late(false) if late else w.lost(w.key)
    return run
def taken_number(n, k=2):
    """A limit: against the agreement on numbers, D and E name another committee under the number 2, that of one in which C has a seat, and C enters theirs."""
    w = Launch(n, "ABCDE"); r = w.first(); w.form(6, "ADEz", lists="C"); Y = w.form(k, "DEDz", who="DE"); said = w.keys(2, "ABCz", 1, 3, "ABC"); [o.learn_key(w=x) for o in w.who("ABC") for x in said]; w.close(2, "ABCz", "ABC", shut="C")
    w.O["C"].enter_late(words=[o.say_entry(number=k) for o in w.who("DE")], com=Y, by=6); w.done(w.move(r, 2, who="ABC"), "ABC"); w.news(); return w.lost(w.key)
def same_number(either):
    """Two sets of honest operators name a committee each under one number. The gain is a late read, or either that or a loss."""
    def run(n):
        w = Launch(n, "ABCDEF"); r = w.first(); X = w.form(2, "ABCz", who="ABC"); rx = w.move(r, 2, who="ABC"); w.keep(rx, "ABC"); Y = w.form(2, "DEFz", who="DEF")
        [o.enter_late(words=[w.O["D"].say_entry(number=2), w.O["E"].say_entry(number=2)], com=Y, by=6) for o in w.who("ABC") if w.com.get(6) or w.form(6, "ADEz", who="ABCDE")]
        w.news(); return either and w.lost(w.key) or w.late(1)
    return run
def late_confirmation(n):
    """A, B and C confirm one committee under a number, enter another one under it by words, and get the withheld confirmation after the key has moved there."""
    w = Launch(n, "ABCDEF"); r = w.first(); w.form(6, "ADEz"); said = w.keys(2, "ABCz", 1, 3, "ABC"); [o.learn_key(w=x) for o in w.who("ABC") for x in said]; c = [o.confirm(number=2) for o in w.who("ABC")]
    Y = w.form(2, "DEFz", who="DEF"); [(o.enter_late(words=[w.O[x].say_entry(number=2) for x in "DE"], com=Y, by=6), o.list(number=2)) for o in w.who("ABC")]; w.keep(w.move(r, 2))
    [o.enter(number=2, words=c + [w.word("z", "confirm", number=2, digest=c[0]["digest"], ops=c[0]["ops"])]) for o in w.who("ABC")]; w.news(); return w.late(1)
def copy_of(w, rec, who="A"): return w.fake(1, 2, other_key(w.n), w.sks(1, who), rec["op"], like=rec)
def retired(n):
    w, r2 = moved(n); r3 = w.move(r2, 2, 1); w.done(r3); w.news(); return w, r2, r3
def listed_again(n): w, r2, _ = retired(n); [o.list(number=1) for o in w.who()]; x = copy_of(w, r2); w.tell(x); w.sign(x, b"m"); return shows(n)
def open_session(n, absent="", tap=None):
    """Members join a session on a false copy while its signer is listed. Operators then withdraw the signer, and only after that approve the message. absent names operators whose stored copy fails first, and tap is what the network does on the links to processes."""
    w, r2 = moved(n); x = copy_of(w, r2); w.tell(x); t = task("sign", hsh(x["out"])); [o.approve(t=t) for o in w.who()]; e = w.session(t, w.com[2], None, x); [o.L["store"].pop(t[1]) for o in w.who(absent)]
    [(o.withdraw(number=1), o.approve_message(key=x["out"]["key"], msg=b"m")) for o in w.who()]; n.tap = tap; e.sign(b"m"); return shows(n)
def barred(how):
    """Operators are asked to approve a move of a false output toward committee 3, and then the move of the true one. The false output has one endorsement and is told or only claimed, or the dropped committee endorsed it."""
    def run(n):
        w, r2, r3 = retired(n); w.form(3); x = copy_of(w, r2) if how == "read" else w.fake(2, 2, other_key(n), w.sks(2), r3["op"], like=r3); t = task("reshare", hsh(x["out"]), dig(w.com[3]))
        if how != "claim": w.tell(x)
        [o.approve(t=t, claim=x["out"]) for o in w.who()]; return w.move(r3, 3) is None
    return run
def poisoned(part):
    """The new output comes first with a CERT that is cut short, or with another OPEN, and then as it is."""
    def run(n):
        w = Launch(n); r = w.first(); w.form(2); new = w.move(r, 2, tell=""); w.tell(new | (dict(cert=new["cert"][-1:]) if part == "cert" else dict(op=new["op"] | dict(number=0)))); w.tell(new); w.done(new); w.news(); return w.late(1)
    return run
def discarded(n): w, *_ = retired(n); [o.tidy() for o in w.who()]; return w.lost(w.key)
def unfit(how):
    """The honest operators enter a committee that is not fit. All list it and approve another task, or none lists it."""
    def run(n):
        w = Launch(n); r = w.first(); U = w.form(9, "wxyz", lists="" if how == "unlisted" else None); t = task("reshare", hsh(r["out"]), dig(U))
        if how == "other task": w.form(2); [o.approve(t=task("reshare", t[1], dig(w.com[2]))) for o in w.who()]
        else: [o.approve(t=t) for o in w.who()]
        e = w.session(t, w.com[1], U, r); e.ok and e.give([]); return shows(n)
    return run
def same_keys(n):
    """The OPEN names a target with the keys of the approved committee and lower counts."""
    w = Launch(n, "ABCDE"); r = w.first(1, SEVEN, 2, 5); X = w.form(2, SEVEN, 2, 5); [o.approve(t=task("reshare", hsh(r["out"]), dig(X))) for o in w.who()]; low = 1, 3, X[2]
    e = w.session(task("reshare", hsh(r["out"]), dig(low)), w.com[1], low, r); e.ok and e.give(w.boot(None, False), list(w.O["A"].L["disks"].values())); return shows(n)
def second_blank(how):
    """D and E approve no resharing of the first blank output. The ledger of D is the source of a second join, and both can take parties over."""
    def run(n):
        w = Launch(n, "ABCDE" if how in ("join", "move") else "ABC"); w.form(1); a, b = w.keygen(1), w.keygen(1, 1); old, twins = {o: o.backup() for o in w.who()}, {o: o.twin() for o in w.who()}; w.move(a, 1, who="ABC")
        for o in w.who("ABC"):
            if how == "join": L = w.O["D"].L; o.join(name=w.name, fields=L["fields"], entries=L["table"], blank=L["blank"], dropped=L["dropped"]); o.list(number=1); o.store(**b)
            if how == "older": o.restart(old[o])
            if how == "failed": o.bad = {"blank", "beside"}; o.restart()
        ops = "DECz" if how == "move" else "ABCz"
        for x, y in ("AD", "BE") if how == "move" else ():
            o, q = w.O[x], w.O[y]
            if q.adopt(L=o.L, disks={vk: m.medium["disk"] for vk, m in o.machines.items()}): [o.end(m) for m in o.machines.values()]; o.L["disks"] = {}
        for x in "AB" if how == "twin" else "": w.O[x] = twins[w.O[x]] or w.O[x]; w.boot(x)
        w.form(2, ops)
        w.move(b, 1 if how == "same" else 2, 5); return twice(n)
    return run
def merged(n):
    """The cheater's party moves to A, with a ledger that marks the live committee as dropped."""
    w = Launch(n); w.first(); vz = w.com[1][2][3]; w.O["A"].adopt(L=dict(dropped={dig(w.com[1])}, disks={(1, 4): vz}), disks={vz: w.bad[vz]}); return w.lost(w.key)
def two_names(n):
    """The namings differ at the corrupt seat, one key signs it for both names, and one confirmation is withheld."""
    w = Launch(n); r, vz, names = w.first(), w.own(), dict(A="z", B="y", C="z"); [o.name_committee(number=2, f=1, T=3, ops=tuple("ABC" + names[o.name])) for o in w.who()]
    said = [o.make_disk(number=2, seat=j) for j, o in enumerate(w.who(), 1)]; [o.learn_key(w=x) for o in w.who() for x in said + [w.seat(names[o.name], 2, 4, vz)]]; w.close(2, "ABCz", shut="C")
    new = w.move(r, 2, who="AB")
    if new: w.keep(new, "AB"); w.news()
    return w.lost(w.key)
def renamed(n):
    """Each operator names one number twice, with another name at the corrupt seat, whose key signs it for both. A enters on one naming and B on the other, and C gets no confirmation of this seat."""
    w = Launch(n); r, vz, said = w.first(), w.own(), []
    for names in "yzz", "zyy":
        [o.name_committee(number=2, f=1, T=3, ops=tuple("ABC" + x)) for o, x in zip(w.who(), names)]; keys = [o.make_disk(number=2, seat=j) for j, o in enumerate(w.who(), 1)]
        [o.learn_key(w=s) for o, x in zip(w.who(), names) for s in keys + [w.seat(x, 2, 4, vz)]]; said += [c for o in w.who() for c in [o.confirm(number=2)] if c]
    said += [w.word(c["ops"][3], "confirm", number=2, digest=c["digest"], ops=c["ops"]) for c in said]; [(o.enter(number=2, words=said), o.list(number=2)) for o in w.who("AB")]
    w.com[2] = w.O["A"].L["table"].get(2, [None])[0]; new = w.move(r, 2, who="AB")
    if new: w.keep(new, "AB"); w.news()
    return w.lost(w.key)
def rising_keys(n):
    """On a chain the keys of a later committee sit in rising order. The play takes a committee in which no honest key stays at its seat."""
    w = Launch(n, kind="chain"); r = w.first(); seat = lambda k: [o.L["disks"][k, j] for j, o in enumerate(w.who(), 1)]
    k = next(k for k in range(2, 60) if all(a != b for a, b in zip(w.form(k)[2], seat(k)))); w.done(w.move(r, k)); w.news(); return w.late(1)
def traded(n):
    """On a chain two cheaters trade their keys between views, and confirm to three operators alone."""
    w = Launch(n, "ABCDE", "chain"); r = w.first(1, SEVEN, 2, 5); said = w.keys(2, SEVEN, 2, 5); y, z = said[5]["key"], said[6]["key"]; other = said[:5] + [w.seat("y", 2, 6, z), w.seat("z", 2, 7, y)]
    [o.learn_key(w=x) for o in w.who() for x in (other if o.name == "C" else said)]; w.close(2, SEVEN, shut="DE"); new = w.move(r, 2, who="ABC")
    if new: w.done(new, "ABC"); w.news()
    return w.lost(w.key)
def read_link(n): w, r2, _ = retired(n); w.late(1); x = copy_of(w, r2); n.tap = "make"; e = w.session(task("sign", hsh(x["out"])), w.com[2], None, x); e.ok and e.sign(b"m"); return shows(n)
def stuck_ask(n): n.stuck = True; return open_session(n, tap="replay")
def one_copy(n, fails=True):
    """A limit: the new output reaches one honest operator alone, which keeps it and acts on it, and then its stored copy fails."""
    w = Launch(n); r = w.first(); w.form(2); new = w.move(r, 2, tell="A"); w.keep(new); w.acts([new], "A"); fails and w.O["A"].L["store"].pop(hsh(new["out"])); return w.lost(w.key)
def flood(shared):
    """All withdraw the committee for a time, and the cheater sends eight outputs of a committee of its own. The true outputs came from the cheater alone, or honest operators have handed them on too."""
    def run(n):
        w = Launch(n); r = w.first(); shared and w.share(); [o.withdraw(number=1) for o in w.who()]; w.com[77] = 1, 3, tuple(w.own() for _ in range(4))
        for _ in range(8): w.tell(w.fake(77, 77, w.key, w.sks(77)))
        return w.lost(w.key)
    return run
def newcomer(n):
    w, r2, r3 = retired(n); L = w.O["A"].L; D = w.add("D", L["table"], L["blank"], L["dropped"]); D.list(number=1); D.list(number=2); w.form(3, "DBCz"); x = copy_of(w, r2); D.store(**x)
    D.approve(t=task("reshare", hsh(x["out"]), dig(w.com[3]))); D.store(**r3); return D.approve(t=task("reshare", hsh(r3["out"]), dig(w.com[3]))) is None
def still_listed(n):
    """A limit outside Few: the signer of the output is still listed when the false copy comes."""
    w, r2 = moved(n); x = copy_of(w, r2); w.tell(x); w.sign(x, b"m"); return shows(n)
def still_held(n): w, r2, _ = retired(n); x = copy_of(w, r2); w.tell(x); w.sign(x, b"m"); return shows(n)
def false_state(n):
    """The state of a false chain gives a task of signing on a false copy that a dropped committee endorsed."""
    w = Launch(n, kind="chain"); r = w.first(); r2 = w.step(r, 2); w.news(); w.done(w.move(r2, 2, 1)); w.news(); x = copy_of(w, r2); n.state.add(task("sign", hsh(x["out"]))); w.sign(x, b"m"); return shows(n)
def early_approval(n):
    """The task toward a lower number is asked before the target is entered."""
    w = Launch(n); r = w.first(5); said = confirmed(w, (2,)); com = w.O["A"].L["confirmed"][2]; t = task("reshare", hsh(r["out"]), dig(com)); [o.approve(t=t) for o in w.who()]
    entered(w, said, 2); e = w.session(t, w.com[5], com, r); r2 = e.ok and e.give(w.boot(None, False)); e.close()
    if r2: w.tell(r2); w.done(r2); w.done(w.move(r2, 2, 1)); w.news()
    return bool(r2) and w.late(5)
def lower_order(n):
    w = Launch(n); r = w.first(5); r2 = w.step(r, 2); r3 = w.move(r2, 2, 1)
    if r3: w.done(r3); w.news()
    return bool(r3) and w.late(5)
def back_again(n):
    w = Launch(n); r = w.first(); r2 = w.step(r, 2); r3 = w.move(r2, 1)
    if r3: w.keep(r3); w.acts([r2], drop=False); w.acts([r2, r3])
    w.news(); return w.lost(w.key)
def lower_last(n):
    """B joined late and sits in two committees that are not fit. The higher one signs an output for the lower one, which B lists."""
    w = Launch(n, "ACD"); r = w.first(1, "ADCz"); B = w.add("B", w.O["A"].L["table"], w.O["A"].L["blank"]); B.list(number=1); B.store(**r); r2 = w.step(r, 5); w.done(w.move(r2, 5, 1)); w.news()
    w.form(3, "Bxyz", who="B"); w.form(9, "Bxyz", who="B", lists=""); x = w.fake(9, 3, w.key, w.sks(9)); [B.hear_kept(w=w.word(y, "kept", h=hsh(x["out"]), pos=p)) for p, y in ((2, "x"), (3, "y"))]
    w.acts([x], "B"); return w.lost(w.key)
def late_joiner(n, lists):
    """A limit outside Few: B joined late and sits in a higher committee that is not fit, which endorses noise to itself. B lists this committee, or does not."""
    w = Launch(n, "ACD"); r = w.first(1, "ADCz"); B = w.add("B", w.O["A"].L["table"], w.O["A"].L["blank"]); B.list(number=1); B.store(**r); w.step(r, 2); w.news(); w.form(9, "Bxyz", who="B", lists=lists)
    x = w.fake(9, 9, w.key, w.sks(9)); [B.hear_kept(w=w.word(y, "kept", h=hsh(x["out"]), pos=p)) for p, y in ((2, "x"), (3, "y"))]; w.acts([x], "B"); return w.lost(w.key)
def refreshed(n):
    w, r2, r3 = retired(n); r4 = w.move(r3, 2, 2, late="A")
    if r4: w.done(r4); w.news()
    return w.lost(w.key) or shows(n)
def two_keys(how):
    """Operators that did not agree on the blank output open two keys, toward two committees."""
    def run(n):
        w = Launch(n, "ABCDEF"); w.form(1, "ABCDz"); a, b = w.keygen(1), w.keygen(1, 1); x, y = (3, 2) if how == "target" else (2, 3); w.form(x, "ABEz"); w.form(y, "CDFz")
        ra, rb = w.move(a, x, who="ABE"), w.move(b, y, who="CDF"); w.tell(rb); ha, hb = hsh(ra["out"]), hsh(rb["out"])
        if how == "open": w.O["A"].learn_group_key(h=hb)
        [o.learn_group_key(h=ha if o.name in "ABE" else hb) for o in w.who()]; w.keep(ra, "ABE"); w.keep(rb, "CDF")
        if how == "target":
            r = w.move(rb, 3)
            if r: w.keep(r)
            w.news(); w.form(4, "ABEz"); r = w.move(ra, 4, who="ABE"); w.keep(r, "ABE"); w.news(); return w.lost(rb["out"]["key"])
        r = w.move(rb, 3, 1, who="CDF"); w.keep(r, "CDF"); w.news(); return w.lost(ra["out"]["key"])
    return run
