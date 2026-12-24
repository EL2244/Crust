"""Limits of the duties on imports of Nunatak (proofs/nunatak.md, section 6, Limits, and specs/nunatak.md, section 7), played on the hosts and owners of nunatak_hosts_inputs.py.

Run:  python3 nunatak_hosts_limits.py   (seconds)

All rules of the tables are kept, but for one in the play unseen. Each play brings an event that the duties exclude or a move that they do not stop, and its control is the same course without it.
c is the number of the cheater, where a play has one. A holder that has left may be read. Hashes, signatures, KEM and signing are the ideal ones of that toy.
A snapshot holds disk and memory of the owner. The counter lies outside it and runs on.
"""
import copy
import sys

from _nunatak_hosts_net import *


class Paused(Exception):
    pass


def state(O): return copy.deepcopy({k: v for k, v in vars(O).items() if k not in ("net", "counter", "copies", "given", "log", "told")})


def inside(O, act, write):
    """Runs an act up to its first write and takes a snapshot there. It gives the call that resumes the snapshot."""
    held = []
    def stop(*a):
        del vars(O)[write]
        held.append(state(O))
        raise Paused
    setattr(O, write, stop)
    try:
        act()
    except Paused:
        O.disk = copy.deepcopy(held[0]["disk"])
    def resume(rest):
        vars(O).update(held[0])
        rest()
        O.close()
    return resume


def between(O):
    held = state(O)
    return lambda rest: (vars(O).update(held), rest())


def void(A, O, backup, B):
    """The owner restarts and voids, or a backup takes the place of a paused machine and is mended. B is the next list. It gives the disk that is now in use."""
    if backup:
        A.n.notes = True
        O.load(O.backup()), B.mend(O)
    else:
        O.restart(), O.void(), B.give(O)
    B.orders(O)
    return O.disk


def erases(n, c, how):
    """The owner has three reports and stops before it erases. The holders then erase on its orders, and the old state runs on.
    A snapshot overwrites the disk in use. The disk of a backup stays beside the paused machine, whose end reaches it as one of the copies or does not."""
    A, O = born(n, c)
    A.receipts(O, A.ready(O)[0])
    resume, rest = (inside(O, O.finish, "erase"), O.erase) if "inside" in how else (between(O), O.finish)
    disk = void(A, O, "backup" in how, A)
    resume(rest)
    if "backup" not in how or "reached" in how and O.disk["key"] is None:
        disk.clear()
    return gone(A, O) and not held(n, O.pk, O.key[0], disk)


def hands(n, c, how):
    """The old state hands the split again that a void has ended, also to an honest holder that has erased and left."""
    A, O = born(n, c)
    v = A.good[0]
    A.ready(O)
    rest = lambda: O.disk.update(hand=dict(num=O.number(), receipts=[H(k, b) for k, b in zip(O.keys, O.live()["bytes"])], sent=set(), reports={}))      # the rest of hand
    resume, rest = (inside(O, O.hand, "number"), rest) if "inside" in how else (between(O), O.hand)
    B = moved(A, O, [v], give=False)
    void(A, O, "backup" in how, B), B.start(O)
    assert not A.h[v].shares
    resume(rest)
    (m := A.string(O, v)) and A.h[v].take(**m)
    A.h[v].read()
    return shows(O)


def only(n, c, late):
    """A fault in the owner's copy of the key, after the orders or before the void."""
    A, O = born(n, c)
    A.ready(O)
    late and (O.void(), A.orders(O))
    O.disk["key"] = (Lin(0), Lin(0))
    O.void(), A.orders(O), A.course(O)
    return gone(A, O)


def stuck(n, c, how):
    """Two holders leave. They do not report, or they report and no longer answer after a mend."""
    A, O = born(n, None)
    A.ready(O), O.void()
    B = moved(A, O, others(c))
    if how == "left":
        return not B.course(O, reach=B.h) and O.whole()
    B.orders(O), B.ready(O)
    O.counter += 1
    O.restart()
    return not B.course(O, reach=B.h if how == "mended" else None) and O.whole() and not B.alive(O.pk)


def crashed(n, c, inside):
    """A crash after the counter is raised and before the write, or between acts. True if the import takes a second split."""
    A, O = born(n, c)
    A.ready(O)
    O.counter += inside
    O.restart()
    return A.course(O) and len(O.log) == 2


def fallen(n, c, later):
    """An outsider keeps its list over a void. Both honest holders erase and leave, and fall later or do not."""
    A, O = born(n, c)
    sid, X = A.ready(O)[1], A.outsider(("import", O.vk), tr=O.tr)
    O.void(), A.orders(O, [A.h[i] for i in A.good])
    string, x = X.ask(), A.h[c].shares[sid]
    [A.h[i].read() for i in A.good if later]
    said = {i: h.seal(h.body(dict(x, i=i), string, 2), X.me) if h.corrupt else h.report(sid=sid, string=string, to=X.me) for i, h in enumerate(A.h)}
    return bool(X.take_key(reports={i: r for i, r in said.items() if r})) and not A.alive(O.pk)


def picked(n, c, runs):
    """One job serves each run. True if the network can have an outsider take either of two keys."""
    A = ring(n, c)
    names = A.jobs()
    sids = [A.run(names) for _ in range(runs)]
    [A.clear(sid) for sid in sids]
    return len({repr(A.taken(A.outsider(("generated",)), sid)) for sid in sids} - {"None"}) == 2


def crowded(n, c, count):
    """Strangers send orders, each under a key of its own. They erase nothing, and the host keeps a last number for each."""
    A, O = born(n, c)
    A.ready(O)
    V = A.h[A.good[0]]
    [V.order(**stranger(A).signed(V.ik, O.tr, 0, 1)) for _ in range(count)]
    return len(V.last) == 21


def broken(n, c, hole):
    """One value in the store of an honest host changes."""
    A, O = born(n, c)
    sid = A.ready(O)[1]
    if hole:
        A.h[A.good[0]].last[O.vk, O.tr] = 0
    return not A.sign(sid, "m", A.good) and not A.sign(sid, "m", (A.good[0], c))


def lingering(n, c, withheld):
    """The cheater stays on the list and withholds its report of erasure. True if nothing signs until it is replaced."""
    A, O = born(n, c)
    A.ready(O), O.void(), A.give(O)
    if A.course(O, reach=[A.h[i] for i in A.good] if withheld else None) or A.alive(O.pk):
        return False
    O.void()
    B = moved(A, O, [c])
    return B.course(O, reach=B.h)


def withheld(n, c, held):
    """An honest holder leaves, the network keeps the order from it, and the cheater reports an erasure."""
    A, O = born(n, c)
    V = A.h[A.good[0]]
    A.ready(O), O.void()
    B = moved(A, O, [A.good[0]])
    held or B.orders(O, [V])
    return B.course(O, reach=B.h) and (V.read() or shows(O))


def broadcast(n, c, false):
    """The network shows one honest holder another first message of the other. True if the run fails, a second run finds no bytes, and a new handing ends."""
    A, O = born(n, c)
    v, w = A.good
    A.start(O), A.expect(O), A.hand(O)
    name = O.vk, O.tr
    b0 = {i: n.show(h.begin(name=name)) for i, h in enumerate(A.h)}
    seen = {i: {j: (n.rng.bytes(32), b0[j][1]) if false and (i, j) == (v, w) else b0[j] for j in others(i)} for i in range(3)}
    bd = {i: h.bind(rid=b0[i][0], b0=seen[i]) for i, h in enumerate(A.h)}
    stopped = not all([h.open(rid=b0[i][0], bd={j: bd[j] for j in others(i)}) for i, h in enumerate(A.h)])
    return stopped and not A.run(O) and bool(A.hand(O) and A.run(O))


def silent(n, c, to):
    """The cheater withholds its reports from the owner, from both peers, from one peer, or from the owner and its operator. It still deals."""
    A, O = born(n, c)
    v, w = A.good
    A.start(O), A.expect(O)
    num = A.hand(O)
    sid = A.run(O)
    for i in range(3):
        string, left = A.h[i].question(sid=sid), {"peers": (v, w), "one peer": (w,)}.get(to, ())
        A.h[i].clear(sid=sid, reports=A.reports(sid, string, A.h[i].ik, [j for j in others(i) if j != c or i not in left]))
    if to == "one peer":
        return A.h[v].shares[sid]["cleared"] and not A.h[w].shares[sid]["cleared"]
    A.receipts(O, num, A.good if to in ("owner", "operator", "shown") else range(3))
    if end(O):
        return False
    signs, word = A.sign(sid, "m", A.good), O.retire(num=num, known=A.known(O, num)[:2 if to == "operator" else 3])
    return signs and bool(word) if to == "owner" else signs == (to != "peers") and not word and O.whole()


def unseen(n, c, how):
    """A slip of the owner's machine seals the bytes of another number for the cheater, in the first handing or in the retry. The test of the sealed bytes is dropped, but for the control."""
    how == "tested" or n.drop.add("sealed bytes")
    A, O = born(n, c)
    C, name, slip = A.h[c], (O.vk, O.tr), {c: (c + 1) % 3}
    A.start(O), A.expect(O), O.slip.update(slip if how == "first" else {}), A.hand(O)
    own = C.wait[name]["bytes"]
    O.slip.update({} if how == "first" else slip)
    num = A.hand(O, A.good)
    if m := A.string(O, c):
        key = n.unseal(n.decaps(C.hands[m["e"]]["dk"], m["ct"]), m["box"])["key"]
        C.take(**m)
        how == "retry" and C.wait[name].update(bytes=own, receipt=H(key, own))
    sid = A.run(O)
    sid and (A.clear(sid), A.receipts(O, num))
    return shows(O) and end(O)


def thief(n, c, early):
    """The key of the owner's links is read, before the end or after it, and signs orders."""
    A, O = born(n, c)
    A.receipts(O, A.ready(O)[0])
    T = copy.copy(O)
    early or end(O)
    T.disk = dict(lsk=O.disk["lsk"], links=dict(A.table))
    T.disk["lsk"] and [h.order(**T.signed(h.ik, O.tr, 99, 99)) for h in A.h]
    end(O)
    return gone(A, O)


def second(n, c, named):
    """A second owner with pk alone imports first. The callers have named it for this key, or only for its own."""
    A, O = born(n, None)
    Z = stranger(A)
    A.expect(Z, tr=O.tr if named else None)
    forge(A, Z, O.pk), A.hand(Z), A.run(Z)
    return not A.course(O)


ROWS = (("a snapshot resumed inside the end erases the only copy of the key; resumed between acts", erases, "inside", "between"),
        ("a paused machine wakes after a backup took its place, and its end reaches the disk of the backup: the same; paused between acts", erases, "inside backup reached", "between backup reached"),
        ("the same; its end does not reach this disk", erases, "inside backup reached", "inside backup"),
        ("a snapshot resumed inside a handing hands a void split again, and the key shows; resumed between acts", hands, "inside", "between"),
        ("a paused machine does the same; paused between acts", hands, "inside backup", "between backup"),
        ("a fault in the owner's copy after the orders loses the key; before the void", only, True, False),
        ("two holders leave with no report, and no split follows; after a mend they answer", stuck, "left", "answer"),
        ("after a mend two former holders no longer answer, and the key stays with the owner alone; they answer", stuck, "mended", "answer"),
        ("a crash between the counter and the write costs a new split; between acts", crashed, 1, 0),
        ("holders that left fall, and an outsider takes the key from a list that has erased; they do not fall", fallen, True, False),
        ("the network picks which key of a list an outsider takes; one run", picked, 2, 1),
        ("20 orders from strangers take 20 more last numbers; no order", crowded, 20, 0),
        ("a host whose store fails its test serves no signature; no fault", broken, True, False),
        ("a cheater that never reports to the owner keeps the key there until a word retires it, and the others sign; it reports", silent, "owner", "nobody"),
        ("a holder that is silent to the operator too bars the retirement; it shows its share to the operator", silent, "operator", "shown"),
        ("a cheater that reports to the owner alone stops the end, the word and signing; it reports to all", silent, "peers", "nobody"),
        ("a cheater that reports to one peer keeps the other from its share; it reports to all", silent, "one peer", "nobody"),
        ("a cheater that stays and withholds its report of erasure stops signing until it is replaced; it reports", lingering, True, False),
        ("an order kept from a holder that leaves: the import ends, and the old split gives the key; the order arrives", withheld, True, False),
        ("a false first message costs a new handing; the true one", broadcast, True, False),
        ("bytes of another number in a retry give the key, and all reports pass; the owner tests what it sealed", unseen, "retry", "tested"),
        ("the same in the first handing, once the retry has come; the owner tests what it sealed", unseen, "first", "tested"),
        ("the key of the owner's links erases the shares, and the key is lost; read after the end", thief, True, False),
        ("a second owner that the callers name bars the true import; not named", second, True, False))

if __name__ == "__main__":
    good = True
    for text, play, event, control in ROWS:
        a, b = (sum(bool(play(Land(c), c, how)) for c in range(3)) for how in (event, control))
        good &= (a, b) == (3, 0)
        print("%s  %s: %d of 3, %d of 3" % ("ok  " if (a, b) == (3, 0) else "not ok", text, a, b))
    sys.exit(0 if good else 1)
