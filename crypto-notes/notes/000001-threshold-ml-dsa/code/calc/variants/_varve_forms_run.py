"""The log, the game's counts and the honest runs for the forms of Varve."""
from _varve_forms_party import *


def bundle(net): return dict(sk=net.rng.bytes(32), sec=net.rng.bytes(64))


def read(net, p, counted=True):
    """The adversary reads a machine. The game counts it."""
    net.show([p.disk, {k: v for k, v in p.mem.items() if k != "next"}])
    if counted:
        net.C |= {p.me} if "seed" in p.mem else set()
        for S in net.S.values():
            S.add(p.me)


def seat(net, N, form, bad=(), kind=Member, **more):
    disks = {j: dict(bundle=bundle(net)) for j in range(1, N + 1)}
    dsc = dict(form=form, chain=1, epoch=1, attempt=0, keys={j: net.public(d["bundle"]) for j, d in disks.items()}, **more)
    return start(net, {j: kind(net, dsc, j, d, j in bad) for j, d in disks.items()})


def start(net, ps):
    for p in ps.values():
        p.start()
        if p.corrupt:
            read(net, p)
            net.C.add(p.me)
    return ps


def session(net, ps, log=None, view=None, edit=None, first="join", last="sign"):
    """Each step in turn. view gives what the log shows to a party, and edit may change, add or drop what a party posts."""
    log = [] if log is None else log
    for name in ORDER[ORDER.index(first):ORDER.index(last) + 1]:
        new = []
        for j, p in ps.items():
            if name == "keys" and p.form != "turned":
                continue
            out = p.join() if name == "join" else getattr(p, name)(view=view(name, j, log) if view else log)
            out = edit(name, j, out, new) if edit else out
            new += [x for x in (out if isinstance(out, list) else [out]) if x]
        log += net.show(new)
    return log


def fixed(net, ps, log):
    """The table that honest voters accept, or None."""
    for p in ps.values():
        for root, t in p.disk.get("tables", {}).items():
            if all(voter(q, root, t, log) for q in ps.values() if not q.corrupt):
                return t


def voter(q, root, t, log):
    try:
        q.tested(t)
    except Refused:
        return False
    return q.root(t) == root and q.certified(root, log)


def vote(net, p, t, row):
    net.S[row].add(p.me)
    return net.show(p.field(table=t, row=row))


def closed(net, p, row): return len(net.C) <= p.f and len(net.S[row] | net.C) < p.T


def shows(net, ps, t, row=0, spare=()):
    """Honest parties outside spare vote while the row stays closed. True if the seed then shows."""
    if not t:
        return False
    for p in ps.values():
        if p.me not in spare and len(net.S[row] | net.C | {p.me}) < p.T:
            vote(net, p, t, row)
    return closed(net, p, row) and net.opens(net.secret_of(t["head"], row))


def quiet(late): return lambda name, j, out, new: None if j in late.get(name, ()) else out
def few(N): return tuple(range(1, (N - 1) // 3 + 1))


def sound(net, ps, t):
    """Each honest party has a field, all sets of T give one value, and it stays hidden up to T - 1."""
    if not t or shows(net, ps, t, 1):
        return False
    one = next(iter(ps.values()))
    for row in range(ROWS):
        fields = {j: vote(net, p, t, row) for j, p in ps.items() if j in one.vk}
        sets = [dict((j, fields[j]) for j in c) for c in combinations(fields, one.T)]
        if {one.opened(table=t, row=row, fields=c) for c in sets} != {net.val(net.secret_of(t["head"], row))}:
            return False
    return net.opens(net.secret_of(t["head"], 1))


def calm(net, N, form, bad, late):
    ps = seat(net, N, form, bad)
    return sound(net, ps, fixed(net, ps, session(net, ps, edit=quiet(late))))
