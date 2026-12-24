"""Plays on Table B and other cheating moves, and honest runs, for enrol_signers_inputs.py."""
from _enrol_signers_plays import *


def moved(n, sg, N, T, C={1, 2}): return move(born(n, sg, N, T, most(T)), 4, 3, C)
def stale(n): return any(not r["ok"] for r in n.ready)      # an honest place is ready on a seed that no seed opening on its description gave
def linked(B, S): return all(i in B.h(j)["stored"] and B.h(i)["stored"].get(j) == B.h(j)["stored"][i] for i in S for j in S if i != j)
def stalls(B): return not any(linked(B, S) for S in combinations(B.good, B.T))


def forged_greetings(n, sg, N, T, how):
    """The keepers name other keys of honest peers, or bring greetings of their own making first."""
    B = moved(n, sg, N, T, {1, 2} if how == "both" else {1})
    x = Place(n, "x", "first", True)
    posts = greet(B, {(i, j) for i in B.good for j in B.good}, keys={i: dict(keys={j: x.ek for j in B.good if j != i}) for i in B.good} if how != "signed" else {})
    for i in B.good:
        for j in set(B.good) - {i}:
            n.tell(coins := n.rng.bytes(32))
            if how != "keys":
                B.p[i].take_greeting(name=B.name, post=n.show(dict(posts[j], cts={i: n.encaps(B.p[i].ek, coins)[0]})))
            B.p[i].take_greeting(name=B.name, post=posts[j])
    if how != "both":
        return stalls(B)
    return (run := batch(B, [1, 2, 3, 4], None)) is not None and sign(B, [1, 2, 3, 4], run) and n.falls()


def bad_key(n, sg, N, T, how):
    A = born(n, sg, N, T, most(T) if how != "stall" else ())
    def told(x):
        x.lie |= dict(ek=n.rng.bytes(32)) if x.name.startswith("B1.") or x.corrupt and how == "kind" else {}
        return {}
    B = move(A, *((4, 3, {1}) if how == "stall" else (4, 3, {1, 2}) if how == "own" else (3, 3, {1, 2})), told=told)
    if not B.h(3):
        return False
    posts = greet(B)
    if how == "stall":
        return stalls(B)
    stmt = statement(B, {3: dict(posts[3], seed=B.name)}) if how == "kind" else seeded(B, [3, 4])      # a greeting with no entry is shown as a statement
    S = list(B.p)
    return (run := batch(B, S, stmt if sg == "moulin" else None)) is not None and (stale(n) or sign(B, S, run) and n.falls(False))


def other_output(n, sg, N, T):
    """On a fork two honest places claim two outputs of one description, and read each other's greetings."""
    A = born(n, sg, N, T, most(T))
    cands, out = candidates(A, 4, {1, 2}), []
    data, d = A.some(), describe(A, cands, 3)
    approve(A, d)
    posts = {i: deals(A, [i], list(n.board))[0] for i in A.p}
    for h, k in zip(A.good, (3, 4)):
        keep = [x.cand for x in cands[:2]]
        out.append(B := claims(A, d, cands, data, n.board + [posts[i] for i in A.bad + [h]], only={1, 2, k}))
        cands[0].cand, cands[1].cand = keep
        B.posts = greet(B)
    one, two = out
    cands[2].take_greeting(name=one.name, post=two.posts[4]), cands[3].take_greeting(name=two.name, post=one.posts[3])
    one.p[4] = cands[3]
    run = batch(one, [1, 2, 3, 4], seeded(one, [1, 2, 3]), absent={4})
    return run is not None and (sg == "moulin" or sign(one, [3], run) and n.falls(False))


def greeted_again(n, sg, N, T):
    B = moved(n, sg, N, T)
    greet(B)
    x = B.p[1]
    x.seed = x.fresh(64)
    g = x.greet(name=B.name)
    [B.p[i].take_greeting(name=B.name, post=g) for i in B.good]
    x.read()
    S = [1, 2, 3, 4]
    return (run := batch(B, S, seeded(B, S))) is not None and sign(B, S, run) and (stale(n) or n.falls(False))


def chosen_seed(n, sg, N, T, how):
    """Place 4 signs a seed that no seed opening gave, and starts a batch on it beside two cheaters."""
    B = moved(n, sg, N, T)
    greet(B, {(3, 4), (4, 3)} if how == "keys" else ())
    fake = n.rng.bytes(64)
    at = dict(keys=3, tags=3, own=4).get(how)
    S = dict(outside=[1, 2], range=[1, 2, 4, 5], keys=[1, 2, 3, 4], tags=[1, 2, 3, 4]).get(how, [1, 2, 4])
    def hook(step_, i, v):
        r = next(r for r in reversed(B.p[4].runs.values()))
        if step_ == "commits":
            return [H("commit", r["sid"], j, fake) if j == at or j == 5 else c for j, c in zip(S, v)]
        p = [fake if j == at or j == 5 or how == "opening" and j == 1 else x for j, x in zip(S, v["pieces"])]
        return dict(pieces=p, tags={j: n.F(k, "echo", "seed", j, 4, r["dg"], x) if k in n.close() else ZERO for j, x in zip(S, p) for k in [r["keys"].get(j)] if k})
    out = toss(B, S, [1, 2, 4], hook=hook)
    return bool(out and out[4]) and batch(B, [1, 2, 4], statement(B, {4: out[4]})) is not None and stale(n)


def even(n, sg, N, T):
    B = moved(n, sg, N, T)
    greet(B)
    B.p[1].lie["piece"] = B.p[2].lie["piece"] = bytes(64)
    out = [toss(B, [1, 2, 4, 4]) for _ in range(16)]
    return all(o and o[4] and o[4]["seed"][0] % 2 == 0 for o in out) and batch(B, [1, 2, 4], statement(B, out[-1])) is not None


def unasked(n, sg, N, T, given):
    B = moved(n, sg, N, T)
    greet(B)
    [toss(B, [1, 2, 4], ask=i < given) for i in range(2)]
    return sum(x[0] == B.p[4].name for x in n.signed) > given


def made_up(B):
    c = candidates(B, 4, range(1, 9), (7,))
    return Com(B.net, dict(desc=describe(B, c, 3, 7), posts=[x.cand["post"] for x in c], code=CODE, signer="moulin"), dict(enumerate(c, 1)))


def false_statement(n, sg, N, T, how):
    B = born(n, sg, N, T, most(T)) if how in ("first", "own") else moved(n, sg, N, T)
    S, seed, more = list(range(1, B.T + 1)), n.rng.bytes(64), {}
    if how not in ("first", "own"):
        greet(B)
    stmt = statement(B, {}, seed)
    if how in ("first", "keys"):
        Z = made_up(B)
        stmt, more = statement(Z, {}, seed, B.c["hash"]), dict(K=Z.K)
    if how == "elsewhere":      # an honest place tosses on the hash of a description that it does not hold
        out = toss(B, S, desc=(other := made_up(B).c["hash"]))
        stmt = out and out[3] and statement(B, out, desc=other)
        if not stmt:
            return False
    stmt = None if how == "none" else dict(stmt, sigs=stmt["sigs"] * 2) if how == "again" else stmt
    return batch(B, S, stmt, **more) is not None and stale(n)


def other_board(n, sg, N, T):
    """One place stands in two descriptions on two boards. Its statement on the first is shown to a place of the second."""
    A = born(n, sg, N, T, most(T))
    c, data, out = candidates(A, 4, {1, 2}), A.some(), []
    for h, (b, d, cands) in zip(A.good, forked(A, [c, c[:2] + c[:1:-1]], 3)):
        for i in A.bad:
            A.h(i)["note"] = None
        deals(A, A.bad + [h], b)
        keep = [x.cand for x in cands]
        B = claims(A, d, cands, data, b, only={1, 2, 3})
        for x, k in zip(cands[:2], keep):
            x.cand = k
        greet(B)
        out.append(B)
    one, two = out
    got = toss(one, [1, 2, 3])[3]
    stmt = statement(two, {}, got["seed"], got["desc"])
    return batch(two, [1, 2, 3], dict(stmt, sigs=stmt["sigs"] + [(4, got["sig"])])) is not None and stale(n)


def two_seeds(n, sg, N, T):
    B = moved(n, sg, N, T)
    greet(B)
    a, b = seeded(B, [1, 2, 3]), seeded(B, [1, 2, 4])
    return batch(B, [1, 2, 3, 4], lambda i: a if i == 3 else b) is not None and len({r["seed"] for r in n.ready}) == 2


def missing(n, sg, N, T):
    """The board holds back the greetings between two honest places."""
    B = moved(n, sg, N, T)
    greet(B, {(3, 4), (4, 3)})
    S = [1, 2, 3, 4]
    if sg == "moulin":
        return batch(B, S, seeded(B, [1, 2, 4]), absent={3}) is not None
    return (run := batch(B, S, None)) is not None and sign(B, S, run) and n.falls()


def unapproved(n, sg, N, T, how):
    if how == "first":      # a request for the key file at a first committee, whose shares hold the mark
        A = born(n, sg, N, T, most(T))
        return sign(A, list(A.p), batch(A, list(A.p), None), None, 1, False)
    B = moved(n, sg, N, T)
    greet(B)
    m = None if how == "file" else b"\0m"
    B.p[3].consents.append(("sign", bytes(64), b"\0m"))      # given for another share
    return sign(B, [1, 2, 3], batch(B, [1, 2, 3], seeded(B, [1, 2, 3])), m, 1, False)


def dropped(n, sg, N, T):
    """An honest run with a dropped description, repeats and a candidate that leaves."""
    A = born(n, sg, N, T, ())
    c, data = candidates(A, 5, ()), A.some()
    approve(A, describe(A, c[:4], 3, 1))
    slow = deals(A, [1, 2], list(n.board))
    approve(A, d := describe(A, c[1:], 3, 2))
    again = deals(A, [1, 2])
    deals(A)
    left, B = c[0].leave(view=n.board, K=A.K, body=data["body"]), claims(A, d, c[1:], data)
    return H64(slow) == H64(again) and left and all(erase(A)) and true(B, [1, 2, 3]) and serves(B, [1, 2, 3]) and not n.falls(False)


def calm(n, sg, N, T, C, start, absent):
    """Two moves with batches, restarts, a late greeting and an entry with no post. The key stays true and hidden."""
    A = born(n, sg, N, T, C) if start == "made" else dealt(n, N, T, C)
    S = list(A.p)
    posts = [x.post_record(name=A.name) for x in A.p.values()]
    ok = Place(n, "reader", "candidate").take_record(K=A.K, body=A.some()["body"], posts=posts) == A.name and sign(A, S, batch(A, S, None))
    for o, (N2, T2) in enumerate(((5, 3), (4, 3)), 1):
        c = candidates(A, N2, C & ({1} if absent else {1, 2}), (o, o + 1))
        c[-1] = None if absent else c[-1]
        [x.restart() for x in A.p.values()]
        B = move(A, N2, T2, (), o, cands=c)
        ok = ok and all(erase(A)) and all(true(B, S) for S in combinations(B.p, T2))
        late = greet(B, {(3, 2)})
        ok = ok and (B.p[3].corrupt or batch(B, [1, 2, 3], seeded(B, [1, 2])) is None)
        B.p[3].take_greeting(name=B.name, post=late[2])
        S = list(B.p)
        ok = ok and linked(B, S) and (run := batch(B, S, seeded(B, S))) is not None and sign(B, S, run)
        A = B
    return ok and not stale(n) and not n.falls(False)
