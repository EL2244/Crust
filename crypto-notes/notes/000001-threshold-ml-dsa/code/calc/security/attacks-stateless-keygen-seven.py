"""Key generation for the stateless signers among four to seven parties: three rules of proofs/stateless-keygen.md, section 6, each dropped.

Run: python3 attacks-stateless-keygen-seven.py   (under a minute)
The coordinator lies, and f parties are corrupt. _stateless_reshare.py says what is real and what is ideal.
"""
from _stateless_reshare import *


def first_point(K, lst, v, y, false):
    """y is the first point of step 7 at the honest party v, on seeds that are those of false on some sets of cheaters. The others finish the key.
    Their points give the true point at v. The difference is 2 d a(v) plus known terms, so a(v), each a and the key follow."""
    n, others, kd0 = K.net, [k for k in K.all if k != v], kd0_of(K, lst)
    run_ = K.make(lst, K.commits(lst, others), 0, who=others)
    n.key, fin = held_key(K), K.stored()[others[0]]

    def compute():
        if y is None:
            return None
        mine = {c: K.P[c].holds(lst, K.items[c])[3] for c in K.C}
        true = {A: k for S in mine.values() for A, k in S.items()}
        u, w = (shares(n, K.p, S, kd0, 0, K.x(v)) for S in ({A: true[A] for A in false}, false))
        point, d = n.read(K.pts(K.call("one", others[:2 * K.f + 1], dict(lst=lst, x=0))), K.x(v)), (w["a"] - u["a"]) % Q
        a = (y - point - d * d - (w["one"] - w["a"] ** 2) + (u["one"] - u["a"] ** 2)) % Q * power(2 * d % Q, Q - 2) % Q
        return key_from(n, n.read([(K.x(v), a)] + [(K.x(c), shares(n, K.p, S, kd0, 0, K.x(c))["a"]) for c, S in mine.items()], 0), run_["o3"])
    return the_key(n, fin, compute)


def two_tables(net, N, f):
    """The dealer c signs two tables. Party v marks a list with the second, and is asked for step 7 on a list with the first, with no item of c."""
    K = Com(net, N, f, top(N, f)).greet()
    c, v, me = min(K.C), K.good[-1], ("new", min(K.C))
    one, first = K.lst(K.good[:f] + [c]), K.items
    held = K.P[c].gather(one, first[c])[2]
    K.P[c].b = lambda A: K.P[c].F("b", A, "second")
    deals = {j: ask(K.P[c], "deal", hello=bare(K.h[j]), ek=K.h[j]["keys"][me]) for j in K.good}
    other = {A: K.P[c].b(A) for A in sets(K.p) if c in A}
    del K.P[c].b
    two = [h if h["i"] != me else deals[v]["head"] for h in one]
    K.items = {j: [m for m in first[j] if m["i"] != me] + [deals[j]] for j in K.good}
    assert K.each("commit", [v], lst=two, cert=K.cert(two, K.accepts(two, K.good)))[v]
    K.items = dict(first) | {v: [m for m in first[v] if m["i"] != me]}
    y = K.call("one", [v], dict(lst=one, x=0)).get(v)
    false = {A: H((kd0_of(K, one), A), [other[A] if h["i"] == me else held[h["i"], A] for h in one if h["i"][1] in A]) for A in other if v in A}
    return first_point(K, one, v, y, false)


def newer_seed(net, N, f):
    """The listed party v draws anew and is forwarded the bytes of one honest holder g. It lacks its own bytes of the sets that omit g."""
    K = Com(net, N, f, top(N, f)).greet()
    (v, g), lst = K.good[:2], K.lst(K.all[:f + 1])
    held, me = {k: b for c in K.C for k, b in K.P[c].gather(lst, K.items[c])[2].items()}, ("new", v)
    K.P[v].lose(True)
    K.items[v] = []
    K.greet([v]), K.forward(lst, v, [g])
    y = K.call("one", [v], dict(lst=lst, x=0)).get(v)
    for c in K.C:      # the cheaters open the deal of the new draw
        m = K.items[c][-1]
        body = net.unseal(net.decaps(K.P[c].seed(me), m["item"]["ct"]), m["item"]["box"], K.pid, me, ("new", c), m["item"]["hk"], "deal", H(m["T"]))
        held.update({(me, A): b for A, b in zip([A for A in sets(K.p) if v in A and c in A], body) if g not in A})
    false = {A: H((kd0_of(K, lst), A), [held[h["i"], A] for h in lst if h["i"][1] in A]) for A in sets(K.p) if v in A and g not in A}
    return first_point(K, lst, v, y, false)


def other_order(net, N, f):
    """The list holds the f cheaters and one honest dealer, so the hidden seed has one contribution. Party v is asked for step 7 with the dealers in reverse order."""
    K = Com(net, N, f, top(N, f)).greet()
    lst, v = K.lst(K.good[:1] + sorted(K.C)), K.good[-1]
    y = K.call("one", [v], dict(lst=lst[::-1], x=0)).get(v)
    assert y is not None
    return first_point(K, lst, v, y, {A: k for c in K.C for A, k in K.P[c].holds(lst[::-1], K.items[c])[3].items() if v in A})


def other_layout(net, N, f):
    """On the same list, the honest dealer i is asked to forward to j with the dealers in reverse order. If the bytes miss their hashes, j complains and shows the seed
    of its key for i, which opens the deal of i, and so the hidden seed."""
    K = Com(net, N, f, top(N, f)).greet()
    lst, (i, j) = K.lst(K.good[:1] + sorted(K.C)), K.good[:2]
    me = ("new", i)
    m = ask(K.P[i], "forward", lst=lst[::-1], items=K.items[i], hello=bare(K.h[j]), ek=K.h[j]["keys"][me])
    grief = ask(K.P[j], "accept", lst=lst, items=K.items[j] + [m]).get("complaint")
    run_ = K.make(lst, K.commits(lst, K.all))
    net.key, kd0 = held_key(K), kd0_of(K, lst)

    def compute():
        if not grief:
            return None
        d = next(x for x in K.items[j] if x["i"] == me)
        body = net.unseal(net.decaps(grief["seed"], d["item"]["ct"]), d["item"]["box"], K.pid, me, ("new", j), d["item"]["hk"], "deal", H(d["T"]))
        held = {k: b for c in K.C for k, b in K.P[c].gather(lst, K.items[c])[2].items()} | {(me, A): b for A, b in zip([A for A in sets(K.p) if i in A and j in A], body)}
        return ending(net, K.p, {A: H((kd0, A), [held[h["i"], A] for h in lst if h["i"][1] in A]) for A in sets(K.p)}, kd0, 0, 0, run_["o"])[2]
    return the_key(net, K.stored()[i], compute)


def in_use(K, run_):
    """The caller's test at first use: 2f + 1 final signatures on one key. The judge also asks that the shares of the honest signers give this key."""
    who = [k for k, v in run_.get("finals", {}).items() if v and k in K.good]
    if not who:
        return None
    fin = K.stored()[who[0]]
    on = (fin["kd"], H(fin["rho"], fin["t"]))
    count = sum(K.net.signed(K.p, ("new", k), v, "final", *on) for k, v in run_["finals"].items() if v)
    s1 = K.net.read([(K.x(k), K.P[k].disk["final"]["share"]) for k in who][:K.f + 1], 0)
    return public_key(fin["rho"], fin["t"]) if count > 2 * K.f and len(who) > K.f and forges(fin["rho"], fin["t"], s1) else None


def second_list(net, N, f, last=False):
    """Q - f honest parties and the cheaters commit to a first list. The first f + 1 honest parties finish it, or the last f + 1. The others that committed miss part B
    and are repaired. All parties are then asked to commit to a second list."""
    K = Com(net, N, f, top(N, f)).greet()
    one, two, C, q = K.lst(K.all[:f + 1]), K.lst(K.all[1:f + 2]), sorted(K.C), quorum(N, f) - f
    certs, ends = [K.cert(l, K.accepts(l, K.all)) for l in (one, two)], K.good[-f - 1:] if last else K.good[:f + 1]
    commits = sigs(K.each("commit", K.good[:q] + C, lst=one, cert=certs[0]))
    first = K.make(one, commits, who=ends + C)
    keys, mended_ = [in_use(K, first)], [k for k in K.good[:q] if k not in ends]
    assert mended_ and all(ask(K.P[k], "repair", lst=one, items=K.items[k], commits=commits, finals=sigs(first["finals"]), x=0, o=first["o"]) for k in mended_)
    [K.P[c].disk.pop(w, None) for c in C for w in ("mark", "commits", "final")]
    commits = sigs(K.each("commit", K.all, lst=two, cert=certs[1]))
    keys.append(in_use(K, K.make(two, commits, who=K.good[q:] + mended_ + C)))
    assert keys[0]
    return keys[1] is not None and keys[0] != keys[1]


both_ = [(4, 1), (7, 2)]
print("Moves at N = 4 and 7")
table([("event", "a dealer with two tables, bytes from a mark", ["stored bytes"], two_tables, both_),
       ("control", "the same", [], two_tables, both_),
       ("event", "a listed party fills bytes from a newer seed", ["own bytes"], newer_seed, both_),
       ("control", "the same", [], newer_seed, both_),
       ("event", "step 7 with the dealers in another order", ["dealer order"], other_order, both_),
       ("control", "the same, which the party answers with its true point", [], other_order, both_),
       ("event", "a forward with the dealers in another order", ["dealer order"], other_layout, both_),
       ("control", "the same, which draws no complaint", [], other_layout, both_)], ranks=False)
print("A second list for one purpose")
table([("event", "N = 6, f = 1, a final state takes the place of the mark", ["final binds", "mark kept"], second_list, [(6, 1)] * 2),
       ("control", "N = 6, the final state binds", ["mark kept"], second_list, [(6, 1)]),
       ("control", "N = 6, the mark stays", ["final binds"], second_list, [(6, 1)]),
       ("control", "N = 6", [], second_list, [(6, 1)]),
       ("control", "N = 4, 5 and 7, with f = 1, 1 and 2, where the second list lacks one commit", ["final binds", "mark kept"], second_list, [(4, 1, True), (5, 1), (5, 1, True), (7, 2, True)])],
      "two keys, each with 2f + 1 final signatures", False)
