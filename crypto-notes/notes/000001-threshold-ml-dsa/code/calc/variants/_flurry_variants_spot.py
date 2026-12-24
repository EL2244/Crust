"""Plays for flurry_variants_inputs.py: spot checks with four offers in a batch."""
from _flurry_variants_budget import *

LS, SAME = form(kappa=4), {1: bytes(64)}
def rebuilt(w, x, keys):  # the piece of party 1 from T subkeys of its offer x
    o, S = parts(w.lst, 1, x), sorted(keys)[:T]
    return sum(scaled(lag(S, j), cell(w.f, keys[j], w.lst.lid, 1, j, o.cm) + (F.below_q(o.e[j]) if j in o.e else 0)) for j in S) % Q
def opened(w, x, a1, n=1): k = x and w.key(LONE, offers={1: x}, nums={1: n}); return bool(k) and w.pieces(k, {1: a1})
def show(w, name, keep, p=None, **more): return (p or w.P[1]).show(by=w.by, name=name, hs=w.hs[name], keep=keep, **more) or dict(kept=None, shown={})
def theirs(w, x, n=1): return {c: subkey(w.net, w.known(c, 1), w.lst.lid, 1, c, x[:64], n) for c in w.C}
def seeded(w, got, n): return piece(w.lst, 1, got["shown"][n][0]).a1 if n in got["shown"] else np.zeros((5, 256), np.int64)


# ---- seeds and subkeys ----
def two_batches(net):  # number 1 is shown in one batch and kept in the next
    w = World(net, LS, (4, 5)); old, x = show(w, w.batch(1)[0], 2), w.offer(1)
    return opened(w, x, rebuilt(w, x, dict(zip(ALL, old["shown"][1][1]))))
def both_ways(net):  # party 2 shows its subkey number 1 toward party 1, which keeps number 1
    w = World(net, LS, (4, 5)); x, two = w.offer(1), show(w, w.batch(2)[0], 2, w.P[2])
    return opened(w, x, rebuilt(w, x, theirs(w, x) | {2: two["shown"][1][1][0]}))
def known_source(net):
    w = World(net, LS, (4, 5), source=SAME); x = w.offer(1)
    o = piece(w.lst, 1, G("offer-seed", SAME[1] + w.lst.lid + b(1) + u64(1, 0)).read(64))
    return opened(w, x, o.a1)
def stuck_source(net): w = World(net, LS, (4, 5), source=SAME); got = show(w, w.batch(1)[0], 1); return opened(w, got["kept"], seeded(w, got, 2))
def restart(net):
    w = World(net, LS, (4, 5), source=SAME); old = show(w, w.batch(1)[0], 2); w.P[1] = w.start(1)
    return opened(w, w.offer(1), seeded(w, old, 1))


def rewound(net):  # a host with counts returns to before Batch, on a source that repeats
    w = World(net, LS, (4, 5), counted=True, source=SAME); was = w.P[1].copy(); old = show(w, w.batch(1)[0], 2); w.P[1] = was
    return opened(w, w.offer(1), seeded(w, old, 1))
def resent(net, judge):  # the network sends the request for a batch twice
    w = World(net, LS); lead, batch = Lead(w), w.batch
    w.batch = lambda i: (r := batch(i), w.P[i].batch(by=w.by, lid=w.lst.lid, name=r[0]))[0]
    k = lead.key()
    return bool(lead.named) if judge == "name" else not k
def reborn(net):  # party 2 restarts after Batch, and the request comes again
    w = World(net, LS); lead, batch = Lead(w), w.batch
    w.batch = lambda i: (r := batch(i), i == 2 and (w.P.update({2: w.start(2)}), w.P[2].batch(by=w.by, lid=w.lst.lid, name=r[0])))[0]
    lead.key()
    return 2 in lead.named


# ---- Show, Attest and Open ----
def picks(net, how):
    w = World(net, LS, (4, 5), counted=how in ("back", "copy", "held")); name, _ = w.batch(1); was = w.P[1].copy()
    if how == "zero": got = show(w, name, 0); return opened(w, got["kept"], seeded(w, got, 4), 4)
    if how == "all": got = show(w, name, 1, show=[1, 2, 3, 4]); return opened(w, got["kept"], seeded(w, got, 1))
    if how == "copy":  # the key is made first, and a copy of the process then shows its offer
        k = w.key(LONE, offers={1: show(w, name, 1)["kept"]})
        return w.pieces(k, {1: seeded(w, show(w, name, 2, was), 1)})
    old = show(w, name, 2)
    if how in ("back", "held"): w.P[1] = was  # held: after the return Open comes while the batch waits for Show
    if how not in ("shown", "held"): return opened(w, show(w, name, 1)["kept"], seeded(w, old, 1))
    o = piece(w.lst, 1, old["shown"][1][0])
    return opened(w, dealt(w.f, w.lst, 1, o, dict(zip(ALL, old["shown"][1][1]))), o.a1)
def asked(net):  # party 2 is asked to attest the digest of the kept offer
    w = World(net, LS, (4, 5)); x = w.offer(1); got = w.P[2].attest(lid=w.lst.lid, dealer=1, cms=[x[:64]] * 3)
    return opened(w, x, rebuilt(w, x, theirs(w, x) | {2: got[:32]}))
def moved(net):  # party 3 moves to a new list between Show and Attest
    w, v = World(net, LS), World(net, form("mu", kappa=4)); lead = Lead(w); vet = lead.vet
    lead.vet = lambda i: (vet(i), i == 5 and w.P.update({3: v.P[3]}))[0]
    return lead.key() and False or bool(lead.named)


# ---- an honest coordinator beside a maker that wants its veto ----
def shifted(w, x, what="point"):
    at, delta = (64, R.matvec(R.ExpandA(R.rho()), np.ones((5, 256), np.int64))) if what == "body" else (4480, Q // 3)
    size = 4416 if what == "body" else 3680
    return x[:at] + R.pack((F.below_q(x[at:at + size]) + delta) % Q, 23) + x[at + size:]
def whole(got, keep, x=None): return dict(kept=x or got[keep - 1].x, shown={n: (o.seed, [o.keys[j] for j in ALL]) for n, o in enumerate(got, 1) if n != keep})
def cheat(w, how, told):
    false = lambda which: lambda o, n: which(n) and setattr(o, "x", shifted(w, o.x))
    return dict(told=dict(offer=false(lambda n: n == told.get(5, 2))), first=dict(offer=false(lambda n: n == 1)), every=dict(offer=false(lambda n: True)),
                alone=dict(offer=false(lambda n: n == 1), hashes=lambda h: h[:1], show=lambda got, keep: dict(kept=got[0].x, shown={})),
                short=dict(offer=false(lambda n: n == 1), hashes=lambda h: h[:1], show=lambda got, keep: whole(got, keep, got[0].x)),
                mute=dict(offer=false(lambda n: n == 1), show=lambda got, keep: whole(got, keep) if keep == 1 else None),
                late=dict(show=lambda got, keep: whole(got, keep, shifted(w, got[keep - 1].x))), body=dict(show=lambda got, keep: whole(got, keep, shifted(w, got[keep - 1].x, "body"))),
                keys=dict(keys=lambda o, n: o.keys.update({2: bytes(32)})))[how]
def veto(net, how, rounds=1, f=LS, link=()):
    """True if false offers of party 5 pass in all rounds with no name, and three honest makers cannot sign under the last key."""
    w, told = World(net, f, (5,)), {}
    lead = Lead(w, told.__setitem__); w.P[5].lie, w.link = cheat(w, how, told), link
    if not all(lead.vet(5) for _ in range(rounds - 1)): return False
    k = lead.key()
    return bool(k) and len(k.D) == N and not lead.named and not w.signs(k, (1, 2, 3))
def denial(net): w = World(net, LS, (5,)); w.P[5].lie = dict(attest=True); lead = Lead(w); lead.key(); return 1 in lead.named
def crash(net):  # party 2 restarts between Batch and Show
    w = World(net, LS); lead, batch = Lead(w), w.batch
    w.batch = lambda i: (batch(i), i == 2 and w.P.update({2: w.start(2)}))[0]
    lead.key()
    return 2 in lead.named


KAPPA = {"kappa hashes": "kappa hashes", "kappa from the form": "kappa from the form at the coordinator", "count of digests": "the count of digests at Attest"}
TABLE_B = [
    ("digest in the subkey", "the digest in a subkey, with the number of the offer in its place: a forgery", [two_batches]),
    ("digest in the subkey, places in the subkey", "digest and places in a subkey: a forgery from one batch each", [both_ways]),
    ("own key in the seed", "the own key in a seed, on a known source: a forgery", [known_source]),
    ("number in the seed", "the number in a seed, on a source that repeats: a forgery", [stuck_source]),
    ("the number rises with each seed", "the number rises with each seed, on the same source: a forgery", [stuck_source]),
    ("a count is made once", "Batch refuses a count that exists: a return on the same source, a forgery", [rewound]),
    ("the hashes in Show", "the hashes in Show: after a restart an honest maker is named", [reborn]),
    ("a copy starts no batch, the hashes in Show", "a copy of the request starts no batch, and the hashes in Show: the same with no restart", [play(resent, "name")]),
    ("epoch in the seed", "the epoch in a seed, on the same source after a restart: a forgery", [restart]),
    ("Show takes the batch, shown offers are erased", "Show takes the batch, and shown offers are erased: a second pick, a forgery", [play(picks, "again")]),
    ("number in range, shown offers are erased", "the range of the number to keep, and the erasure: a forgery", [play(picks, "zero")]),
    ("shown offers are formed, shown offers are erased", "the offers to show are formed, and the erasure: a forgery", [play(picks, "all")]),
    ("shown offers are erased, Open takes a kept offer", "the erasure, and the test at Open that the offer is a kept one: a forgery", [play(picks, "shown")]),
    ("count at Show", "the counts at Show: a return or a copy, a forgery", [play(picks, "back"), play(picks, "copy")]),
    ("count of each offer", "the count of each offer, and not only of the kept one: a forgery", [play(picks, "back")]),
    ("Attest sends a hash", "Attest sends a hash: a forgery", [asked]),
    ("lid at Attest", "lid at Attest: an honest pair is named", [moved]),
] + [(r, "%s: a false dealing passes%s, and three honest makers cannot sign" % (t, " four times" * (n > 1)), [play(veto, h, n)]) for r, t, h, n in (
    ("pick after the hashes", "the pick comes after the hashes", "told", 4), ("uniform pick", "a uniform pick", "first", 4), ("one pick", "one pick for a batch", "mute", 4),
    (", ".join(KAPPA), "kappa hashes, kappa from the form at the coordinator, and the count of digests at Attest", "alone", 1), ("hash of the kept offer", "the hash of the kept offer", "late", 1), ("points in the hash", "padded points in the hash", "late", 1),
    ("body in the hash", "the body in the hash", "body", 1), ("shown offers are formed again", "shown offers are formed again", "every", 1),
    ("each maker has attested", "each other maker has attested", "keys", 1))] + [
    ("authentic replies", "authentic replies to Attest: a false dealing passes, and three honest makers cannot sign", [play(veto, "keys", link=(2,))]),
    ("a failed Attest names the pair", "a failed Attest names the pair: an honest dealer is named", [denial]),
    ("silence names nobody", "silence names nobody: an honest maker is named", [crash])]
IDLE_B = [("places in the subkey", "the places in a subkey, alone", [both_ways]), ("list in the subkey", "the list in a subkey", [two_batches, both_ways]),
          ("a copy starts no batch", "the rule that a copy of the request starts no batch, alone", [play(resent, "name"), play(resent, "key")]),
          ("Show takes the batch", "the rule that Show takes the batch, alone", [play(picks, "again")]), ("number in range", "the range of the number to keep, alone", [play(picks, "zero")]),
          ("shown offers are formed", "the rule that the offers to show are formed, alone", [play(picks, "all")]),
          ("shown offers are erased", "the erasure of shown offers, alone", [play(picks, h) for h in ("again", "zero", "all", "shown")]),
          ("Open takes a kept offer", "the test at Open that the offer is a kept one, alone", [play(picks, "shown"), play(picks, "held")])
          ] + [(", ".join(x), " and ".join(KAPPA[r] for r in x) + ", alone", [play(veto, "alone"), play(veto, "short")]) for n in (1, 2) for x in combinations(KAPPA, n)]
