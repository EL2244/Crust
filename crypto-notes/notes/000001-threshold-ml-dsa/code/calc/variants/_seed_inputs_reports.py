"""Reports for seed_engine_inputs.py (row C15 and limit 3 in section 10 of proofs/seed-engine.md). Keys have the full size of ML-DSA-65, key generation runs on the engine, and OpenSSL's verifier judges each forgery.

The reader holds the record of five holders at f = 2, with own runs for key, set-up and pair keys. Callers of honest holders also name other lists, profiles or dealers, for other keys.
"""
from _seed_inputs_world import *


def group(net, C=(), size=256): return World(net, profile(5, 2, "ring", 12, key=size), C, key="open")


def forges(net, key, s1):
    """True if the verifier accepts, under this public key, a signature that reads s1 and no other secret."""
    rho, t = key
    A, t1 = expand_a(rho), power2round(t.reshape(6, 256))[0]
    pk = pk_encode(rho, t1)
    for _ in range(20):
        y = net.rng.integers(-G1 + 2**13, G1 - 2**13, (5, 256))
        w1 = high_bits(image(A, y))
        ct = challenge(message_rep(pk, b"not approved"), w1)
        z = centre(y + turn_c(sample_in_ball(ct), s1.reshape(5, 256) % Q))
        h = high_bits(image(A, z) - turn_c(sample_in_ball(ct), t1 << 13)) != w1
        if abs(z).max() < G1 - BETA and h.sum() <= OMEGA and verifies(pk, sig_encode(ct, z, h), b"not approved"):
            return True
    return False


def made(w, p, seats, su, origin=("run", "run"), move=None):
    """Key generation under the profile p. Gives kid at each holder."""
    prof = [x.take_profile(p=p) for x in seats.values()][0]
    w.admit(prof, su, origin)
    return w.batch({}, prep=w.all, su=su, kid=prof, move=move)


def from_points(w, seats, kid):
    """s1 from the stores of the corrupt holders."""
    bad_ = tuple(j for j, x in seats.items() if x.corrupt)
    return value(P, {j: seats[j].store["key"][kid[j]].s1 for j in bad_}, bad_)


def true_key(net):
    """The key of the record is published, two cheaters forge nothing from their points, and a third store lets them forge."""
    w = group(net, (4, 5))
    kid = made(w, w.pr, w.p, w.su)
    key = w.publish(kid, w.p)
    return bool(key) and not forges(net, key, from_points(w, w.p, kid)) and forges(net, key, value(P, {j: w.p[j].store["key"][kid[j]].s1 for j in (3, 4, 5)}, (3, 4, 5)))


def hostile(net):
    """Holders 1 and 2 also make a key in a list that has a stranger at number 3."""
    w = group(net, (4, 5))
    seats = w.p | {3: w.stranger(3)}
    kid = made(w, dict(w.pr, list=w.pr["list"] | {3: seats[3].ek}), seats, w.setup(w.all, run=w.pairs(seats)))
    key = w.publish(kid, seats)
    return bool(key) and forges(net, key, from_points(w, seats, kid))


def smaller(net):
    """The same holders also make a key at f = 1."""
    w = group(net, (4, 5))
    kid = made(w, dict(w.pr, f=1, T=3), w.p, w.setup(w.all, 1))
    key = w.publish(kid, w.p)
    return bool(key) and forges(net, key, from_points(w, w.p, kid))


def imported(net):
    """The holders take a key of the adversary as a deal. Nobody is corrupt."""
    w, rng = group(net), net.rng
    prof = [x.take_profile(p=dict(w.pr, dealer=b"other")) for x in w.p.values()][0]
    rho, s1, s2, salt = rng.bytes(32), rng.integers(-4, 5, 1280), rng.integers(-4, 5, 1536), rng.bytes(32)
    t = ((image(expand_a(rho), s1.reshape(5, 256)).ravel() + s2) % Q)
    co = [rng.integers(0, Q, (2, len(x))) for x in (s1, s2)]
    k, seeds = {x: rng.bytes(32) for x in combinations(w.all, 2)}, {V: rng.bytes(32) for V in combinations(w.all, 2)}
    kid = {j: w.p[j].take_key(dealer=b"other", prof=prof, salt=salt, t=(rho, t), points={n: (x + c[0] * j + c[1] * j * j) % Q for n, x, c in zip(("s1", "s2"), (s1, s2), co)},
                              pairs={l: k[min(j, l), max(j, l)] for l in w.all if l != j}, seeds={V: x for V, x in seeds.items() if j not in V}) for j in w.all}
    key = w.publish(kid, w.p)
    return bool(key) and forges(net, key, s1)


def on_a_deal(net):
    """The holders make a key on a set-up that the adversary dealt. It takes the masks off the recorded lists. Nobody is corrupt."""
    w = group(net)
    mine = w.dealt(b"other", w.all)
    kid = made(w, w.pr, w.p, mine.name, (b"other", b"other"))
    key, dealer = w.publish(kid, w.p), Party(Box(f=2, sets=list(mine.seeds), seeds={0: mine.seeds}, mem={0: {}}), 0, dict(prep=w.all, outs=()))
    dealer.rid = w.rid
    return bool(key) and forges(net, key, sum(w.said(("s1", j)) + dealer.know(P, "mask", (1, ("s1", j)), 1280, j) for j in w.all))


def one_passes(net):
    """The coordinator returns the sums of Verdict to holder 1 only. Gives the world and kid at each holder."""
    w = group(net, size=4)
    return w, made(w, w.pr, w.p, w.su, move=lambda stage, sent, reply: stage == "verdict" and reply.update(dict.fromkeys((2, 3, 4, 5))))


def alone(net):
    w, kid = one_passes(net)
    return bool(w.publish({1: kid[1]}, w.p)) and not w.passed(w.batch(dict(K=1, S=w.all, dealers=w.all[:3]), prep=w.all, kid=kid[1]))


honest = [true_key]
table = [("C15 a report from each holder", "C15, a report from each holder: a key is published that one holder stores, and no batch runs", [alone]),
         ("C15 the list", "C15, the list: a key of a list with one stranger is published, and a forgery verifies", [hostile]),
         ("C15 the profile", "C15, the profile: a key at a smaller f is published, and a forgery verifies", [smaller]),
         ("C15 the origins", "C15, the origins: a key that the adversary dealt is published, and a forgery verifies", [imported]),
         ("C15 the origins", "C15, the origins: a key on a set-up that the adversary dealt is published, and a forgery verifies", [on_a_deal])]
idle = []
