"""Limit 1 of proofs/tables-large-robust.md on real dealings: what one more honest party gives away beside f cheaters, under all rules.

Run:  python3 tables_robust_copies.py   (under a minute)

The batches are those of tables_robust_batch_toy.py, among seven holders with two corrupt: real dealings from subkeys, both checks, both locks and the gate, with polynomials of 16 coefficients and a check ring of 24 bits.
A copy is the memory of one honest party at an earlier time, and it follows all rules. The bytes that a party draws for its strings are a constant there, so a known own key stands for a known source.
Each move reads the record of the coordinator, the keys of the cheaters and what the row grants. Each control is the same move without this grant.
"""
import copy

from tables_robust_batch_toy import *


def holders(seed, l, granted):
    """The points of the cheaters and of l on the key."""
    s = start(seed, ())
    who = C + [l]
    x = s.key_pts[:, who] * (np.array([1, 1, granted])[None, :, None])
    return is_key(s, coords(R.mul(R.lagrange(s.G("R").p[who], s.G("R").a[:1])[0][None], x).sum(1)))


def twin(s):
    t = copy.copy(s)
    t.store, t.locked, t.dead = [dict(x) for x in s.store], list(s.locked), list(s.dead)
    return t


def others(l): return [j for j in HON if j != l]
def difference(s, l): return coords(R.mul(R.lagrange(s.G("R").p[others(l)[:3]], s.G("R").a[:1])[0][None], ((s.key_pts - s.a) % MOD)[:, others(l)[:3]]).sum(1))      # round 1 of three parties that are set
def stand_value(s, l): return coords(R.mul(R.lagrange(s.G("R").p[C + [l]], s.G("R").a[:1])[0][None], stand_in(s, C + [l])[:, C + [l]]).sum(1))


def nonce(s, l, a):
    """The points of l and of the cheaters on x, from their keys of part x and the record. On two slots they give eight sums on the eight values of a wire, each of which lies in -2 to 1.
    Gives the number of nonces that meet all sums, or 0 if the true one is not among them."""
    t, g, out = learn(s, "x", C + [l]), s.G("R"), 1
    t.program(False)
    W = R.lagrange(np.r_[g.a, g.p[C]], g.p[[l]])[0]
    grid = np.indices((4,) * 4 * s.k).reshape(4 * s.k, -1).T - 2
    sums = grid @ np.array([R.mul(W[i], x) for i in range(s.k) for x in eye(8)[:4]]) % MOD
    for x, true in zip(t.x[a], s.nonce(a).reshape(s.nw, -1)):
        left = grid[(sums == (x[l] - R.mul(W[s.k:], x[C]).sum(0)) % MOD).all(1)] % MOD
        out *= len(left) * bool((left == true).all(1).any())
    return out


def strings(s, l, i):
    """The string of l for lock i, from its lasting own key."""
    two = H(s.com.keys.k[l][l], "lock", s.rid, "fresh")
    return np.frombuffer(two if i == 2 else H("lock", s.rid, l, 2, two), np.uint8)


def first_lock(seed, l, granted, source):
    """A copy of l from before the first lock opens part a. Or l itself is not given the last list and opens, and the coordinator forms its string."""
    s = start(seed, ())
    s.check()
    if source:
        s.alive[l] = False
        s.move["strings 1"] = lambda x: np.array([strings(s, l, 1) if j == l and granted else y for j, y in enumerate(x)])
    shown = (twin(s) if granted and not source else s).open(l, "a")
    set_ = s.lock(1)
    return bool(shown) and all(set_[j] for j in others(l)) and is_key(s, stand_value(s, l) + difference(s, l))


def second_lock(seed, l, granted, source):
    """The same for the second lock and part x, after round 4 of the run."""
    s = start(seed, ())
    s.check()
    s.run(s.lock(1))
    if source:
        s.alive[l] = False
        s.move["strings 2"] = lambda x: np.array([strings(s, l, 2) if j == l and granted else y for j, y in enumerate(x)])
    shown = (twin(s) if granted and not source else s).open(l, "x")
    ready = s.lock(2)
    return bool(shown) and all(ready[j] for j in others(l)) and nonce(s, l, next(iter(s.out)))


def claims(seed, l, granted):
    """False marks under the key for claims of l, or under another key, go to the gates of all others."""
    s = start(seed, ())
    K, set_, label = s.com.keys, upto(s, 1), s.label("a")
    got = {(j, l): K.k[j][l] if j in C else K.gate(j, l, label, b"m" * 64, K.sign(l, j, label, b"m" * 64, None if granted else "stranger")) for j in range(7) if j != l}
    opened = all(k == K.k[l][j] for (j, _), k in got.items())
    got.update({(l, j): k for (j, _), k in list(got.items())})
    got.update({x: K.k[c][j] for c in C for j in range(7) if j != c for x in ((c, j), (j, c))})
    return opened and all(set_) and key_from(s, stand_in(s, None, got), l)


PLAYS = (("the points of one more holder give the key", holders),
         ("a copy from before the first lock opens part a while all get set: the stand-in shows, and so the key", lambda *x: first_lock(*x, False)),
         ("a copy from before the second lock opens part x while all get ready: of 4^16 nonces of a ready attempt so many are left", lambda *x: second_lock(*x, False)),
         ("a known source shows the first string: its owner opens part a while the others get set, which gives the key", lambda *x: first_lock(*x, True)),
         ("a known source shows the second string: its owner opens part x while the others get ready, with so many nonces left", lambda *x: second_lock(*x, True)),
         ("a key for claims opens all pair keys of its owner, which give the key once it is set", claims))


def one(job): return int(PLAYS[job[0]][1](*job[1:]))


if __name__ == "__main__":
    print("Results for each of the five honest holders in turn, without and with what the row grants")
    with Pool(2) as pool:
        out = pool.map(one, [(i, 70 + l, l, granted) for i in range(len(PLAYS)) for granted in (False, True) for l in HON])
    for i, (what, _) in enumerate(PLAYS):
        x, y = out[10 * i:10 * i + 5], out[10 * i + 5:10 * i + 10]
        check("%s: %s and %s" % (what, x, y), x == [0] * 5 and set(y) <= {1, 2})
    sys.exit(1 if bad else 0)
