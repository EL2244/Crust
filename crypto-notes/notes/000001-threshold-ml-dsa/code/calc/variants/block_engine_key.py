"""One block per session: the key from the messages of the engine, once a matrix comes from a store or the final check is dropped (proofs/block-sessions.md, Tables A, 8 and 11; proofs/block-sessions-lifts.md, sections 2, 4 and 7).

Run:  python3 block_engine_key.py   (under a minute)

The engine is that of modules_inputs.py, on messages from the upload to the final check. Degree, primes, moduli, gaps, cuts, widths and bounds are those of row 3, and ranks, counts and the program are scaled as _modules_engine.py says.
Party 1 is honest, and party 2 and the coordinator are corrupt. After the pass party 1 sends its share of s1 of an ML-DSA-65 key less its share of a mask, under a pad, as in the loading. The check on the key rows follows this message and is left out.
The mask lies in 1,280 slots that the program leaves free, on six samples. At true sizes it lies on 15 samples, or on three ciphertexts of the ring.
With the rule on stores dropped, a party takes a matrix from its store if the bytes have the hash beside them. The store is set before the session, and the cheater runs on the same matrices as the honest party. block_lifts_inputs.py plays how such bytes reach a store.
In all rows the first column of Kb is the gap times sk, less a product with the first column of ka, plus an error of at most 48. A store that keeps one record for each entry and prime holds this column modulo one prime in 64 records at rank 64 and in one on the ring. V' exists over modules only.
"""
import os
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

from _block_centred import Key
from _modules_plays import *

STORE, TESTED, COUNT = "no matrix is read from a store", "held matrices are tested", 64
FINAL = ["E5 " + x for x in ("Ua", "Ub", "Uc digits", "Uc error", "Ca", "Cb", "Ko lk", "Ko error", "claims")] + ["E6 Q1", "E6 Q2", "E6 Q3", "E7 bound", "E7 sum"]


class Stored(Member):
    def string(s):
        super().string()
        for name, (x, mark) in () if s.on(STORE) else s.cfg["store"].items():
            s.need(held_matrices_are_tested=mark == Hs("held", name, enc(x)))
            if name in ("ka", "Vp"):
                setattr(s, name, (x, F(x)))
            else:                                                               # the vector of one sample, named by its number
                A = s.A[0].copy()
                A[name] = x
                s.A = A, F(A)

    def load(s, share): return (share - s.sh[free(s.lay)] + s.zs(99, len(share), P)) % P


def free(lay): return np.setdiff1d(np.arange(lay.cts * N0), np.concatenate([lay.key, lay.mask, lay.lone[0]] + [x for u in lay.units for x in u[:2]]))[:1280]


def run(net, adv, read, store={}):
    """read gives the adversary's value for the honest sk. Gives whether the session passed, and the number of coefficients of s1 that the adversary has right."""
    keys, s1 = pair_keys(net, (1, 2)), obj(Key(2, 5).s1)
    net.write(SEED, (2,))
    s = session(net, adv, members=[Stored(net, i, dict(task="batch", S=(1, 2), count=COUNT, n=3, constants="long", seed=SEED, keys=own_keys(keys, i, (1, 2)), store=store), i == 2) for i in (1, 2)])
    if not s.ok:
        return False, 0
    c, part = s.c, uniform(P, 1280, "share", net.rng.bytes(8))
    sent = s.by[1].load((s1 - part) % P)
    mask = slots(cent(adv.msg("upload", "ct", (c.ns, D)) * p0 - mv(c.A[1], read(adv)), Q1)).reshape(-1)[free(c.lay)]
    got = cent((sent + c.zs(99, 1280, P) + mask + part) % P, P)
    return True, int((got == s1).sum())                                         # the judge


def one_prime(x):
    """The first column becomes zero modulo p1 and stays modulo the other primes."""
    x, rest = x.copy(), Q2 // p1
    x[:, 0] = x[:, 0] * (p1 * pow(p1, -1, rest)) % Q2
    return x


def held(names, hashed=True, change=lambda x: 0 * x):
    """The store holds these matrices after the change. Their writer forms the hashes anew, or the hashes of the true bytes stay."""
    def play(net):
        def draws(a, c):
            """On a vector of zeros an honest phase is zero at almost all places. The cheater takes p0 or -p0 at one place in 16, so that no source is zero and C7 passes."""
            for j in [x for x in names if x in range(c.ns) and not c.A[0][x].any()]:
                c.nz[j] = p0 * obj(net.rng.choice([-1, 1], D) * (net.rng.integers(16, size=D) == 0))

        def read(a):
            if "ka" in names:                                                   # Kb = gap * sk + e1 modulo p1
                y, small = a.msg("upload", "Kb", (K, K + 1, D))[:, 0], np.arange(-48, 49)
                return obj(small[abs(cent(y[..., None] - UPS * obj(small), p1)).argmin(-1)])
            if "Vp" in names:                                                   # Uc = gap * pack3(X, uk) + e6
                return digits(rnd(cent(a.msg("upload", "Uc", (6, 2, D)) * 2**14, Q2), TH2))[0]
            return zeros(K)                                                     # a sample on a vector of zeros is its phase
        true = lambda name: net.mat("ka3", range(K), K + 1, Q2)[0] if name == "ka" else net.mat("vp3", range(6), K, Q2)[0] if name == "Vp" else net.mat("ct3", [name], K, Q1)[0][0]
        return run(net, Adv(draws=draws), read, {name: (change(x), Hs("held", name, enc(change(x) if hashed else x))) for name in names for x in [true(name)]})
    return play


def long_entry(net):
    """The cheater puts 2^44 in its error e1 and sends a short projection. The honest Ko then shows sk, and the cheater takes the term out again."""
    def draws(a, c): c.v["sk"][:], c.v["uk"][:, 0], c.v["e1"][0, 0][0] = 0, 0, 2**44

    def key(a, c):
        y = seen(a, c)
        x = rnd(y - UPS * rnd(y, UPS), 2**44)
        c.v["fk"], a.got = c.v["fk"] - 2**44 * x, x[:K]
    return run(net, Adv(draws=draws, key=key, masks=quiet, projections=short(5)), lambda a: a.got)


if __name__ == "__main__":
    bad, at = [], free(Layout(COUNT, 3)) // D
    six = sorted(set(at.tolist()))
    for drop, keep, text, play, want, by in (
            ([STORE], [], "no matrix is read from a store, on zeros for ka under a hash that their writer forms: Kb shows sk, so all phases show, and the key", held(["ka"]), 1280, None),
            ([STORE], [], "the same rule, on the first column of ka, zero modulo one prime: the same", held(["ka"], change=one_prime), 1280, None),
            ([STORE], [], "the same rule, on zeros for V' of the second escrow: Uc shows sk, and the same", held(["Vp"]), 1280, None),
            ([STORE], [], "the same rule, on zeros for the six vectors under the mask: these phases are known, and the key shows", held(six), 1280, None),
            ([STORE], [], "the same rule, on one such vector: only the coefficients under its sample", held([0]), int((at == 0).sum()), None),
            ([STORE], [], "control: the same rule, on the true ka in the store: nothing", held(["ka"], change=lambda x: x), 0, None),
            ([STORE, TESTED], [STORE], "beside this rule, a held matrix is tested, on ka that reads back as zeros under its old hash: the key", held(["ka"], False), 1280, TESTED),
            ([STORE, TESTED], [STORE], "the same two rules, on the six vectors: the key", held(six, False), 1280, TESTED),
            (FINAL, [], "the final check, E5 to E7: a long error under a short projection makes Ko show sk, and the key", long_entry, 1280, "E6 Q2")):
        worlds = [World(seed, keep) for seed in (0, 1)]
        gone, kept = [play(World(seed, drop)) for seed in (0, 1)], [play(W) for W in worlds]
        holds = gone == [(True, want)] * 2 and kept == [(not by, 0)] * 2 and all([r for _, _, r in W.refused] == ([by] if by else []) for W in worlds)
        print("%s%s: %d of 2 sessions pass, with %d and %d of 1,280 coefficients; under the rule %s" % ("ok   " if holds else "FAIL ", text, sum(x for x, _ in gone), gone[0][1], gone[1][1],
              "%d are refused, by %s" % (sum(not x for x, _ in kept), by if by != TESTED else "this test") if by else "%d pass, with %d and %d" % (sum(x for x, _ in kept), kept[0][1], kept[1][1])), flush=True)
        bad += [] if holds else [text]
    sys.exit(bool(bad))
