"""Runs of key generation and sessions for rime_wider_inputs.py, and the tools of the adversary. It acts on messages, on what corrupt parties hold and on the estimates that the game hands out."""
import hashlib
from _rime_wider_parties import *
from _rime_wider_parties import _mldsa, _steer
MSG, NEVER = b"approved", b"never approved"


class Key:
    """Key generation until a run ends well. rows gives another row to some parties, and cheat(K, party) sets what a corrupt party sends. Cheaters speak last in each step."""

    def __init__(K, net, r, C=(), rows={}, cheat=None, rush={}, only=None, apart=False, tries=6, seeds=None):
        K.net, K.r, K.C, K.up, ALL = net, r, set(C), False, range(1, r["N"] + 1)
        net.keys.append(K)
        seeds = K.seeds = seeds or {i: net.rng.bytes(64) for i in ALL}
        describe = lambda x: Role(net, "caller").digest(x) + b"".join(enrol(net, seeds[i]) for i in ALL)
        K.desc = describe(r)
        for _ in range(tries):
            K.p = {i: Member(net, i, seeds[i], rows.get(i, r), i in K.C, only) for i in ALL}
            cheat and [cheat(K, K.p[i]) for i in K.C]
            net.estimates.clear()
            K.log = [None, [p.start(desc=describe(p.row) if apart else K.desc) for p in K.p.values()]]
            while all(K.log[-1]) and len(K.log) < 10:
                if len(K.log) - 1 in rush:
                    rush[len(K.log) - 1](K, K.log[-1])
                K.log.append([p.take(entries=K.log[-1]) for p in K.p.values()])
            if len(K.log) == 10 and all(K.log[-1]):
                break
            if len(K.log) != 9 or net.refused[-1][2] != "base":      # only a failed key check is tried again
                return
            net.refused.clear()
        else:
            return
        first = K.p[min(set(ALL) - K.C)]
        K.record, K.g = first.record, first.g
        K.pk = Verifier(net, first.row, first.desc, K.g["pk"]).check(**K.proof())
        K.up = K.pk == K.g["pk"]
        K.approve()

    def proof(K): return dict(record=K.record, first=K.p[min(set(K.p) - K.C)].first, sigs=[e["sig"] for e in K.log[8]])
    def approve(K, msg=MSG, S=None): [p.words.update({p.g["gid"]: (msg, S)}) for p in K.p.values()]
    def valid(K, sig, msg=MSG): return bool(sig) and _mldsa.stock_verify(ps, K.pk, b"", msg, sig)
    def known(K): return {m: x for i in K.C for m, x in K.p[i].P.items()}
    def hidden(K): return [m for m in range(len(holders(K.r))) if m not in K.known()]

    def session(K, S, msg=MSG, steps=4):
        co = Coordinator(K.net, K.r, K.record)
        q = co.start(S, msg)
        for what, hear in list(zip(("commit", "reveal", "flag", "respond"), (co.committed, co.revealed, co.flagged, co.responded)))[:steps]:
            q = q and (what != "respond" or q["ks"]) and hear(replies=[(j, getattr(K.p[j], what)(**q)) for j in S])
        return co, q

    def signs(K, S, msg=MSG, tries=30): return K.up and any(K.valid(K.session(S, msg)[1], msg) for _ in range(tries))

    def forges(K, s1):
        """Signs alone, from the first part of a key, on a message that nobody approved."""
        g, mu = K.g, _mldsa.message_hash(K.pk, b"", NEVER)
        for _ in range(60):
            y = K.net.rng.integers(-2**18, 2**18, 1280)
            w1 = _mldsa.decompose(ps, _mldsa.mat_vec(g["a"], y % Q, ZETAS))[0]
            ct = hashlib.shake_256(mu + _mldsa.w1_encode(ps, w1)).digest(48)
            c = _mldsa.sample_in_ball(ps, ct)
            if sig := _steer.combine(ps, g["a"], g["t1"], w1, ct, c, y + times(c, s1)):
                return K.valid(sig, NEVER)
        return False

    def bare(K):
        """The estimates of groups with no cheater, less the known pieces, each with its group and variance."""
        known, U = K.known(), holders(K.r)
        return [(G, var, x - sum(p for m, p in known.items() if sums(K.r, G, U[m]))) for ((G, var), _), x in K.net.estimates.items() if not K.C & set(G)]

    def from_guess(K, x, part):
        """A forgery from a guess of the sum of the hidden pieces in one part, in grid steps. The public t turns the second part into the first."""
        s = (np.rint(x).astype(np.int64) + sum(K.known().values()) - K.g["phi"] + (512 if grid(K.r) else 0)) >> grid(K.r)
        return K.forges(s[:1280] if part == 0 else solve(K.g["a"], (K.g["t1"] << 13) + K.g["t0"] - s[1280:]))


def solve(a, b):
    """The vector x with A x = b on the first five rows, slot by slot."""
    bh, out = np.array([_mldsa.ntt(p % Q, ZETAS) for p in b.reshape(6, 256)]), np.zeros((5, 256), np.int64)
    for t in range(256):
        out[:, t] = eliminate([[int(x) for x in a[r, :, t]] + [int(bh[r, t])] for r in range(5)], Q)[:, 0]
    return centred(np.concatenate([_mldsa.intt(p, ZETAS) for p in out]))


def eliminate(m, q):
    m = np.array(m, np.int64) % q
    for c in range(len(m)):
        p = c + np.flatnonzero(m[c:, c])[0]
        m[[c, p]] = m[[p, c]]
        m[c] = m[c] * pow(int(m[c, c]), -1, q) % q
        m = np.where(np.arange(len(m))[:, None] == c, m, (m - np.outer(m[:, c], m[c])) % q)
    return m[:, len(m):]


def divide(c, x, q):
    """The vector s modulo a small prime with c s = x."""
    cols = np.array([times(c, e) for e in np.eye(256, dtype=np.int64)]).T
    return eliminate(np.hstack([cols, x.reshape(-1, 256).T]), q).T.ravel()
