"""Parts of keys_sums_inputs.py: the commitment to a piece (proofs/sums.md, Table A), at the size of ML-DSA-65."""
from cryptography.hazmat.primitives.asymmetric import mldsa

from _fips204 import *
from _keys_sums_move import Side, H, Party, flow, rising, step

RHO = H("matrix")
A = expand_a(RHO)


def below_q(raw, n):
    b = np.frombuffer(raw, np.uint8).astype(np.int64)
    v = b[0::3] + (b[1::3] << 8) + ((b[2::3] & 127) << 16)
    return v[v < Q][:n]


def turn(x, a):
    """X^a times each polynomial of x, for a modulo 512."""
    y = np.roll(np.concatenate([x, -x], axis=-1), a % 512, axis=-1)[..., :256]
    return y % Q


def image(s1, s2): return (intt(mat(A, ntt(s1))) + s2) % Q
def piece(rng): return rng.integers(-4, 5, (L, 256)), rng.integers(-4, 5, (K, 256))
def digest(label, op): return hashlib.shake_256(label + op).digest(64)
def pad(label, op): return below_q(hashlib.shake_256(label + op).digest(64 + 3 * 1600)[64:], K * 256).reshape(K, 256)
def turns(lid, S, F, salt): return [int(x) for x in np.frombuffer(flow(2 * len(S), "turn", lid, S, F, salt), "<u2") % 512]


def signs(t, s1, s2, rng, tries=400):
    """True if a signer in the clear with this secret makes a signature under t that OpenSSL accepts."""
    if t is None or (image(s1, s2) != t).any():
        return False
    (t1, t0), msg = power2round(t), b"a message that no honest party approved"
    pk = pk_encode(RHO, t1)
    mu = message_rep(pk, msg)
    for _ in range(tries):
        y = rng.integers(-G1 + 1, G1 + 1, (L, 256))
        w1 = high_bits(intt(mat(A, ntt(y))))
        ct = challenge(mu, w1)
        c = ntt(sample_in_ball(ct))
        z = y + centre(intt(c * ntt(s1) % Q))
        r = intt((mat(A, ntt(z)) - c * ntt(t1 << D)) % Q)
        h = (high_bits(r) != w1).astype(int)
        if np.abs(z).max() < G1 - BETA and h.sum() <= OMEGA:
            try:
                mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(sig_encode(ct, z, h), msg)
                return True
            except Exception:
                pass
    return False


def certified(net, lid, keys, T, S, t, vouches):
    """The check of a certificate in specs/nilas.md, section 6, on ideal signatures: T rising places of the list, and a vouch of each."""
    rises = rising(S) or "rising places at the verifier" in net.drop
    return len(S) == T and rises and set(S) <= set(keys) and all(net.valid(keys[j], vouches.get(j), "vouch", lid, S, power2round(t)[0]) for j in S)


class Maker(Side):
    """A party at one place of one list. A run is one commitment, and lives in memory. The field total holds the sum, or one body for each place."""

    def __init__(s, net, lid, N, T, me, corrupt=False):
        Party.__init__(s, net, ("maker", lid, me), corrupt)
        s.lid, s.N, s.T, s.me, s.runs, s.lasting = lid, N, T, me, {}, s.fresh(48)
        s.sk, s.vk = net.pair("sig")

    def stem(s, place):
        place = place if s.forms("place in the label") else 0
        return b"share" + H(s.lid if s.forms("list in the label") else 0) + (bytes([place]) if s.forms("width of the place") else str(place).encode())

    def pad(s, place, op): return pad(s.stem(place), op) * s.forms("pad")

    @step()
    def commit(s):
        op = s.fresh(48) if s.forms("fresh opening") else s.lasting
        op = op if s.forms("48 bytes") else op[:2] + bytes(46)
        run, x = len(s.runs), piece(s.net.rng)
        x = x if s.forms("fresh piece") or not run else s.runs[0]["x"]
        s.runs[run] = dict(x=x, op=op, cm=digest(s.stem(s.me), op), taken=False, done=False)
        return dict(run=run, cm=s.runs[run]["cm"], body=(image(*x) + s.pad(s.me, op)) % Q)

    @step("run", "S", "F", "salt", "total")
    def open(s, run, S, F, salt, total):
        r = s.runs.get(run)
        s.form(r)
        s.need(open_once=not r["taken"])
        s.form(len(S) == len(F) == s.T and set(S) <= set(range(1, s.N + 1)) and all(len(c) == 64 for c in F) and len(salt) == 32 and total.shape in ((K, 256), (s.T, K, 256)) and (0 <= total).all() and (total < Q).all())
        s.need(distinct_places=rising(S), own_place=s.me in S, own_digest=s.me not in S or F[S.index(s.me)] == r["cm"])
        r.update(taken=True, S=S, F=F, total=total, turns=turns(s.lid, S, F, salt))
        return r["op"]

    @step("run", "ops", "F?", "total?", "places?", "turns?")
    def finish(s, run, ops, F=None, total=None, places=None, turns=None):
        r = s.runs.get(run)
        s.form(r and "S" in r and len(ops) == s.T)
        s.need(finish_once=not r["done"])
        F, total = s.told("digests are kept", F, r["F"]), s.told("sum is kept", total, r["total"])
        places, a = s.told("places are formed", places, r["S"]), s.told("rotations are formed", turns, r["turns"])
        s.need(length_of_openings=all(len(o) == 48 for o in ops), digests=all(digest(s.stem(j), o) == c for j, o, c in zip(places, ops, F)))
        total = total if total.ndim == 2 else sum(turn(b, e) for b, e in zip(total, a))
        r.update(done=True, t=(total - sum(turn(s.pad(j, o), e) for j, o, e in zip(places, ops, a))) % Q)
        return r["t"]

    @step("run")
    def vouch(s, run):
        r = s.runs.get(run)
        s.form(r and r["done"])
        return dict(S=r["S"], sig=s.net.sign(s.sk, "vouch", s.lid, r["S"], power2round(r["t"])[0]))
