"""Shared parts of the plays on Rime. Parties run the Python reference in code/rime/reference, at the sizes of its suites.

A play drops one rule of the specification by a subclass of a party or by changed(), which puts another function in the
place of one of the reference for the length of a block. The judge tests the gain outright: a recovered value equals the
true one, or a signature passes the verifier of the package cryptography."""
import importlib
import sys
from contextlib import contextmanager
from functools import cache
from pathlib import Path

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey, MLDSA87PublicKey

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "rime" / "reference"))
NAMES = "fips suites core keygen sign open_form clear_form shaped stamped plain two_signers repair honest".split()
MODULES = [importlib.import_module(name) for name in NAMES]
fips, suites, core, keygen, sign, open_form, clear_form, shaped, stamped, plain, two_signers, repair, honest = MODULES
Abort, Record, le, split, xor, q = core.Abort, core.Record, core.le, core.split, core.xor, core.q


def fresh(label, size=32):
    """Bytes of a source, fixed by a label so that a run repeats."""
    return fips.shake256(b"play/" + str(label).encode()).read(size)


def yes(*_): return True


@contextmanager
def changed(name, new):
    """Inside the block each module of the reference that holds this name calls new(old, ...) in its place."""
    old = [(m, getattr(m, name)) for m in MODULES if hasattr(m, name)]
    first = old[0][1]
    for m, _ in old:
        setattr(m, name, lambda *a, **k: new(first, *a, **k))
    try:
        yield
    finally:
        for m, f in old:
            setattr(m, name, f)


def without(tag, place):
    """Inside the block the part at this place of H under this tag is empty, for all parties."""
    return changed("H", lambda H, P, t, parts, *size: H(P, t, [b"" if (t, k) == (tag, place) else x for k, x in enumerate(parts)], *size))


@cache
def born(byte, T, N, label="key", fewer=0, run=0):
    """An honest key generation: seeds, description, recovery data and shares. The label fixes the seeds, and run the
    bytes of the run. A run that ends at the key check is made again on further bytes."""
    P = suites.params(suites.suite_of(byte), T, N, fewer)
    for again in range(20):
        world = honest.World(fresh(label))
        identity = world.fresh
        world.fresh = lambda name, size=32: identity(name if name.startswith("identity") else f"{name}/{run}/{again}", size)
        try:
            seeds, data = world.make_key(P)
        except Abort:
            continue
        shares = {i: keygen.recover(seed, world.description, data) for i, seed in seeds.items()}
        return Record(P=P, world=world, seeds=seeds, description=world.description, data=data, shares=shares, g=shares[1].g)


def pieces(key):
    """All pieces of a key, for a judge."""
    return {U: s for a in key.shares.values() for U, s in a.pieces.items()}


def secret(key): return sum(pieces(key).values())


def verifies(g, message, sig, ctx=b""):
    try:
        (MLDSA65PublicKey if g.P.suite.level == 65 else MLDSA87PublicKey).from_public_bytes(g.pk).verify(sig, message, ctx)
        return True
    except InvalidSignature:
        return False


def signs_alone(g, s1, message=b"never approved", ctx=b"", tries=32):
    """Whoever knows a short s1 with A s1 near t signs after a few tries, since it need not hide s1."""
    P, mu, s1 = g.P, fips.message_hash(g.pk, ctx, message), core.centred(s1)
    if np.abs(s1).max() > 2**12:
        return False
    for k in range(tries):
        y = core.unpack(fresh(f"forge/{k}", P.n1 * 19 // 8), 19) - 2**18
        w1 = fips.high_bits(core.image(P, g.rho, np.concatenate([y, np.zeros(P.n2, np.int64)])))
        ctilde = fips.shake256(mu + fips.w1_encode(w1)).read(P.dsa.ctilde)
        c = fips.sample_in_ball(P.suite.level, ctilde)
        sig = core.combine(g, Record(c=c, w1=w1, ctilde=ctilde), (y + core.times(c, s1)) % q)
        if sig and verifies(g, message, sig, ctx):
            return True
    return False


def divide(x, d):
    """x / d in R_q for each polynomial of x, or None if d is no unit."""
    d = fips.ntt(d % q)
    if not d.all():
        return None
    return fips.ntt_inverse(fips.ntt(x % q) * np.array([pow(int(v), -1, q) for v in d.flatten()]) % q).flatten()


def solve_mod(p, rows):
    """The s with c s = x modulo a small prime p for each pair (c, x) of rows, for each polynomial of x. None if the
    rows do not fix s."""
    M = np.concatenate([np.concatenate([np.array([core.rotate(c, e) for e in range(256)]).T, x.reshape(-1, 256).T], 1) for c, x in rows]) % p
    for col in range(256):
        live = np.flatnonzero(M[col:, col])
        if not len(live):
            return None
        M[[col, col + live[0]]] = M[[col + live[0], col]]
        M[col] = M[col] * pow(int(M[col, col]), -1, p) % p
        others = np.flatnonzero(M[:, col])
        others = others[others != col]
        M[others] = (M[others] - np.outer(M[others, col], M[col])) % p
    return None if M[256:].any() else M[:256, 256:].T.flatten()


def rest(key, corrupt, S):
    """The first part of the summed shares of the corrupt signers in S, mod q. It is what these parties can form."""
    P = key.P
    return sum(core.share(P, key.shares[i].pieces, i, S)[:P.n1] for i in S if i in corrupt) * pow(P.L, -1, q) % q


def unmasked(a, i, S, lb, k, z):
    """The response z of party i on attempt k, less the masks on the pair keys of the corrupt parties whose shares are in a."""
    for l, b in a.items():
        if l in S and l != i:
            z = z - (1 if l > i else -1) * core.mask(b.g.P, b.pair[i], i, l, core.H(b.g.P, b"mask", [lb, le(k, 2)]))
    return z % q


def responses(P, value):
    """The reply to Sign in the masked form, as a map from attempt to response."""
    head = (P.K + 7) // 8
    flags = core.unpack(value[:head], 1)[:P.K]
    return dict(zip(map(int, np.flatnonzero(flags)), (core.unpack(z, 23) for z in split(value[head:], 23 * P.n1 // 8))))


def label(co):
    """The label lb of a session, as its coordinator forms it from public values after Reveal."""
    P, ms = co.P, co.m.values()
    hds = [b"".join(m.hd for m in ms)] * P.bound
    ssid = sign.session_id(co.g, co.mu, co.S, [m.cm for m in ms], core.pack(co.total, sign.pad_bits(P)), hds=hds)
    return core.H(P, b"challenges", [ssid, b"".join(p.ctilde if p else bytes(P.dsa.ctilde) for p in co.picks)])


def session(signers, message, name, ctx=b"", handles=None, salts=None, approves=yes):
    """One session of the masked form under the coordinator of the reference. Gives the coordinator, the replies to
    Sign and the next handles."""
    g = next(iter(signers.values())).g
    handles = handles or {i: x.offer(fresh(f"{name}/offer/{i}", 48)) for i, x in signers.items()}
    co = sign.Session(g, handles)
    asks = co.commit_requests(salts or {i: fresh(f"{name}/salt/{i}") for i in signers})
    after = co.take_commitments({i: signers[i].commit(b, fresh(f"{name}/next/{i}", 48)) for i, b in asks.items()})
    opened = {i: signers[i].reveal(b, approves) for i, b in co.reveal_requests(ctx, message).items()}
    return co, {i: signers[i].sign(b) for i, b in co.sign_requests(opened).items()}, after
