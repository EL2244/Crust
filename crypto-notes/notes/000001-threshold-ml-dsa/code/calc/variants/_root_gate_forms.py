"""Strings, keys and certified schemes for root_gate_inputs.py.

The strings are those of specs/nilas-root.md, byte for byte. Signatures are stock ML-DSA-65. A certified scheme is ideal:
a key is one stock key pair, honest members vouch only for keys that their list made, and such a key signs only what its honest signers approved.
"""
import functools
import hashlib
import importlib
import sys
from datetime import datetime, timedelta
from pathlib import Path

import numpy as np
from Cryptodome.Hash import cSHAKE256
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PrivateKey, MLDSA65PublicKey

CODE = Path(__file__).resolve().parents[2]
sys.path.append(str(CODE / "rime" / "reference"))
fips = importlib.import_module("fips")
PK, SIG, LAST = 1952, 3309, 253402300799
CONTEXT = dict(nilas=b"nilas-root/certificate", flurry=b"nilas-root/flurry", range=b"nilas-root/range-keys", other=b"nilas-root/other")
UNIT = dict(nilas=b"", flurry=b"flurry", range=b"range-keys")      # the kind "other" has no unit
VOUCH = dict(nilas=b"nilas/vouch", flurry=b"flurry/vouch", range=b"range-keys/vouch", other=b"other/vouch")
PURE, HASHED = bytes.fromhex("0609608648016503040312"), bytes.fromhex("0609608648016503040321")      # ML-DSA-65, and HashML-DSA-65 with SHA-512
SHA512 = bytes.fromhex("0609608648016503040203")


def G(label, x, n): return cSHAKE256.new(x, custom=label).read(n)
def le(x, n): return int(x).to_bytes(n, "little")
def formatted(ctx, msg): return bytes([0, len(ctx)]) + ctx + msg
def hashed(ctx, digest): return bytes([1, len(ctx)]) + ctx + SHA512 + digest
def mu_of(pk, m): return hashlib.shake_256(hashlib.shake_256(pk).digest(64) + m).digest(64)
def reserved(ctx): return ctx == b"" or ctx.startswith(b"nilas-root/")


@functools.lru_cache(None)
def stock(seed):
    sk = MLDSA65PrivateKey.from_seed_bytes(seed)
    return sk, sk.public_key().public_bytes_raw()


def verifies(pk, ctx, msg, sig):
    try:
        MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg, ctx)
        return True
    except (InvalidSignature, ValueError):
        return False


def verifies_internal(pk, m, sig):
    try:
        MLDSA65PublicKey.from_public_bytes(pk).verify_mu(sig, mu_of(pk, m))
        return True
    except (InvalidSignature, ValueError):
        return False


@functools.lru_cache(None)
def on_matrix(rho, seed):
    """A stock key pair on the matrix of rho."""
    s = fips.expand_s(65, hashlib.shake_256(seed).digest(64))
    t1, t0 = fips.power2round(fips.times_a(fips.expand_a(65, rho), s[:1280]) + s[1280:])
    pk = fips.pk_encode(rho, t1)
    return pk, (65, pk, seed, s[:1280], s[1280:], t0)


class Pair:
    """A key pair. With rho it lies on this matrix."""

    def __init__(k, seed, rho=None):
        k.rho = rho
        k.sk, k.pk = on_matrix(rho, seed)[::-1] if rho else stock(seed)

    def sign(k, ctx, msg): return fips.sign(k.sk, ctx, msg, bytes(32)) if k.rho else k.sk.sign(msg, ctx)


def derive(pk, t, chain, a):
    """The child of a key under the label a, with the first part of its shift, or None (the input of the hash is framed in a shorter way)."""
    g = fips.expand_s(65, G(b"derived-keys/derive", pk[:32] + fips.pack(t, 23) + chain + a, 96)[32:])
    t1, t0 = fips.power2round(t + fips.times_a(fips.expand_a(65, pk[:32]), g[:1280]) + g[1280:])
    return (fips.pk_encode(pk[:32], t1), g[:1280]) if np.sort(np.abs(t0).reshape(6, 256))[:, -49:].sum(1).max() + 196 <= 49 * 2**12 else None


def shifted(pk, child, g1, sig):
    """Finish: the signature under the child from a session under the key."""
    c, A, z = fips.sample_in_ball(65, sig[:48]), fips.expand_a(65, pk[:32]), fips.GAMMA1 - fips.unpack(sig[48:3248], 20)
    w1 = fips.use_hint(fips._hint_decode(fips.MLDSA[65], sig[3248:]), fips.times_a(A, z) - fips._times(c, fips.unpack(pk[32:], 10) << 13))
    z = z + fips._times(c, g1)
    r = fips.times_a(A, z) - fips._times(c, fips.unpack(child[32:], 10) << 13)
    h = (fips.high_bits(r) != w1).astype(np.int64)
    return fips.sig_encode(65, sig[:48], z, h) if np.abs(z).max() < fips.GAMMA1 - 196 and (fips.use_hint(h, r) == w1).all() and h.sum() <= 55 else None


def terms(first, last, note=b""): return le(first, 8) + le(last, 8) + le(len(note), 1) + note


def read_terms(x, at=0):
    """Dates, free bytes and the end of the terms, or None."""
    if len(x) < at + 17 or len(x) < at + 17 + x[at + 16]:
        return None
    return int.from_bytes(x[at:at + 8], "little"), int.from_bytes(x[at + 8:at + 16], "little"), x[at + 17:at + 17 + x[at + 16]], at + 17 + x[at + 16]


def host_name(x):
    labels = x.split(b".")
    good = lambda w: 0 < len(w) < 64 and all(c in b"abcdefghijklmnopqrstuvwxyz0123456789-" for c in w) and b"-" not in (w[:1], w[-1:])
    return len(x) <= 253 and all(map(good, labels)) and not labels[-1][:1].isdigit()


def named(note, suffix): return note == suffix or suffix[:1] == b"." and note.endswith(suffix) and host_name(note)
def overlap(a, b): return bool(a and b) and (a == b or a[:1] == b"." and b.endswith(a) or b[:1] == b"." and a.endswith(b))


# DER

def tlv(tag, v): return bytes([tag]) + (bytes([0x82, len(v) >> 8, len(v) & 255]) if len(v) > 255 else bytes([0x81, len(v)]) if len(v) > 127 else bytes([len(v)])) + v
def seq(*v): return tlv(0x30, b"".join(v))
def part(arc, text): return tlv(0x31, seq(bytes([6, 3, 0x55, 4, arc]), tlv(0x13, text)))
def name(unit, data): return seq(part(11, unit) * bool(unit), part(46, data.hex().encode()))
def extension(arc, critical, v): return seq(tlv(6, bytes([0x55, 0x1d, arc])), b"\x01\x01\xff" * critical, tlv(4, v))
def purpose(arc): return tlv(6, bytes([0x2b, 6, 1, 5, 5, 7, 3, arc]))
def bits(x): return tlv(3, b"\0" + x)


def time(t):
    d = datetime(1970, 1, 1) + timedelta(seconds=t)
    return tlv(0x18, d.strftime("%Y%m%d%H%M%SZ").encode()) if d.year >= 2050 else tlv(0x17, d.strftime("%y%m%d%H%M%SZ").encode())


def body(rpk, serial, dates, subject, pk, more, alg=PURE):
    d = G(b"nilas-root/anchor", rpk, 56)
    return seq(tlv(0xa0, b"\x02\x01\x02"), tlv(2, bytes([serial[0] & 0x3f | 0x40]) + serial[1:20]), seq(alg), name(b"", d[40:]), seq(*map(time, dates)), subject, seq(seq(PURE), bits(pk)), tlv(0xa3, seq(more)))


def x509_string(rpk, unit, lid, pk, tm, alg=PURE, last=b""):
    """The string of section 3, or None. alg and last serve plays only."""
    first, end, note, _ = read_terms(tm)
    if not first <= end <= LAST or note and not host_name(note) or len(pk) != PK:
        return None
    more = extension(19, True, seq()) + extension(15, True, b"\x03\x02\x07\x80") + extension(37, False, seq(purpose(1), purpose(2)) if note else seq(purpose(36)))
    more += extension(35, False, seq(tlv(0x80, G(b"nilas-root/anchor", rpk, 56)[:20]))) + (extension(17, False, seq(tlv(0x82, note))) if note else b"") + last
    return body(rpk, G(b"nilas-root/serial", lid + pk + tm, 20), (first, end), name(unit, lid), pk, more, alg)


def certificate(string, sig, alg=PURE): return seq(string, seq(alg), bits(sig))


def anchor(rpk):
    d = G(b"nilas-root/anchor", rpk, 56)
    more = extension(19, True, seq(b"\x01\x01\xff\x02\x01\x00")) + extension(15, True, b"\x03\x02\x02\x04") + extension(14, False, tlv(4, d[:20]))
    return certificate(body(rpk, d[20:40], (0, LAST), name(b"", d[40:]), rpk, more), b"")


# Lists and certificates

def encode(T, last, keys): return bytes([65, T, len(keys)]) + le(last, 8) + b"".join(keys)
def keys_of(x): return [x[11 + PK * j:11 + PK * (j + 1)] for j in range(x[2])]
def label(kind, x, digest): return G(VOUCH[kind][:-5] + b"list", x + (digest if kind == "flurry" else b""), 64)


def statement(kind, lid, S, kid, pk, tm):
    return lid + {"nilas": bytes([len(S), *S]), "flurry": kid}.get(kind, b"") + pk + tm


def check(kind, x, digest, cert):
    """CheckCertificate of the kind, with a certificate as fields. It gives lid, key and terms, or None. The test on rho is the caller's."""
    keys, lid, S, tm = keys_of(x), label(kind, x, digest), cert["S"], read_terms(cert["terms"])
    good = len(set(keys)) == len(keys) and len(S) == x[1] == len(cert["vouches"]) and all(0 < a < b for a, b in zip(S, [*S[1:], len(keys) + 1])) and len(cert["pk"]) == PK
    good = good and tm and tm[3] == len(cert["terms"]) and tm[0] <= tm[1] <= int.from_bytes(x[3:11], "little")
    st = good and statement(kind, lid, S, cert["kid"], cert["pk"], cert["terms"])
    return (lid, cert["pk"], cert["terms"]) if good and all(verifies(keys[j - 1], VOUCH[kind], st, v) for j, v in zip(S, cert["vouches"])) else None


class Group:
    """A member list of one kind. bad holds the places whose identity keys the adversary has."""

    def __init__(g, n, kind, T, N, bad=(), last=2 * 10**9, ids=None, rho=None, digest=None):
        g.n, g.kind, g.T, g.bad, g.rho, g.said = n, kind, T, set(bad), rho, set()
        g.ids = ids or [Pair(n.rng.bytes(32)) for _ in range(N)]
        g.list, g.digest = encode(T, last, [k.pk for k in g.ids]), digest or n.rng.bytes(64)
        g.lid = label(kind, g.list, g.digest)

    def vouch(g, key, tm, S, kind=None, digest=None):
        kind, kid = kind or g.kind, bytes(64)
        st = statement(kind, label(kind, g.list, digest or g.digest), S, kid, key.pk, tm)
        return dict(S=list(S), kid=kid, pk=key.pk, terms=tm, vouches=[g.ids[j - 1].sign(VOUCH[kind], st) for j in S])

    def make(g, tm, rho=None):
        """An honest key with its certificate."""
        key = Pair(g.n.rng.bytes(32), rho or g.rho)
        return key, g.vouch(key, tm, range(1, g.T + 1))

    def forge(g, key, tm, **more):
        """The corrupt places vouch for a key of the adversary. Where they are too few, the other vouches are its own signatures."""
        S = sorted(sorted(range(1, len(g.ids) + 1), key=lambda j: j not in g.bad)[:g.T])
        cert = g.vouch(key, tm, S, **more)
        cert["vouches"] = [v if j in g.bad else key.sign(b"", v) for j, v in zip(S, cert["vouches"])]
        return cert
