"""Parties for smoothed_inputs_toy.py: hosts with a disk, the signing steps of the smoothed rounding, and the secret rounding on the engine of _seed_engine.py.

A host reads its own disk, its own memory and messages. Values have the full size of ML-DSA-65. The adversary reads corrupt hosts and all messages.
In the forms "fine" and "packed" the counter stands in for the ledger of the capped window.
"""
import copy
import hashlib
from itertools import combinations
from types import SimpleNamespace as Box

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

import _fips204 as M
import _seed_programs as E
from _inputs_kit import H, Net, Party, Refused, controls, flow, rising, step
from _ntt_layers import intt, ntt

Q, PR, G, MARGIN = M.Q, 2**20 - 3, 2 * M.G2, 196
B, K2, P, F = E.B, E.K, E.P, E.F
centre = M.centre


def draw(*label): return np.random.default_rng(int.from_bytes(flow(16, *label), "little"))
def pad(*label): return draw(*label).integers(0, PR, (5, 256))
def gauss(rng, width, shape): return np.rint(rng.normal(0, width, shape)).astype(np.int64)
def times(c, x): return centre(intt(ntt(c) * ntt(x) % Q))
def image(A, y): return intt(M.mat(A, ntt(y % Q)))
def index(W, n, down): return ((W % Q << n) + (0 if down else Q // 2)) // Q % 2**n
def form(ctx, msg): return bytes([0, len(ctx) % 256]) + ctx + msg
def mu_of(rec, Mp): return hashlib.shake_256(rec["tr"] + Mp).digest(64)
def ball(mu, w1): ct = M.challenge(mu, w1); return ct, M.sample_in_ball(ct)
def public(rho, t): pk = M.pk_encode(rho, M.power2round(t)[0]); return dict(rho=rho, t=t, pk=pk, A=M.expand_a(rho), tr=hashlib.shake_256(pk).digest(64))


def turn(c, x, mod):
    """c times x modulo mod, for a challenge c."""
    return sum(int(c[j]) * np.concatenate([-x[..., 256 - j:], x[..., :256 - j]], -1) for j in np.flatnonzero(c)) % mod


def lagrange(S, i, mod=PR, at=0):
    r = 1
    for l in S:
        if l != i:
            r = r * (at - l) * pow(i - l, -1, mod) % mod
    return r


def share(rng, x, degree, N, mod, slots=(0,)):
    """Points of a uniform polynomial of this degree whose values at the slots are x[0], x[1], ..."""
    free = [N + 1 + i for i in range(degree + 1 - len(slots))]
    at = dict(zip(list(slots) + free, list(x) + [rng.integers(0, mod, x[0].shape) for _ in free]))
    return {j: sum(v % mod * lagrange(at, a, mod, j) % mod for a, v in at.items()) % mod for j in range(1, N + 1)}


def encoded(rec, ct, z, w1):
    """Hints from w1. Gives the string of a signature, or None if the norm or the number of hints passes its bound."""
    h = M.high_bits(image(rec["A"], z) - times(M.sample_in_ball(ct), M.power2round(rec["t"])[0] << M.D)) != w1
    return None if abs(z).max() >= M.G1 - M.BETA or h.sum() > M.OMEGA else M.sig_encode(ct, z, h)


def verifies(rec, sig, ctx, msg):
    """OpenSSL's verifier."""
    try:
        mldsa.MLDSA65PublicKey.from_public_bytes(rec["pk"]).verify(sig, msg, ctx or None)
    except InvalidSignature:
        return False
    return True


def signature(rec, ct, z, w1, ctx, msg):
    """The signature that these values give, or None."""
    sig = encoded(rec, ct, z, w1)
    return sig if sig and verifies(rec, sig, ctx, msg) else None


def code_holds(code, f):
    """Each row has f or f + 1 ones, and each sum of two or more rows has f + 1 or more odd entries."""
    k = max(code).bit_length()
    odd = lambda rows: sum(bin(c & rows).count("1") % 2 for c in code)
    return all(odd(r) in (f, f + 1) if r & (r - 1) == 0 else odd(r) > f for r in range(1, 2**k)) and 1536 % k == 0


def describe(N, T, f, form, **more):
    fine = "fine" in form or form == "packed"
    d = dict(N=N, T=T, f=f, form=form, L=4, b=16 if fine else 7, r=10, sy=120000 / N**.5, sn=600 if fine else 11100 / N**.5, ss=20, code=(1,) * f, degree=f, dealer=b"dealer", lasting=False, slots=(0, Q - 1))
    return d | more


class Disk:
    """The states that were ever written. The adversary may set it back."""

    def __init__(d): d.states, d.at, d.ok = [dict(desc={}, rec={}, count={}, kept={})], 0, set()


class Held(dict):
    """Keys by pair or set. A key that is not held refuses the step, or reads as zeros once this refusal is dropped."""

    def __missing__(k, name):
        k.host.need(held_keys=False)
        return bytes(32)


class Host(Party):
    """One process. It reads its disk once, at its start."""

    def __init__(s, net, j, disk=None, corrupt=False):
        super().__init__(net, j, corrupt)
        s.j, s.disk = j, disk or Disk()
        s.at, s.st, s.nonce, s.late, s.did = s.disk.at, copy.copy(s.disk.states[s.disk.at]), {}, None, []
        s.batch = {} if s.uses("memory") else copy.deepcopy(s.st["kept"])

    def uses(s, rule):
        """For rules that change how a value is formed. Corrupt parties form it as honest ones do, so that sums open."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def write(s, **change):
        s.need(whole_state=s.disk.at == s.at)
        s.st = {k: v | change.get(k, {}) for k, v in s.st.items()}
        s.disk.states.append(s.st)
        s.disk.at = s.at = len(s.disk.states) - 1

    def describe(s, d):
        """From the caller."""
        try:
            s.need(sizes=d["f"] < d["T"] <= d["N"] and (d["form"] == "ideal" or 0 < 2 * d["f"] < d["N"]), slots=len(set(d["slots"]) - set(range(1, d["N"] + 1))) == 2, code=lambda: code_holds(d["code"], d["f"]),
                   merge=not d.get("few") or d.get("apart") or 2 * d["few"] > d["N"] + d["f"])
        except Refused as e:
            return s.net.refused.append((s.j, "describe", e.args[0]))
        s.write(desc={H(d): d})

    def approve(s, kid, *what):
        """From the caller: a set with a size, or a context with a message."""
        if isinstance(what[0], bytes) and s.keeps("context") and len(what[0]) > 255:
            return s.net.refused.append((s.j, "approve", "context"))
        s.disk.ok.add((kid,) + what)

    def approved(s, kid, Mp):
        mine = [x[1:] for x in s.disk.ok if isinstance(x[1], bytes) and (x[0] == kid or not s.keeps("approval key"))]
        return any(Mp == (form(*x) if s.keeps("format") else x[1]) or Mp == form(*x) for x in mine)

    @step("link", "name", "number", "salt", "rho", "t", "keys", "kid?", "under?")
    def take(s, link, name, number, salt, rho, t, keys, kid=None, under=None):
        """A deal. The link is ideal: it names its far end truly, and delivers what this end sent to this holder, any number of times."""
        if H(link, s.j, name, number, salt, rho, t, keys) not in s.net.links:
            raise Refused("link")
        name = name if s.uses("named deal") or under is None else under
        if name not in s.st["desc"] or number != s.j:
            raise Refused("held")
        d = s.st["desc"][name]
        s.need(dealer=link == d["dealer"])
        if s.uses("form kid") or kid is None:
            kid = H("dealt", salt, d, rho, t, link)
        s.need(once=kid not in s.st["rec"])
        s.write(rec={kid: dict(d=d, origin=link, **public(rho, t), **keys)}, count={kid: 0})
        return kid

    @step("kid")
    def report(s, kid):
        r = s.rec(kid)
        return dict(kid=kid, tr=r["tr"], name=H(r["d"]), origin=r["origin"] if s.uses("link origin") else r["d"]["dealer"])

    def rec(s, kid):
        if kid not in s.st["rec"]:
            raise Refused("held")
        return s.st["rec"][kid]

    def key(s, r, kid, l):
        """The layer key toward l."""
        pairs = Held(r["pairs"])
        pairs.host = s
        return flow(32, "layer", pairs[min(s.j, l), max(s.j, l)], kid)

    @step("kid")
    def hello(s, kid):
        s.rec(kid)
        s.nonce[kid] = s.fresh(64)
        return s.nonce[kid], None if s.rec(kid)["d"].get("apart") else s.st["count"][kid]

    def join(s, kid, S, K, roles, entries, row, makers):
        """The tests of Prepare and the write of the counter. Gives the batch."""
        r = s.rec(kid)
        d = r["d"] if s.uses("row") else r["d"] | (row or {})
        N, S = d["N"], tuple(S)
        if d.get("few"):      # the form in which a set of holders prepares
            s.need(set=makers is not None and rising(makers) and len(makers) == d["few"] and set(S) <= set(makers) <= set(range(1, N + 1)))
        makers = tuple(range(1, N + 1)) if makers is None or s.uses("makers") and not d.get("few") else tuple(makers)
        s.need(members=all(1 <= i <= N for i in S), rising=rising(S), size=len(S) >= d["T"], batch_size=1 <= K <= min(d["L"], 42))
        if sorted(entries) != sorted(makers) or s.j not in makers:
            raise Refused("fields")
        apart = d.get("apart")      # counters that do not merge: entries hold none
        s.need(set_approved=(kid, S, K) in s.disk.ok, counter_range=apart or all(0 <= l <= d["L"] for _, l in entries.values()),
               nonce=kid in s.nonce and s.nonce[kid] == entries[s.j][0], own_counter=apart or entries[s.j][1] >= s.st["count"][kid] or not s.counts(S))
        s.roles(d, S, roles, makers)
        if s.keeps("spend"):
            s.nonce.pop(kid, None)
        count = K + (s.st["count"][kid] if apart else max(l for _, l in entries.values()))
        count = count if s.uses("no wrap") else count % 2**32
        s.need(cap=count <= d["L"], own_limit=not apart or count * (N - d["f"]) <= (d["few"] - d["f"]) * d["L"])
        if not s.counts(S):
            pass
        elif s.keeps("write first"):
            s.write(count={kid: count})
        else:
            s.st = s.st | dict(count=s.st["count"] | {kid: count})
        rid = H("name", kid, S, K, roles, entries, row, makers)
        s.batch[rid] = b = Box(kid=kid, rid=rid, d=d, S=S, K=K, roles=roles, entries=entries, makers=makers, token={}, bound={}, passed=False)
        return b, r

    def counts(s, S): return True

    def held(s, rid, k):
        b = s.batch.get(rid)
        if b is None or k not in b.token:
            raise Refused("held")
        return b, s.rec(b.kid)

    def ends(s, b, **tests):
        """Tests of tags and MACs. A failure ends the batch."""
        try:
            s.need(**tests)
        except Refused:
            if s.keeps("abort"):
                del s.batch[b.rid]
            raise

    def bind(s, b, k, Mp):
        s.need(deliver=b.passed, unbound=k not in b.bound, approved=lambda: s.approved(b.kid, Mp))
        b.bound[k] = Mp

    def respond(s, b, r, k, Mp, ct, c, S, *more):
        """The response under pads and masks. It erases the token."""
        y = b.token.pop(k).y if s.keeps("erase") else b.token[k].y
        name = (b.rid, k) + ((Mp,) if s.uses("request in masks") else ()) + ((ct,) if s.uses("challenge in masks") else ()) + more
        z = y + turn(c, lagrange(S, s.j) * r["share"] % PR, PR)
        z += sum(pad("hand", s.key(r, b.kid, j), b.rid, k, j, s.j) for j in b.makers if j not in b.S)
        z += sum((1 if l > s.j else -1) * pad("mask", s.key(r, b.kid, l), name, min(l, s.j), max(l, s.j)) for l in b.S if l != s.j)
        return z % PR

    def hand(s, b, r, k, y): return (y - sum(pad("hand", s.key(r, b.kid, i), b.rid, k, s.j, i) for i in b.S)) % PR


class Reader(Party):
    """Whoever publishes a key, and an honest coordinator at Combine."""

    @step("d", "pk", "reports")
    def publish(s, d, pk, reports):
        said = list(reports.values())
        s.need(all_report=sorted(reports) == list(range(1, d["N"] + 1)), origin=all((x["name"], x["origin"]) == (H(d), d["dealer"]) for x in said),
               public_key=all((x["kid"], x["tr"]) == (said[0]["kid"], hashlib.shake_256(pk).digest(64)) for x in said))
        return pk

    def combine(s, rec, ctx, msg, w1, parts):
        sig = encoded(rec, M.challenge(mu_of(rec, form(ctx, msg)), w1), centre(sum(parts), PR), w1)
        try:
            s.need(verify=lambda: sig is None or verifies(rec, sig, ctx, msg))
        except Refused as e:
            return s.net.refused.append((s.name, "combine", e.args[0]))
        return sig
