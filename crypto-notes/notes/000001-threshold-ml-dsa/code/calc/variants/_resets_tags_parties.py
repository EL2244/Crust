"""Parties of Nilas with handles and tags (proofs/resets-short-keys.md, section 4, Table A), for resets_tags_inputs.py.

Shares, nonces, challenges, vouches, signatures and ML-KEM-1024 are those of the references in specs/reference at real parameters. G is SHAKE256 on label and input.
need() holds the tests of the table, on() the rules that say how a value is formed, and base() the tests of the printed steps, which are never dropped.
"""
import copy
import hashlib
import importlib
import struct
import sys
from pathlib import Path

import numpy as np

from _inputs_kit import Net, Party, Refused, flow, rising, step, xor

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "specs" / "reference"))
R, MLKEM = importlib.import_module("nilas"), importlib.import_module("flurry")
Obj, Q, K, L, H, X, pack, mul, matvec, Draw, Enc, Dec = (getattr(R, n) for n in "Obj Q K L H X pack mul matvec Draw Enc Dec".split())
PAIR, ZERO = b"flurry/pair", bytes(32)


class Links(Net):
    """The rules that are dropped, with ML-KEM-1024 in the place of the ideal KEM."""

    def pair(n, kind): return MLKEM.KeyGen_internal(n.rng.bytes(32), n.rng.bytes(32))[::-1]
    def encaps(n, ek, coins): return MLKEM.Encaps_internal(ek, coins)[::-1]
    def decaps(n, dk, ct): return MLKEM.Decaps(dk, ct)


class St:
    def __init__(s, d): s.h, s.at, s.buf = hashlib.shake_256(d), 0, b""
    def read(s, n):
        if s.at + n > len(s.buf): s.buf = s.h.digest(max(2 * len(s.buf), s.at + n, 4096))
        s.at += n
        return s.buf[s.at - n:s.at]


G = R.G = lambda label, x: St(bytes([len(label)]) + label.encode() + x)
def b(*v): return bytes(v)
def on(net, rule): net.met.add(rule); return rule not in net.drop
def base(ok):
    if not ok: raise Refused("base")
def rho_of(domain): return G("rho", domain).read(32)
def A(domain): return R.ExpandA(rho_of(domain))
def fold(xs):
    out = ZERO
    for x in xs: out = xor(out, x)
    return out


# ---- values that all roles form alike ----
def digest(net, d, design="nilas"):
    design = design if on(net, "prefix") else "flurry"
    return G(design + "/kem-keys", (G(design + "/rho", d.domain).read(32) if on(net, "lid covers rho") else b"") + b"".join(d.eks)).read(64)
def lid_from(net, raw, dg, design="nilas"): return G((design if on(net, "prefix") else "flurry") + "/list", raw + dg).read(64)
def lid_of(net, d): return G("nilas/list", d.raw).read(64) if d.form == "printed" else lid_from(net, d.raw, digest(net, d, d.design), d.design)
def pair_key(net, ss, lid, i, j): return G("pair-key", ss + lid + (b(i, j) if on(net, "pair key names places") else b"")).read(32)
def link_of(net, k, kid, i, j):
    return G("link", k + (kid if on(net, "link names kid") else b"") + (b(min(i, j), max(i, j)) if on(net, "link names places") else b"")).read(32)
def handle_of(net, d, seed, hedge, kid, drawn):
    return G("handle", (seed if on(net, "seed in handle") else b"") + hedge + kid + (drawn.to_bytes(4, "little") if on(net, "drawn in handle") else b"")).read(d.size)
def label(kid, hs): return G("label", kid + b"".join(hs)).read(64)
def padded(net, kid, i, lab, op, bw): return R.padded("nonce", kid + b(i) + (lab if on(net, "lab in commitment") else b"") + op, bw)
def content(net, kid, mu, lab, F, salt, total, bw):
    parts = (("mu", mu), ("lab", lab), ("F", b"".join(F)), ("salt", salt), ("sum", pack(total, bw)))
    return G("content", kid + b"".join(v for n, v in parts if on(net, "cd covers " + n))).read(64)
def tag(net, link, kid, cd, j, l):
    return G("tag", link + kid + (cd if on(net, "tag names cd") else b"") + (b(j, l) if on(net, "tag names direction") else b"")).read(32)
def seal(net, cd, i, key): return G("seal", cd + b(i) + key).read(48) if on(net, "seal") else bytes(48)
def spin(kid, mu, salt, F): return R.exponents(G("spin", kid + mu + salt + b"".join(F)), len(F))
def challenge(net, d, kid, S, mu, lab, F, salt, total, ops):
    """Lines 2 to 4 of Answer. It gives the rotations and the challenge, or None at a false opening."""
    g, bw = spin(kid, mu, salt, F), d.row.bw
    if len(ops) != len(S): return None
    for e, j, f, op in zip(g, S, F, ops):
        cm, pad = padded(net, kid, j, lab, op, bw)
        if cm != f or len(op) != 48: return None
        total = total - X(e, pad)
    R.CONFIG.domain = d.domain
    return g, R.Challenge(Dec(total % (1 << bw), bw), mu, d.row)
def draw_share(seed, lasting, lid, i, d):
    st = G("draw-share", seed + lasting + lid + b(i))
    op, hedge, s1, s2 = st.read(48), st.read(64), Draw(st, R.US1, L), Draw(st, d.row.us2, K)
    cm, pad = R.padded("share", lid + b(i) + op, 0)
    return op, hedge, s1, cm, (matvec(A(d.domain), s1) + s2 + pad) % Q
def draw_nonce(net, d, st, kid, i, lab):
    op, y1, y2 = st.read(48), Draw(st, d.row.uy1, L), Draw(st, d.row.uy2, K)
    cm, pad = padded(net, kid, i, lab, op, d.row.bw)
    return op, y1, cm, (Enc((matvec(A(d.domain), y1) + y2) % Q, d.row.bw) + pad) % (1 << d.row.bw)
def key_of(d, lid, S, F, ops, kid, total): return rho_of(d.domain) + pack(R.Power2Round(R.OpenSum("share", lid, bytes(S), F, ops, R.exponents(G("turn", kid), d.T), total, 0))[0], 10)
def kid_of(d, lid, S, F, salt, terms): return G("key", lid + b(d.T) + bytes(S) + b"".join(F) + salt + terms).read(64)
def sealed(x): return x, flow(32, "store", x)


def describe(T, pks, eks, domain, form="tags", design="nilas", B=None, P=640, width=4, size=32):
    """What a caller sets: list, KEM keys, domain and form. B, P, width and size replace the budget, the peak, the bytes of drawn and those of a handle in some plays. The cap L follows B."""
    raw = b(65, T, len(pks)) + struct.pack("<Q", 1000) + b"".join(pks)
    lst = R.parse_list(raw)
    row = Obj(**vars(lst.row) | ({"B": B, "L": B // 49} if B else {}))
    return Obj(raw=raw, T=T, N=lst.N, key=lst.key, not_after=lst.not_after, eks=tuple(eks), domain=domain, form=form, design=design, row=row, P=P, width=width, size=size)


class Host(Party):
    """One party: a disk, the descriptions that its caller set, and the memory of one process."""

    def __init__(s, net, name, corrupt=False, dk=None):
        super().__init__(net, name, corrupt)
        s.sk, s.lasting, (s.dk, s.ek) = R.KeyGen_internal(s.fresh()), s.fresh(64), dk or net.pair("kem")
        s.descs, s.disk, s.passed, s.image, s.stuck = [], {}, set(), {}, None
        s.runs, s.stores = {}, {}

    def copy(s): return copy.deepcopy(s, {id(s.net): s.net, id(s.descs): s.descs})
    def seed(s): return s.stuck or s.fresh(64)
    def sign(s, m, ctx): return R.MLDSA_Sign(s.sk, m, ctx, s.fresh())
    def approve(s, run, ctx, M): s.runs[run].approved.append((ctx, M))
    def leak(s, run): return copy.deepcopy(vars(s.runs[run]), {id(s.runs[run].d): s.runs[run].d}) | {"lasting": s.lasting}
    def save(s): s.image = copy.deepcopy(s.runs, {id(r.d): r.d for r in s.runs.values()})

    def restart(s):
        s.runs, s.stores = {} if s.keeps("restart ends runs") else s.image, {}
        for lid, (x, check) in s.disk.items():
            if check == flow(32, "store", x) or not s.keeps("check value"): s.stores[lid] = x

    def find(s, lid, rho=None):
        got = [d for d in s.descs if lid_of(s.net, d) == lid and rho in (None, rho_of(d.domain))]
        base(got and s.sk.pk in got[0].key.values())
        return got[0], next(i for i, k in got[0].key.items() if k == s.sk.pk)
    def listed(s, d, i, at): s.need(**{"own KEM key at " + at: d.eks[i - 1] == s.ek}, KEM_keys_distinct=len(set(d.eks)) == d.N)
    def store(s, lid, x): s.disk[lid] = sealed(x); s.stores[lid] = x

    @step("lid")
    def claim(s, lid):
        d, i = s.find(lid); s.listed(d, i, "Claim")
        return s.sign(lid + b(i), PAIR)

    @step("lid", "claims")
    def pair(s, lid, claims):
        d, i = s.find(lid); s.listed(d, i, "Pair")
        s.need(one_Pair=("pair", lid) not in s.passed, claims=lambda: all(R.MLDSA_Verify(d.key[j], lid + b(j), claims.get(j, b""), PAIR) for j in range(i + 1, d.N + 1)))
        keys, out = {j: ZERO for j in d.key} | {i: s.fresh()}, {}
        for j in range(i + 1, d.N + 1):
            ct, ss = s.net.encaps(d.eks[j - 1], s.fresh())
            keys[j], out[j] = pair_key(s.net, ss, lid, i, j), (ct, s.sign(lid + b(i, j) + ct, PAIR))
        s.passed.add(("pair", lid)); s.store(lid, ("wait", lid, i, keys))
        return out

    @step("lid", "cts")
    def join(s, lid, cts):
        d, i = s.find(lid); base(s.stores.get(lid, ("",))[0] == "wait" and sorted(cts) == list(range(1, i)))
        s.need(own_KEM_key_at_Join=d.eks[i - 1] == s.ek, signed_ciphertexts=lambda: all(R.MLDSA_Verify(d.key[j], lid + b(j, i) + ct, sig, PAIR) for j, (ct, sig) in cts.items()),
               distinct_ciphertexts=len({ct for ct, _ in cts.values()}) == i - 1)
        s.store(lid, ("keys", lid, i, s.stores[lid][3] | {j: pair_key(s.net, s.net.decaps(s.dk, ct), lid, j, i) for j, (ct, _) in cts.items()}))
        return True

    @step("name", "by", "lid", "rho")
    def offer(s, name, by, lid, rho):
        d, i = s.find(lid, rho); base(name not in s.runs)
        op, hedge, s1, cm, body = draw_share(s.seed(), s.lasting, lid, i, d)
        s.runs[name] = Obj(d=d, lid=lid, i=i, by=by, op=op, hedge=hedge, s1=s1, cm=cm, stage="offer", kid=bytes(64), drawn=0, handles=set(), approved=[], tokens={}, bound={})
        return cm, body

    def run(s, run, by):
        base(run in s.runs); s.need(requester=s.runs[run].by == by)
        return s.runs[run]
    def form(s, r, asked): return r.d.form if s.keeps("form") or not asked else asked
    def cap(s, r): return 2 * (r.d.row.B // r.d.P if s.corrupt or s.keeps("cap reads P") else (r.d.row.B - 450) // 2402 + 1)

    @step("run", "by", "terms", "S", "F", "salt", "total", "store?")
    def open(s, run, by, terms, S, F, salt, total, store=None):
        r = s.run(run, by); base(r.stage == "offer"); del s.runs[run]
        d, i = r.d, r.i
        base(len(S) == len(F) == d.T and rising([0] + S) and S[-1] <= d.N and i in S and F[S.index(i)] == r.cm and total.max() < Q and R.fit(terms, d))
        kid = kid_of(d, r.lid, S, F, salt, terms)
        if d.form == "tags":
            x = s.stores.get(r.lid if s.keeps("store of this lid") or not store else store)
            base(x); s.need(store_of_Join=x[0] == "keys")
            r.link = {j: link_of(s.net, x[3][j], kid, i, j) for j in S if j != i}
            if not s.keeps("K stays with the host"): r.K = x[3]
        r.S, r.p, r.kid, r.F, r.total, r.terms, r.stage = S, S.index(i), kid, F, total, terms, "open"
        r.s1, r.made, r.drawn, r.handles, r.empty, r.lab = X(R.exponents(G("turn", kid), d.T)[r.p], r.s1), 0, 0, set(), True, b""
        s.runs[run] = r
        return r.op

    @step("run", "by", "ops")
    def finish(s, run, by, ops):
        r = s.run(run, by); base(r.stage == "open")
        try: pk = key_of(r.d, r.lid, r.S, r.F, ops, r.kid, r.total)
        except R.Abort: del s.runs[run]; raise Refused("base")
        r.tr, r.stage, r.revealed, r.ledger = H(pk, 64), "key", 0, np.zeros(128, np.int64)
        return s.sign(r.lid + b(r.d.T) + bytes(r.S) + pk + r.terms, R.VOUCH)

    @step("run", "by")
    def handle(s, run, by):
        r = s.run(run, by); top = 1 << 8 * r.d.width
        s.need(opened=r.stage != "offer", handle_cap=len(r.handles) < s.cap(r), drawn_range=r.drawn < top - 1)
        hd = handle_of(s.net, r.d, s.seed(), r.hedge, r.kid, r.drawn % top)
        r.drawn += 1; r.handles.add(hd)
        return hd

    @step("run", "by", "name", "hs", "form?")
    def commit(s, run, by, name, hs, form=None):
        r = s.run(run, by); base(r.stage != "offer" and name not in r.tokens and name not in r.bound); lab = b""
        if s.form(r, form) == "tags":
            if hs:
                base(len(hs) == r.d.T and all(len(h) == r.d.size for h in hs)); s.need(held=hs[r.p] in r.handles)
                if s.keeps("spent"): r.handles.discard(hs[r.p])
            else: s.need(empty_once=r.empty); r.empty = False
            lab = r.lab = label(r.kid, hs)
        base(r.made < r.d.row.L and (s.corrupt or len(r.tokens) < s.cap(r)))
        st = G("draw-nonce", s.seed() + r.hedge + r.kid + (lab if on(s.net, "lab in draw") else b"") + struct.pack("<I", r.made)); r.made += 1
        op, y1, cm, body = draw_nonce(s.net, r.d, st, r.kid, r.i, lab)
        r.tokens[name] = (y1, op, cm, lab)
        return cm, body

    @step("run", "by", "name", "salt", "F", "total", "ctx", "M", "lab?", "form?")
    def reveal(s, run, by, name, salt, F, total, ctx, M, lab=None, form=None):
        r = s.run(run, by); base(name in r.tokens)
        (y1, op, cm, kept), d = r.tokens.pop(name), r.d
        base((ctx, M) in r.approved and r.stage == "key" and len(F) == d.T and F[r.p] == cm and r.revealed < d.row.L and len(salt) == 32 and total.shape == (K, 256) and 0 <= total.min() and total.max() < 1 << d.row.bw)
        s.need(reserve_fits=lambda: (r.ledger + (d.P << 32) <= d.row.B << 32).all())
        res = (d.P << 32) * s.keeps("reserve taken")
        r.approved.remove((ctx, M)); r.ledger, r.revealed, mu = r.ledger + res, r.revealed + 1, R.mu_of(r.tr, ctx, M)
        if s.form(r, form) != "tags":
            r.bound[name] = (y1, mu, b"", F, salt, total, None, res, None)
            return op, {}
        if not s.corrupt and not s.keeps("lab kept"): kept = r.lab
        if lab and not s.keeps("lab formed"): kept = lab
        cd = content(s.net, r.kid, mu, kept, F, salt, total, d.row.bw)
        want = {j: tag(s.net, k, r.kid, cd, j, r.i) for j, k in r.link.items()}
        r.bound[name] = (y1, mu, kept, F, salt, total, fold(want.values()), res, want)
        return xor(op, seal(s.net, cd, r.i, fold(want.values()))), {j: tag(s.net, k, r.kid, cd, r.i, j) for j, k in r.link.items()}

    @step("run", "by", "name", "ops", "key")
    def answer(s, run, by, name, ops, key):
        r = s.run(run, by); base(name in r.bound)
        y1, mu, lab, F, salt, total, want, res, _ = r.bound.pop(name)
        try:
            if want is not None: s.need(key_test=key == want)
            got = challenge(s.net, r.d, r.kid, r.S, mu, lab, F, salt, total, ops); base(got)
        except Refused:
            if not s.keeps("reserve stays at an abort"): r.ledger = r.ledger - res
            raise
        g, (_, _, _, c) = got
        e = R.Charge(c); low = e.max() <= r.d.P << 32
        if low or s.keeps("refund at the peak"): r.ledger = r.ledger - res
        s.need(peak=low)
        r.ledger = r.ledger + e
        return X(g[r.p], y1) + mul(c, r.s1)

    @step("run", "by", "name")
    def expect(s, run, by, name):
        """A step that the table does not list: the tags that a bound nonce waits for."""
        r = s.run(run, by); s.need(no_step_shows_tags=False); base(name in r.bound)
        return r.bound[name][8]


class Verifier(Party):
    def __init__(s, net, d): super().__init__(net, "verifier"); s.raw, s.d, s.digest = d.raw, d, digest(net, d)

    @step("S", "pk", "terms", "vouch", "digest?")
    def check(s, S, pk, terms, vouch, digest=None):
        d, lids = s.d, [lid_from(s.net, s.raw, s.digest if s.keeps("verifier forms lid") or not digest else digest)]
        if not s.keeps("verifier takes one form"): lids.append(G("nilas/list", s.raw).read(64))
        base(len(S) == len(vouch) == d.T and rising([0] + S) and S[-1] <= d.N and R.fit(terms, d))
        base(any(all(R.MLDSA_Verify(d.key[j], lid + b(d.T) + bytes(S) + pk + terms, v, R.VOUCH) for j, v in zip(S, vouch)) for lid in lids))
        return pk


class Coordinator(Party):
    """The honest coordinator. lie(step, place, reply) stands for what the links deliver, so a corrupt signer may change its own replies there."""

    def __init__(s, net, d, hosts, S, name="lead"):
        super().__init__(net, name)
        s.d, s.hosts, s.S, s.lid, s.n, s.named, s.aside, s.retired = d, hosts, S, lid_of(net, d), 0, [], [], False
        s.lie, s.filed, s.first, s.ledger, s.open, s.last, s.slow, s.spare, s.flying = lambda what, j, reply: reply, [], True, np.zeros(128, np.int64), 0, None, [], [], []

    def ask(s, what, **each):
        out = {j: s.lie(what, j, getattr(s.hosts[j], what)(by=s.name, **{k: v[j] if isinstance(v, dict) else v for k, v in each.items()})) for j in s.S}
        if what != "answer" or not (s.keeps("nobody aside above the peak") and s.above): s.aside += [j for j in s.S if out[j] is None]
        return None if any(v is None for v in out.values()) else out

    def keygen(s, run):
        d, s.run, s.terms, s.above = s.d, run, struct.pack("<QQB", 1, 900, 0), False
        got = s.ask("offer", name=run, lid=s.lid, rho=rho_of(d.domain))
        F, salt = [got[j][0] for j in s.S], s.fresh()
        s.kid = kid_of(d, s.lid, s.S, F, salt, s.terms); a = R.exponents(G("turn", s.kid), d.T)
        total = sum(X(e, got[j][1]) for e, j in zip(a, s.S)) % Q
        if not (ops := s.ask("open", run=run, terms=s.terms, S=s.S, F=F, salt=salt, total=total)): return None
        s.t = {j: X(e, got[j][1] - R.padded("share", s.lid + b(j) + ops[j], 0)[1]) % Q for e, j in zip(a, s.S)}
        s.pk = key_of(d, s.lid, s.S, F, [ops[j] for j in s.S], s.kid, total)
        vouch = s.ask("finish", run=run, ops=[ops[j] for j in s.S])
        return vouch and dict(S=s.S, pk=s.pk, terms=s.terms, vouch=[vouch[j] for j in s.S])

    def stock(s, count):
        """Asks for handles ahead."""
        for _ in range(count):
            held = len(s.spare) + len(s.flying) * s.keeps("handles count until the Commit replies")
            if s.keeps("handles within the cap") and held >= 2 * (s.d.row.B // s.d.P): return
            if hs := s.ask("handle", run=s.run): s.spare.append(hs)

    def send_list(s): s.flying.append(s.spare.pop())  # the links hold this request for Commit back

    def commit(s, count=1, late=None):
        """Asks for commitments on count lists. The replies of the place late arrive in the reverse order."""
        got = []
        for _ in range(count):
            hs = [] if s.first else (s.spare.pop() if s.spare else s.ask("handle", run=s.run)) if s.keeps("unused handles") or not s.last else s.last
            if hs is None: return
            s.first, s.n, s.last, hs = False, s.n + 1, hs, [hs[j] for j in s.S] if hs else []
            if not (made := s.ask("commit", run=s.run, name=s.n, hs=hs)): return
            got.append((label(s.kid, hs), {j: (s.n, *made[j]) for j in s.S}))
        if late and not s.keeps("file by list"): got = [(lab, m | {late: other[late]}) for (lab, m), (_, other) in zip(got, got[::-1])]
        s.filed += got

    def sign(s, ctx, M, slow=False):
        """One session. With slow, the links hold the requests for Answer back until the call that s.slow keeps."""
        d, P = s.d, s.d.P << 32
        left = P if s.keeps("retire at P") else 450 << 32
        if (s.ledger + s.open * P + left > d.row.B << 32).any(): s.retired = not s.slow and (s.keeps("replace once nothing waits") or not s.open); return None
        if not s.filed and s.n >= d.row.L: s.retired = True; return None
        if not s.filed: s.commit()
        if not s.filed: return None
        (lab, m), salt, mu, s.above = s.filed.pop(0), s.fresh(), R.mu_of(H(s.pk, 64), ctx, M), False
        F, names = [m[j][1] for j in s.S], {j: m[j][0] for j in s.S}
        total = sum(X(e, m[j][2]) for e, j in zip(spin(s.kid, mu, salt, F), s.S)) % (1 << d.row.bw)
        s.open += 1
        if not (rep := s.ask("reveal", run=s.run, name=names, salt=salt, F=F, total=total, ctx=ctx, M=M)): return None
        cd = content(s.net, s.kid, mu, lab, F, salt, total, d.row.bw)
        key = {i: fold(rep[j][1][i] for j in s.S if j != i) for i in s.S}
        ops = {i: xor(rep[i][0], seal(s.net, cd, i, key[i])) for i in s.S}
        false = [i for i, f in zip(s.S, F) if padded(s.net, s.kid, i, lab, ops[i], d.row.bw)[0] != f]
        if false:
            if not s.keeps("a false seal names nobody"): s.named.append(false[:1])
            if d.T == 2: s.named.append(s.S)
            elif not s.keeps("false seals name no pair") and len(false) == 2: s.named.append(false)
            if not s.keeps("a false seal stays open"): s.open -= 1
            return None
        g, ch = challenge(s.net, d, s.kid, s.S, mu, lab, F, salt, total, [ops[i] for i in s.S])
        e = R.Charge(ch[3]); s.above = above = e.max() > P
        if above and not s.keeps("forward above the peak"): return None
        def credit(): s.open -= 1; s.ledger = s.ledger + e * (e.max() <= P)
        late = s.keeps("credit after replies")
        if not late: credit()
        def rest():
            s.above = above; z = s.ask("answer", run=s.run, name=names, ops=[ops[i] for i in s.S], key=key)
            if late and (z or above): credit()  # above the peak no riding Commit is modelled, so the return of the call stands for its replies
            return s.combine(z, lab, m, ops, g, ch)
        return s.slow.append(rest) if slow else rest()

    def combine(s, z, lab, m, ops, g, ch):
        if not z: return None
        d = s.d
        under = lab if s.keeps("test under lab") else b""
        test = lambda k: R.TestResponse(z[s.S[k]], g[k], m[s.S[k]][2] - padded(s.net, s.kid, s.S[k], under, ops[s.S[k]], d.row.bw)[1], ch[3], s.t[s.S[k]], d.row)
        out = R.Combine([z[j] for j in s.S], s.pk, ch, s.S, test)
        if isinstance(out, int): s.named.append([out]); return None
        return out
