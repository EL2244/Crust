"""Keys for seed_engine.py: terms, families, deals, Algorithm 6, the sealed form of keys and long streams
(sections 1, 7, 9, 12 and 13 of the engine, and section 1 on coverings)."""
import functools, itertools, math
from types import SimpleNamespace as Obj
import numpy as np
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from ml_kem import KeyGen_internal, Encaps_internal, Decaps, valid_key
from seed_engine_rings import *

def subsets(js, n): return sorted(number(c) for c in itertools.combinations(js, n))
def terms_of(N, f, slots, form, holders):
    return le(1, N) + le(1, f) + le(1, {"AES": 0, "Keccak": 1, "whitened": 128}[form] + 2 * (slots - 1)) + holders
def test_terms(N, d, slots, fam=None):  # d is the degree, which the engine calls f
    need(N <= 31 and 1 <= d and 2 * d + 1 <= N and math.comb(N - 1, d) <= 2**22 and slots <= min(d + 1, N - 2 * d), "Order", "terms")
    if fam: test_family(fam.N, fam.f, d, members(fam.signers)), need(fam.N == N and fam.size == size_of(N, d, fam.signers), "Order", "fit")
def origin_of(key): return b"\0" + bytes(64) if key is None else b"\1" + digest("origin", key)

# ---------- families ----------
def size_of(N, d, signers): return min(N - 1 - d, 2 * d) if signers else d
def test_family(N, f, d, S):  # the bound on seeds is one on terms alone
    need(2 * d + 1 <= N <= 26 and f <= d and (not S or 2 * f + 1 <= len(S) <= 2 * d and max(S) < N), "Order", "family")
def family(N, f, size, signers, listed, signed=()):
    x = le(1, N) + le(1, f) + le(1, size) + le(4, signers) + le(4, len(listed)) + b"".join(le(4, V) for V in [*listed, *signed])
    return Obj(N=N, f=f, size=size, signers=signers, members=listed, signed=signed, digest=digest("family", x))
def covering(N, f, d, listed):
    test_family(N, f, d, [])
    need(len(listed) <= 2**22 and listed == sorted(set(listed)) and all(V < 2**N and V.bit_count() == d for V in listed), "Order", "members")
    need(all(any(A & V == A for V in listed) for A in subsets(range(N), f)), "Order", "no covering")
    return family(N, f, d, 0, listed)
def family_for_signers(N, f, d, S):
    test_family(N, f, d, S)
    T, size = len(S), size_of(N, d, S)
    signers, helpers, out = range(T), range(T, N), []  # ranks
    choice = subsets(helpers, min(size - f, N - T))
    for A in subsets(signers, f):
        x = (A + 1) * 0x9e3779b97f4a7c15 % 2**64
        out.append(A | choice[((x ^ x >> 32) * 0xd6e8feb86659fd93 % 2**64 >> 32) % len(choice)])
    for A in subsets(range(N), f):
        if not any(A & V == A for V in out):
            V = members(A) + [h for h in helpers if not A >> h & 1][:size - f]
            more = min(size - len(V), f - sum(v < T for v in V))
            out.append(number(V + [u for u in signers if u not in V][:more]))
    holder = S + [j for j in range(N) if j not in S]
    fill = lambda V: V + [u for u in signers if u not in V][:f - len(V)]
    pairs = sorted((number(holder[v] for v in members(V)), number(holder[v] for v in fill([v for v in members(V) if v < T]))) for V in out)
    return family(N, f, size, number(S), [V for V, _ in pairs], [A for _, A in pairs])

# ---------- a set-up, and what a holder keeps of it ----------
class SetUp:
    def __init__(s, terms, fam=None):
        s.terms, s.fam, s.N, s.f, s.slots = terms, fam, terms[0], terms[1] % 16, (terms[2] >> 1 & 63) + 1
        s.form, s.holders, s.tail = {0: "AES", 1: "Keccak", 128: "whitened"}[terms[2] & 129], terms[3:], fam.digest if fam else b""
        test_terms(s.N, s.f, s.slots, fam)
        s.sets, s.covers, f, k = fam.members if fam else subsets(range(s.N), s.f), [], fam.f if fam else s.f, s.slots
        if k > 1 and not (fam and fam.signers):
            n = (s.N - f - 1) // (k - 1)
            anchors = [A for c in range(n) for A in subsets(range(c, f + n * (k - 1) + 1, n), k)]
            s.covers = sorted({A | 1 << j for A in anchors for j in range(s.N) if not A >> j & 1})
        s.E = field_E(s.N + k - 1, s.N)
        s.keys, s.sealed = [Obj(j=j, pair={}, seed={}, cover={}, mark={}) for j in range(s.N)], False
    def key_bytes(s, k): return b"".join(d[i] for d in (k.pair, k.seed, k.cover) for i in sorted(d))
    def store(s, k):  # the stored form of section 7
        x = s.terms + le(1, k.j + (128 if s.fam else 0)) + s.name + s.key_bytes(k) + s.origin + s.salt
        k.digest = digest("stored", s.tail + x)
        k.stored = x + k.digest
    def seal(s, k, lasting):  # the stored form of section 12
        k.kept = F(lasting, "kept", le(1, k.j) + s.name).read(32)
        marks = b"".join(k.mark[l] for l in sorted(k.mark))
        k.delta = digest("sealed-form", k.digest + F(k.kept, "print-mark", le(1, k.j) + s.name).read(32) + marks)
        k.stored, s.sealed = k.stored[:-64] + xor(k.digest, b"\xff" * 64) + k.kept + marks + k.delta, True
    def pair(s, j, l, label, x, marked=True, use=""):  # F_jl under the key that j holds
        k = s.keys[j]
        return F(k.pair[l], label, s.name + le(1, min(j, l)) + le(1, max(j, l)) + (k.mark.get(l, b"") if marked else b"") + x, use)
@functools.lru_cache(None)
def field_E(holders, N): E = FieldE(holders, N); E.galois = Galois(E); return E

def deal(terms, dealer, seed, fam=None):
    s = SetUp(terms, fam)
    s.origin, s.salt = origin_of(dealer), digest("dealt-salt", terms + seed)
    s.name = digest("dealt-name", s.origin[1:] + terms + s.salt + s.tail)
    key = lambda label, S: F(H("dealt-key", seed).read(32), label, s.name + le(4, S)).read(32)
    for k in s.keys:
        k.pair = {l: key("dealt-pair", 1 << l | 1 << k.j) for l in range(s.N) if l != k.j}
        k.seed = {V: key("dealt-seed", V) for V in s.sets if not V >> k.j & 1}
        k.cover = {B: key("dealt-cover", B) for B in s.covers if B >> k.j & 1}
        k.string = terms + le(1, k.j + (128 if fam else 0)) + s.salt + s.key_bytes(k)
        k.string += digest("dealt-string", k.string)
        s.store(k)
    return s

class Process:  # one start of the program of a holder
    def __init__(s, build): s.build, s.e = build, -1
    def next(s): s.e += 1; return s.e
    def hold(s, k): k.print, k.z = digest("print-keys", s.build + k.delta), 2**32 * s.next()
def seal_dealt(old, lasting, processes):
    s = SetUp(old.terms, old.fam)
    s.origin, s.salt, s.name = old.origin, old.salt, old.name
    for k, o in zip(s.keys, old.keys):
        k.pair, k.seed, k.cover, k.mark = o.pair, o.seed, o.cover, {l: bytes(64) for l in o.pair}
        s.store(k); s.seal(k, lasting[k.j]); processes[k.j].hold(k)
    return s

def relay(sent):  # sent[j][v] is the part of j for v; gives the messages and what each holder gets from each
    N = range(len(sent))
    return [b"".join(sent[j][v] for v in N if v != j) for j in N], [{j: sent[j][v] for j in N if j != v} for v in N]
@functools.lru_cache(None)
def kem_keys(d): return KeyGen_internal(d[:32], d[32:])
def set_up(terms, fresh, kem=None, fam=None, first=None, lasting=None, processes=None):  # Algorithm 6
    s, log = SetUp(terms, fam), {}
    N, s.origin, s.salt = range(s.N), origin_of(None), bytes(64)
    def step(r, part):
        sent, got = relay([{v: part(j, v) for v in N if v != j} for j in N])
        log[r] = sent, [b"".join(g.values()) for g in got]
        return got
    if lasting:
        fresh = [F(lasting[j], "sealed-setup", le(1, j) + terms + p.build + le(4, p.next()) + fresh[j]).read(64) for j, p in enumerate(processes)]
    salts = [digest("setup-salt", x) for x in fresh]
    log[1] = salts, [b"".join(salts)] * s.N
    eks = [first.name] if first else [kem_keys(d)[0] for d in kem]
    need(first or digest("holders", b"".join(eks)) == s.holders, "Order", "holders")
    s.name = digest("setup-name", terms + b"".join(eks) + b"".join(salts) + s.tail)
    if lasting: s.name = digest("sealed-name", s.name)
    if first:
        for k, o in zip(s.keys, first.keys): k.pair = o.pair
    else:
        need(all(map(valid_key, eks)), "Order", "key")
        coins = lambda j, l: H("setup-coins", kem[j] + fresh[j] + s.name + le(1, j) + le(1, l)).read(32)
        made = {(j, l): Encaps_internal(eks[l], coins(j, l)) for j in N for l in N if j != l}
        got = step(2, lambda j, v: made[j, v][1])
        for j, l in made:
            (a, e_a, c_a), (b, e_b, c_b) = sorted([(j, *made[j, l]), (l, Decaps(kem_keys(kem[j])[1], got[j][l]), got[j][l])])
            c = digest("ciphertext", c_a) + digest("ciphertext", c_b) if lasting else b""
            s.keys[j].pair[l] = H("sealed-pair" if lasting else "setup-pair", s.name + le(1, a) + le(1, b) + c + e_a + e_b).read(32)
            if lasting: s.keys[j].mark[l] = digest("ciphertexts", c)
    lists = [("seed", V, V, "setup") for V in s.sets] + [("cover", B, 2**s.N - 1 - B, "cover") for B in s.covers]
    roles = {}
    for kind, at, V, label in lists:
        outside = [j for j in N if not V >> j & 1]
        maker, nxt = roles[kind, at] = [outside[(sum(members(V)) + i) % len(outside)] for i in (0, 1)]
        for j, l in ((maker, nxt), (nxt, maker)): getattr(s.keys[j], kind)[at] = s.pair(j, l, label + "-key", le(4, V)).read(32)
    passed = lambda j, v: [(kind, at) for kind, at, V, _ in lists if roles[kind, at][0] == j and not V >> v & 1 and roles[kind, at][1] != v]
    pad = lambda me, j, v, x: xor(x, s.pair(me, j + v - me, "setup-send", le(1, j) + le(1, v)).read(len(x)))
    got = step(3, lambda j, v: pad(j, j, v, b"".join(getattr(s.keys[j], kind)[at] for kind, at in passed(j, v))))
    for v in N:
        for j, x in got[v].items():
            for i, (kind, at) in enumerate(passed(j, v)): getattr(s.keys[v], kind)[at] = pad(v, j, v, x)[32 * i:32 * i + 32]
    both = {(j, l): digest("setup-both", b"".join(digest(label + "-seed", getattr(s.keys[j], kind)[at] + s.name + le(4, V))
            for kind, at, V, label in lists if not (V >> j | V >> l) & 1)) for j in N for l in N if j != l}
    echo = lambda me, j, l: s.pair(me, j + l - me, "setup-echo", le(1, j) + le(1, l) + both[me, j + l - me]).read(32)
    got = step(4, lambda j, l: echo(j, j, l))
    need(all(x == echo(v, j, v) for v in N for j, x in got[v].items()), "Test", "echo")
    for k in s.keys:
        s.store(k)
        if lasting:
            k.mark = {l: both[k.j, l] for l in k.pair}
            s.seal(k, lasting[k.j]); processes[k.j].hold(k)
    s.log = log
    return s

def draw_salt(s, j, kid, fresh, share=None):  # step 1 of Algorithm 1, or the one draw of section 12
    k = s.keys[j]
    if not s.sealed: return digest("salt", fresh + kid + s.name + le(1, j))
    k.z += 1
    return F(k.kept, "sealed-salt", le(1, j) + s.name + digest("print", k.print + kid + share) + le(8, k.z - 1) + fresh).read(64)

# ---------- long streams ----------
class Long:
    def __init__(s, key, form): s.key, s.form, s.at = key, form, 0
    @functools.lru_cache(64)
    def page(s, p): return H("long", s.key + le(16, p)).read(1088)
    def cipher(s, low, high):  # the blocks with the numbers 2^64 high + low
        x = np.stack(np.broadcast_arrays(np.asarray(low, U), np.asarray(high, U)), 1)
        if s.form == "whitened": a = numbers(s.key[32:48], 8); x = np.stack([x[:, 0] + a[0], x[:, 1] ^ a[1]], 1)
        y = Cipher(algorithms.AES(s.key[:32]), modes.ECB()).encryptor().update(x.tobytes())
        return xor(y, s.key[48:] * len(x)) if s.form == "whitened" else y
    def blocks(s, first, n):
        if s.form != "Keccak": return s.cipher(first + np.arange(n, dtype=U), 0)
        x = b"".join(s.page(p) for p in range(first // 68, (first + n + 67) // 68))
        return x[first % 68 * 16:][:16 * n]
    def spare(s, at, m):  # the first good spare string for string number "at", or 0
        a = 9 if m == P10 else 1
        x = s.page((2 if m == P10 else 1) * 2**64 + at)[:128] if s.form == "Keccak" else s.cipher(at, np.arange(a, a + 8))
        ok, v = good(numbers(x, 4 if m in (Q, P10) else 8), m)
        COUNT[f"first spare refused too modulo {NAMES.get(m, 'another m')}"] += not ok[0]
        return int(v[ok][0]) if ok.any() else 0
    def read(s, n):  # the bytes in order
        s.at += n
        return s.blocks((s.at - n) // 16, n // 16 + 2)[(s.at - n) % 16:][:n]
@functools.lru_cache(4096)
def long_stream(seed, use, name, V, rid, form): return Long(F(seed, use, name + le(4, V) + rid).read(64), form)
