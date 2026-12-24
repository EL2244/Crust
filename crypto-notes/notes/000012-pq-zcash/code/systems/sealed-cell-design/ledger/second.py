"""A second implementation of the keys, notes, identifiers and facts of A.11, on library hashes.

Reads the lines that the program vectors prints, recomputes each value from the seed and the openings, and compares.
The KEM's public key and ciphertext, and the key digests of members, are taken as given.
"""
import collections, hashlib, json, sys
from blake3 import blake3
from Crypto.Hash import cSHAKE256, KMAC256
from cryptography.hazmat.primitives.asymmetric import mldsa

NET, Z, BE = 0x74, bytes(32), 1000
le = lambda x, n: (x % (1 << 8 * n)).to_bytes(n, "little")
num = lambda b: int.from_bytes(b, "little")
cut = lambda b, n: [b[i:i + n] for i in range(0, len(b), n)]
xor = lambda a, b: bytes(x ^ y for x, y in zip(a, b))
slot = lambda *w: b"".join(le(x, 8) for x in w).ljust(32, b"\0")
b2 = lambda tag, x: hashlib.blake2b(x, digest_size=32, person=tag.encode().ljust(15, b"\0") + bytes([NET])).digest()
listed = lambda tag, d: b2(tag, le(len(d), 4) + b"".join(d))
kh = lambda g, x: blake3(x, key=blake3(b"", derive_key_context="pq shielded test" + g).digest()).digest()


def kmul(a, b):
    r = 0
    for i in range(64):
        if b >> i & 1:
            r ^= a
        a = (a << 1 ^ 0x1B) & (1 << 64) - 1 if a >> 63 else a << 1
    return r


class Sealed:
    alg, wa = 1, 3
    def c(self, letter, tag, x, n): return cSHAKE256.new(x, custom=f"pq shielded test/{letter}/{tag}".encode()).read(n)
    def h(self, tag, x, n=32): return self.c("H", tag, x, n)
    def g(self, tag, x, n=32): return self.c("G", tag, x, n)
    def f(self, k, tag, x=b"", n=32): return self.c("F", tag, k + x, n)
    seeded = f
    def sh(self, tag, x, n): return hashlib.shake_256(bytes([len(tag)]) + tag.encode() + x).digest(n)
    def ex(self, tag, x): return self.sh("pq shielded test std X 96 " + tag, x, 128)
    def alpha(self): return self.sh("pq shielded test std T", b"", 120)
    def vb(self, seed, path, tv, roster): return self.f(seed, "view", path + tv + (roster if path[2] else b""))
    def hk(self, seed, acc): return self.f(seed, "hedge", acc)
    def last_leaf(self, vs): return self.h("bind", vs)
    def note_key(self, mu, ad, d, pk): return self.g("note", mu + ad + d + pk)


class Standard:
    alg, wa = 2, 4
    def c(self, letter, tag, k, x, n):
        person = letter.encode() + tag.encode().ljust(14, b"\0") + bytes([NET])
        return b"".join(hashlib.blake2b(x, key=k, salt=le(i, 8) + le(n, 8), person=person).digest() for i in range(-(-n // 64)))[:n]
    def h(self, tag, x, n=32): return self.c("H", tag, b"", x, n)
    def g(self, tag, x, n=32): return self.c("G", tag, b"", x, n)
    def f(self, k, tag, x=b"", n=32): return self.c("F", tag, k, x, n)
    def seeded(self, k, tag, x=b"", n=32):
        return KMAC256.new(key=k, data=tag.encode().ljust(8, b"\0") + bytes([NET]) + x, mac_len=n, custom=b"pq shielded test seed").digest()
    def ex(self, tag, x): return self.c("X", tag, b"", x, 128)
    def alpha(self): return self.c("X", "al", b"", b"", 120)
    def vb(self, seed, path, tv, roster): return self.seeded(seed, "vb", path + tv + roster)
    def hk(self, seed, acc): return self.seeded(seed, "hk", acc)
    def last_leaf(self, vs): return self.f(vs, "fill", bytes([15]))
    def note_key(self, mu, ad, d, pk): return self.f(self.f(mu, "ks.n", ad), "ks.k", ad + d + pk)


def com(s, g, m, mask):
    a, w = [num(x) for x in cut(s.alpha(), 8)], [num(x) for x in cut(mask, 8)]
    y = [num(x) for x in cut(m, 8)]
    for q in range(4):
        for i in range(12):
            y[q] ^= kmul(a[q + i], w[i])
    return kh(g, slot(*y) + mask)


def com_ex(s, g, seed, message):
    e = s.ex(g, seed)
    return com(s, g, kh(g, message(e[:32])), e[32:])


class Account:
    def __init__(self, s, za):
        self.s, self.path, self.t, self.members = s, za[:35], za[36], [cut(m, 32) for m in cut(za[39:], 96)]
        self.roster = bytes([self.t]) + b"".join(m[0] + m[1] for m in self.members)
        self.acc, vs = s.h("acc", za), s.h("view", za)
        row = [kh("pl", m[0] + m[1]) for m in self.members]
        row += [kh("pl", s.f(vs, "fill", bytes([i]))) for i in range(len(row), 15)] + [kh("pl", s.last_leaf(vs))]
        for level in range(4):
            row = [kh(f"pn{level}", row[i] + row[i + 1]) for i in range(0, len(row), 2)]
        self.pol = com(s, "pol", kh("pol", le(s.alg, 8) + le(self.t, 8) + row[0]), s.ex("pol", s.f(vs, "pol"))[32:])
        self.nk, vr = s.h("nk", s.f(vs, "nk") + self.pol), s.f(vs, "vr")
        self.ow = com_ex(s, "ow", self.nk, lambda x: x + self.pol)
        iv, self.chg, self.ovk = (s.f(vr, t) for t in ("iv", "chg", "ovk"))
        self.dk, self.dt = s.f(iv, "dk", self.ow), s.f(iv, "dt", self.ow)

    def pk(self, bl): return com_ex(self.s, "pk", bl, lambda x: self.ow + x)

    def nf(self, rcm, bl, leaf):
        keys = [self.s.ex(t, k)[:32] for t, k in (("ow", self.nk), ("cm", rcm), ("pk", bl))]
        kn = Z
        for j, k in enumerate(keys):
            kn = xor(kn, blake3(leaf + bytes([j]), key=k).digest())
        return com(self.s, "nf", leaf, blake3(leaf + b"\3", key=kn).digest(96))


def cm(s, v, rho, rcm, pk): return com_ex(s, "cm", rcm, lambda x: le(0, 8) + le(v, 8) + rho + x + pk)
def cv(s, tag, a, seed): return com(s, "lk", slot(a), s.ex(tag, seed)[32:])


def make(s, k, pk, v, rho):
    c = cm(s, v, rho, s.f(k, "rcm", pk + le(v, 8) + rho), pk)
    return c, xor(le(v, 8), s.f(k, "pad", c, 8))


def memo(s, k, ad, c, text):
    km, p = s.f(k, "mem"), (text + b"\x80").ljust(512, b"\0")
    tag = s.f(km, "mem.mac", ad + c + p, 16)
    return tag + xor(p, s.f(km, "mem.pad", tag, 512))


def case(v, same):
    s = Standard() if v["design"] == "Standard" else Sealed()
    x = {k: bytes.fromhex(y) for k, y in v.items() if k not in ("design", "text", "index", "value", "ct")}
    seed, tv, dk, ell = x["seed"], s.h("ver", v["text"].encode()), x["dk"], int(v["ct"])
    single, shared = Account(s, x["single"]), Account(s, x["shared"])
    for a in (single, shared):
        uw = s.seeded(seed, "uw", a.path + tv)
        own = [m for m in a.members if m[1] == uw]
        same("uw, vb", [m[2] for m in own], [s.vb(seed, a.path, tv, a.roster)])
    same("acc, hk", (x["acc"], x["hk"]), (shared.acc, s.hk(seed, shared.acc)))

    d = s.f(single.dk, "num", dk + le(int(v["index"]), 8), 16)
    pk, ad0 = single.pk(s.f(s.f(single.dk, "bk", dk + d), "bl", single.ow)), x["address"]
    body = ad0[32:35] + d + s.f(single.dt, "sg", dk + d) + ad0[83:-16]
    adr = pk + s.g("au", pk + tv + dk + body)[:16]
    same("address", ad0, pk + body + adr[32:])

    tx = x["tx"]
    version, branch, X, c, e = num(tx[:4]), num(tx[4:8]), tx[8:18], tx[18], tx[19]
    core, at = cut(tx[20:20 + 192 * c], 192), 20 + 192 * c
    compact, rest = cut(tx[at:at + (16 + ell) * c], 16 + ell), cut(tx[at + (16 + ell) * c:-1], 576)
    fee, value = (2 * c + s.wa) * BE << e, int(v["value"])
    spends, u, links = cut(x["spends"], 160), (1 << 62) - fee, []
    change = sum(num(p[136:144]) for p in spends) - c * value - fee
    for i in range(c):
        nf0, nf1, cm0, cm1, rk, lk = cut(core[i], 32)
        same("rk", rk, com(s, "rk", kh("rk", shared.pol * 2), s.ex("rk", cut(x["rk_seeds"], 32)[i])[32:]))
        g = cut(x["gates"], 32)
        same("lk", lk, cv(s, "lk", u, cut(x["lk_seeds"], 32)[i]) if i else kh("fg", cv(s, "gate", fee, g[0]) + cv(s, "gate", 3 * fee, g[1])))
        for j, nf in enumerate((nf0, nf1)):
            val, rho, rcm, bl, meta = cut(spends[2 * i + j], 32)
            if meta == Z:
                same("dummy", rho + rcm + bl, s.f(shared.chg, "dummy", shared.ow + rk + bytes([j]), 96))
            same("nf", nf, shared.nf(rcm, bl, kh("leaf", cm(s, num(val), rho, rcm, shared.pk(bl)) + meta)))
            u += num(meta[8:16])
        label = lambda nf, j: b2("SClabel", b"\0" + nf + rk + bytes([j]))
        k = s.f(shared.chg, "note", label(nf0, 0))
        same("own output", (cm0, compact[i][:8]), make(s, k, shared.pk(s.f(k, "bl", shared.ow)), 0 if i else change, nf0))
        ad = label(nf1, 1)
        k = s.note_key(s.f(shared.ovk, "seed", dk + ad + adr + Z), ad, d, pk)
        same("payment", (cm1, compact[i][8:16]), make(s, k, pk, value, nf1))
        same("out, mem", rest[i], xor(adr, s.f(shared.ovk, "out", ad + cm1 + Z, 48)) + memo(s, k, ad, cm1, x["memo"]))
        u -= value + (0 if i else change)
        links.append(lk)

    sections = [listed("SCCore", [b2("SCCellCore", b2("SCCellActs", q[:128]) + q[128:]) for q in core]),
                listed("SCCompact", [b2("SCCellCompact", q[:16] + q[-16:] + b2("SCdc", q[16:-16])) for q in compact]),
                listed("SCRest", [b2("SCCellRest", q[:48] + b2("SCdm", q[48:])) for q in rest])]
    ident = lambda tag, last: listed(tag, [slot(version, e), slot(branch), *sections, b2("SCX", X), listed("SCMints", []), last])
    same("txid", x["txid"], ident("SCTxId", Z))
    m = [listed("SCPin", [slot(k), ident("SCSigHash", b2("SCPrev", b"\0")), h]) for k, h in enumerate(cut(x["blocks"], 32))]
    same("m_k", x["m"], b"".join(m))
    fact = lambda i: kh("st", le(2 + 256 * (i == 0) + 512 * (i == c - 1), 8) + le(0 if i else fee, 8) + x["root"] + core[i] + (links + [Z])[i + 1])
    same("facts d", x["facts"], b"".join(fact(i) for i in range(c)))
    R = kh("R", b"".join(q[128:160] for q in core).ljust(1024, b"\0"))
    same("fact b", x["authority"], kh("st", kh("st", le(4 + ((1 << c) - 1 << 32), 8) + kh("sc", b"".join(m)) + R) + Z))
    if s.alg == 2:
        key = mldsa.MLDSA87PrivateKey.from_seed_bytes(s.seeded(seed, "xi", shared.path + tv)).public_key()
        same("ML-DSA public key", x["reply"][:2592], key.public_bytes_raw())
        same("ML-DSA signature", None, key.verify(x["reply"][2592:7219], kh("msg", m[0] + le((1 << c) - 1, 8)), CONTEXT))


CONTEXT = b"pqsig\x01"
good, bad = collections.Counter(), collections.Counter()
lines = [json.loads(l) for l in sys.stdin]
for v in lines:
    case(v, lambda name, a, b: (good if a == b else bad).update([name]))
print(f"{len(lines)} cases of {lines[0]['design']}")
for name in sorted({**good, **bad}):
    print(f"{name}: {good[name]} agree, {bad[name]} differ")
sys.exit(bool(bad))
