#!/usr/bin/env python3
"""cases.py random [wrong] : lines "name input output" for HashVectors/Compare.lean, from library code on random inputs
(wrong: one bit of each input is changed after the output is computed).
cases.py vectors : writes HashVectors/Vectors.lean. Needs blake3 and pycryptodome."""
import sys, random, hashlib, struct
from blake3 import blake3
from Crypto.Hash import TurboSHAKE128, TurboSHAKE256

CONTEXT = "BLAKE3 2019-12-27 16:29:52 test vectors context"
KEY = b"whats the Elvish word for friend"
plain = lambda n: lambda s: blake3(s).digest(n)
keyed = lambda n: lambda s: blake3(s[32:], key=s[:32]).digest(n)
derive = lambda n: lambda s: blake3(s, derive_key_context=CONTEXT).digest(n)
b2 = lambda n, p: lambda s: hashlib.blake2b(s, digest_size=n, person=p).digest()

letters = lambda s: "".join(chr(97 + b % 26) for b in s)

def compress(k, t, f, m):
    """BLAKE3's compression, for the counters and flags that the library does not reach."""
    h, w = struct.unpack("<8I", k), struct.unpack("<16I", m.ljust(64, b"\0"))
    v = [*h, 0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, t % 2**32, t >> 32, len(m), f]
    for _ in range(7):
        for i, (a, b, c, d) in enumerate([(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15), (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]):
            for x, r, q in (w[2 * i], 16, 12), (w[2 * i + 1], 8, 7):
                v[a] = (v[a] + v[b] + x) % 2**32; y = v[d] ^ v[a]; v[d] = (y >> r | y << 32 - r) % 2**32
                v[c] = (v[c] + v[d]) % 2**32; y = v[b] ^ v[c]; v[b] = (y >> q | y << 32 - q) % 2**32
        w = [w[i] for i in (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)]
    return struct.pack("<16I", *(v[i] ^ v[i + 8] for i in range(8)), *(v[i + 8] ^ h[i] for i in range(8)))

def call(s):
    """Key, counter in 8 bytes, flags in 1, block. The library's keyed output starts at any block below 2^58, with flags 27."""
    k, t, f, m = s[:32], int.from_bytes(s[32:40], "little"), s[40], s[41:]
    y = blake3(m, key=k).digest(64, seek=64 * (t % 2**58))
    assert y == compress(k, t % 2**58, 27, m)
    return y if t < 2**58 and f == 27 else compress(k, t, f, m)
seek = lambda n: lambda s: call(s)[:n]
# counter and flags of the vectors: a label of the tower's slot programs, one of the leaf relation, all bits that the library reaches, all bits
AT = {"slot": (0x717000010006, 27), "leaf": (11 << 54 | 5 << 44 | 7, 27), "58": (2**58 - 1, 27), "64": (2**64 - 1, 255)}

def validator_key(s):
    files, n = [], 40
    while s:
        files.append(s[:n]); s = s[n:]; n *= 2
    return b2(32, b"pqreg")(b"".join(f if len(f) <= 64 else blake3(f).digest() for f in files))

# name: reference, bytes before the message, unit of length, least and largest message length, lengths of the vectors for the kernel
F = {
    "ledgerHash": (plain(32), 0, 32, 0, 9000, [0, 64, 1024, 2048]),
    "keyFileHash": (plain(128), 0, 1, 0, 9000, [0, 65, 1025]),
    "keyFileKeyed": (keyed(128), 32, 1, 0, 9000, [1, 65]),
    "keyFileDerive": (derive(128), 0, 8, 0, 9000, [64]),
    "proofKeyed": (keyed(128), 32, 8, 8, 16384, [64, 1032]),
    "headerKeyed": (keyed(32), 32, 8, 1032, 2048, [1032]),
    "childKeyed": (keyed(32), 32, 8, 72, 128, [72]),
    "updateKeyed": (keyed(32), 32, 8, 0, 9000, []),
    "towerHash": (plain(32), 0, 1, 0, 9000, [0, 65]),
    "towerWords": (plain(32), 0, 8, 0, 9000, [64, 1032]),
    "towerKeyed": (keyed(32), 32, 8, 0, 9000, [64, 128]),
    "validatorHash": (plain(32), 0, 1, 0, 9000, [0, 65, 128]),
    "validatorKeyed": (keyed(32), 32, 1, 0, 1024, [1, 65]),
    "validatorDerive": (derive(32), 0, 1, 0, 1024, [0, 65]),
    "runHash": (plain(32), 0, 1, 0, 9000, [65]),
    "runKeyed": (keyed(32), 32, 1, 0, 1024, [65]),
    "towerChunk": (keyed(32), 32, 8, 0, 1024, [72]),
    "leafKeyed": (keyed(32), 32, 8, 0, 128, [72]),
    "cellKeyed": (lambda s: keyed(32)(s) + keyed(128)(s), 32, 1, 0, 1024, [65]),
    "leafDerive": (lambda s: blake3(derive_key_context="pq shielded test" + letters(s)).digest(), 0, 1, 0, 48, [2]),
    "cellDerive": (lambda s: blake3(derive_key_context="pq shielded " + letters(s)).digest(), 0, 1, 0, 52, [6]),
    "chainSigner": (plain(32), 0, 8, 72, 1024, [136]),
    "byteSigner": (lambda s: blake3(s[:32] + bytes(32) + s[32:]).digest(), 32, 8, 8, 1024, [72]),
    "primeSigner": (plain(64), 0, 8, 72, 1024, [136]),
    "signerSeed": (lambda s: keyed(128)(s + bytes([1]) + bytes(7)), 32, 64, 64, 64, [64]),
    "validatorCall": (plain(64), 0, 1, 0, 64, [0, 63]),
    "terminalCall": (plain(64), 0, 1, 0, 64, [0, 63]),
    "primeCall": (plain(64), 0, 1, 0, 64, [0, 63]),
    "ledgerSeek": (seek(32), 41, 1, 0, 64, AT),
    "keyFileSeek": (seek(64), 41, 1, 0, 64, AT),
    "proofSeek": (seek(64), 41, 1, 0, 64, AT),
    "towerSeek": (seek(64), 41, 1, 0, 64, AT),
    "registerSeek": (seek(64), 41, 1, 0, 64, AT),
    "slotSeek": (seek(64), 41, 1, 0, 64, AT),
    "runSeek": (seek(64), 41, 1, 0, 64, AT),
    "validatorSeek": (seek(64), 41, 1, 0, 64, AT),
    "terminalSeek": (seek(64), 41, 1, 0, 64, AT),
    "primeSeek": (seek(64), 41, 1, 0, 64, AT),
    "registryKey": (b2(32, b"pqreg"), 0, 8, 8, 2000, [128, 136]),
    "towerBlock": (b2(64, b"pq-proof-tower-G"), 0, 128, 128, 128, [128]),
    "terminalBlock": (b2(64, b"pq/terminal/G"), 0, 128, 128, 128, [128]),
    "validatorKey": (validator_key, 0, 1, 1, 9000, [40, 200]),
    "shake128": (lambda s: hashlib.shake_128(s).digest(168), 0, 1, 0, 600, [0, 200]),
    "shake256": (lambda s: hashlib.shake_256(s).digest(136), 0, 1, 0, 600, [0, 200]),
    "validatorShake": (lambda s: hashlib.shake_256(s).digest(136), 0, 1, 0, 600, [0, 200]),
    "validatorTurbo": (lambda s: TurboSHAKE128.new(data=s).read(168), 0, 1, 0, 600, [0, 17, 289]),
    "treeTurbo": (lambda s: TurboSHAKE128.new(data=s).read(32), 0, 1, 0, 167, [0, 17]),
    "loggedTurbo": (lambda s: TurboSHAKE256.new(data=s).read(64), 0, 1, 0, 600, [0, 17, 289]),
    "poolSha": (lambda s: hashlib.sha256(s).digest(), 0, 1, 0, 600, ["abc", 119]),
    "signerSha": (lambda s: hashlib.sha256(s).digest(), 0, 1, 0, 600, ["abc"]),
    "childTurbo": (lambda s: TurboSHAKE128.new(data=s).read(168), 0, 1, 0, 600, [17]),
    "trapdoorShake": (lambda s: hashlib.shake_256(s).digest(64), 0, 1, 0, 600, []),
    "wordSha3": (lambda s: hashlib.sha3_256(s).digest(), 0, 128, 128, 128, []),
    "authoritySha3": (lambda s: hashlib.sha3_256(s).digest(), 0, 32, 0, 600, []),
    "ledgerTurbo": (lambda s: TurboSHAKE256.new(data=s).read(64), 0, 1, 0, 600, []),
    "windowTurbo": (lambda s: TurboSHAKE128.new(data=s).read(32), 0, 1, 0, 167, []),
    "fieldSponge": (lambda s: hashlib.shake_256(s).digest(200), 0, 1, 0, 600, []),
}

# The kernel evaluates the forms on machine words: name -> (definitions to unfold, equalities with those forms).
KECCAK, KEC = ("keccak", "TowerProofs.KeccakPerm.fL_eq_fast"), ("ReadStatement.kec", "Words.keccakU_eq_fast")
FAST = {
    "registryKey": ("", "LedgerRules.BackendDecider.b2_eq_fast"),
    "towerBlock": ("", "TowerProofs.GSeal.ImagePinning.gB_eq_fast"),
    "terminalBlock": ("", "TerminalVerifier.g2_eq_fast"),
    "validatorKey": ("ReadStatement.keyOf", "Words.blake2bU_eq_fast"),
    "shake128": KECCAK, "shake256": KECCAK, "validatorShake": KEC, "validatorTurbo": KEC,
    "treeTurbo": ("", "LedgerRules.ChainCircuits.QuadByteHash.p12_eq_fast"),
    "loggedTurbo": ("", "logged_eq"),
    "childTurbo": ("", "Words.keccak12_eq_fast"),
    "poolSha": ("", "LedgerRules.ChainCircuits.TransparentLane.sha256_eq_fast"),
}

if sys.argv[1] == "random":
    r = random.Random(1)
    for name, (f, k, unit, lo, hi, ns) in F.items():
        edges = [n for e in (64, 104, 128, 136, 168, 960, 1024, 2048, 4096) for n in (e - unit, e, e + unit)]
        for n in [lo, hi] + [n for n in edges if lo <= n <= hi] + [r.randint(lo, hi) for _ in range(100)]:
            s = r.randbytes(k + n // unit * unit)
            if ns is AT and r.randrange(2): s = s[:39] + bytes([s[39] % 4, 27]) + s[41:]
            y = f(s)
            if "wrong" in sys.argv:
                if not s: continue
                i = r.randrange(len(s)); s = s[:i] + bytes([s[i] ^ 1 << r.randrange(8)]) + s[i + 1:]
            print(name, "x" + s.hex(), y.hex())
else:
    print('''import HashVectors.OnBytes
/-! Test vectors, evaluated by the kernel. Written by tools/cases.py. The message ptn n has the bytes 0, 1, .., 250, 0, 1, .., as in the vectors
of BLAKE3's authors and of RFC 9861, and key and context are those of the former. An output is read as a little-endian number. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
namespace HashVectors
def ptn (n : Nat) : Str := (List.range n).map fun i => .ofNat (i % 251)
def head (t : UInt64) (f : UInt8) : Str := bytes [t] ++ [f]
def key : Str := %s''' .replace("i % 251", "i %% 251") % list(KEY))
    for name, (f, k, *_, ns) in F.items():
        for n in ns:
            if ns is AT: s, t = KEY + struct.pack("<QB", *AT[n]) + bytes(range(64)), "(key ++ head 0x%x %d ++ ptn 64)" % AT[n]
            elif n == "abc": s, t = b"abc", "[97, 98, 99]"
            else: s, t = KEY[:k] + bytes(i % 251 for i in range(n)), f"(key ++ ptn {n})" if k else f"(ptn {n})"
            y = f(s)
            by = "delta %s; rw [%s]; " % ((name + " " + FAST[name][0]).strip(), FAST[name][1]) if name in FAST else ""
            print(f"theorem {name}_{n} : ({name} {t}).length = {len(y)} ∧ num ({name} {t}) =\n    0x{y[::-1].hex()} := by {by}decide +kernel")
    print("end HashVectors")
