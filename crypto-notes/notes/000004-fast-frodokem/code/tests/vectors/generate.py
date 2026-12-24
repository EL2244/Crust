#!/usr/bin/env python3
"""Prints frodo.txt, from the sources of Botan 3.13.0, with its library built in place, and of liboqs 0.15.0.

    generate.py BOTAN_SOURCE LIBOQS_SOURCE
"""
import ctypes, glob, hashlib, json, re, sys

botan_source, liboqs_source = sys.argv[1:]
ctypes.CDLL(max(glob.glob(botan_source + "/libbotan-3.so.13.*")))  # botan3.py then finds it by name
sys.path.insert(0, botan_source + "/src/python")
import botan3

assert botan3.version_string().startswith("Botan 3.13.0"), botan3.version_string()
NAMES = [f"FrodoKEM-{n}-{prg}" for n in (640, 976, 1344) for prg in ("AES", "SHAKE")]


def block(**fields):
    print()
    for name, value in fields.items():
        print(name, "=", value.hex() if isinstance(value, bytes) else value)


def digest(data):
    return hashlib.shake_256(data).digest(16)


class Drbg:
    """NIST's AES-256 CTR_DRBG with no derivation function."""

    def __init__(self, seed):
        self.key, self.v = bytes(32), 0
        self.update(seed)

    def stream(self, length):
        aes, out = botan3.BlockCipher("AES-256"), b""
        aes.set_key(self.key)
        while len(out) < length:
            self.v = (self.v + 1) % 2**128
            out += bytes(aes.encrypt(self.v.to_bytes(16, "big")))
        return out[:length]

    def update(self, data):
        t = bytes(a ^ b for a, b in zip(self.stream(48), data))
        self.key, self.v = t[:32], int.from_bytes(t[32:], "big")

    def draw(self, length):
        """One draw, which Botan reads in parts."""
        left = bytearray(self.stream(length))
        self.update(bytes(48))

        def get(count):
            part = bytes(left[:count])
            del left[:count]
            return part

        return botan3.RandomNumberGenerator("custom", get_callback=get)


def rejections(alg, case):
    """The secret for each changed ciphertext, by the byte and the bit changed, and where c1 ends."""
    n, ephemeral = int(alg.split("-")[1]), alg.startswith("e")
    log_q, sec = {640: (15, 16), 976: (16, 24), 1344: (16, 32)}[n]
    se, salt = (sec, 0) if ephemeral else (2 * sec, 2 * sec)
    drbg = Drbg(case["Seed"])
    key = botan3.PrivateKey.create("FrodoKEM", alg, drbg.draw(sec + se + 16))
    public = key.get_public_key()
    ss, ct = botan3.KemEncrypt(public, "Raw").create_shared_key(drbg.draw(sec + salt), b"", 0)
    found = digest(public.to_raw()), digest(key.to_raw()), digest(ct), ss
    assert found == (case["PK"], case["SK"], case["CT"], case["SS"]), alg
    c1 = n * log_q
    c2 = c1 + 8 * log_q
    places = [0, 1, c1 - 2, c1 - 1, c1, c1 + 1, c2 - 2, c2 - 1] + ([c2, len(ct) - 1] if salt else [])
    decrypt, secrets = botan3.KemDecrypt(key, "Raw"), {}
    for at in places:
        for bit in (0x01, 0x80):
            changed = bytearray(ct)
            changed[at] ^= bit
            secrets[at, bit] = decrypt.decrypt_shared_key(b"", 0, bytes(changed))
    return secrets, c1


print("# FrodoKEM known answers. README.md says where they come from.")

text, cases = open(botan_source + "/src/tests/data/pubkey/frodokem_kat.vec").read(), {}
for alg, body in re.findall(r"^\[(\S+)\]$([^[]*)", text, re.M):
    cases[alg] = [{field: bytes.fromhex(value) for field, value in re.findall(r"(\w+) = (\w+)", case)}
                  for case in body.strip().split("\n\n")]
    for i, case in enumerate(cases[alg][:3]):
        block(kind="kat", source=f"Botan frodokem_kat.vec {alg} case {i}", alg=alg, seed=case["Seed"],
              pk_shake=case["PK"], sk_shake=case["SK"], ct_shake=case["CT"], ss=case["SS"])

hashes = json.load(open(liboqs_source + "/tests/KATs/kem/kats.json"))
for name in NAMES:
    block(kind="rsp", source=f"liboqs kats.json {name}", alg="e" + name,
          single=hashes[name]["single"], all=hashes[name]["all"])

found = {alg: rejections(alg, cases[alg][0]) for alg in NAMES + ["e" + name for name in NAMES]}
source = "constructed with Botan 3.13.0, {} case 0".format
for alg, (secrets, _) in found.items():
    block(kind="rejected", source=source(alg), alg=alg, ss_shake=digest(b"".join(secrets.values())))
for alg, (secrets, c1) in found.items():
    for at, bit in ((c1 - 1, 0x01), (c1, 0x80), (max(secrets)[0], 0x01)):
        block(kind="changed", source=source(alg), alg=alg, at=at, xor=bytes([bit]), ss=secrets[at, bit])
