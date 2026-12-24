#!/usr/bin/env python3
"""The reader of one disk plays that party in a refresh of Nunatak (on the steps of proofs/nunatak-refresh.md, section 1).

Run: python3 adaptive-nunatak-refresh-links.py   (seconds)

Three parties hold two of three pieces each, and piece J with pair key J lies at the two parties other than J. The adversary is the network. It reads disk 0 before a refresh and one disk after it. The first read
comes before the birth at which the parties draw their link keys, unless a line says otherwise.
Real: a key of ML-DSA-65 in uniform pieces, ML-KEM-1024, link keys of ML-DSA-87, pads, tags and OpenSSL's verifier. SHAKE256 stands for the keyed functions.
Ideal: the first dealing, the outside channel for descriptions, and erasure. Salts, hashes of pieces, orders and acknowledgements are left out.
"""
import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA87PrivateKey
from cryptography.hazmat.primitives.asymmetric.mlkem import MLKEM1024PrivateKey, MLKEM1024PublicKey

import _mldsa65 as stock
from _adaptive_plays import H, Q, report, the_key, uniform

D = 2816


class Refused(Exception): pass


def xor(*strings): return bytes(np.bitwise_xor.reduce([np.frombuffer(s, np.uint8) for s in strings]))


def shift(sigma, sid):
    z = uniform((2, D), sigma, sid, "shift")
    return [z[0], z[1], -(z[0] + z[1]) % Q]


def pad(key, sender): return H(key, "pad", sender, size=32)


class Party:
    """disk is all that a read shows. run lives in memory and goes at the end of a refresh."""

    def __init__(p, i, disk, off, seed):
        p.i, p.disk, p.off, p.rng, p.others = i, disk, off, np.random.default_rng(seed), [j for j in range(3) if j != i]

    def birth(p):
        if "fresh link key" not in p.off or "link" not in p.disk:
            p.disk["link"] = MLDSA87PrivateKey.from_seed_bytes(p.rng.bytes(32))
        return p.disk["link"].public_key()

    def signed(p, step, body): return body, p.disk["link"].sign(H(step, p.run["dsc"], p.i, *body))

    def take(p, step, j, message):
        try:
            j == p.i or p.run["keys"][j].verify(message[1], H(step, p.run["dsc"], j, *message[0]))
        except InvalidSignature:
            raise Refused("the signature of party %d, by party %d" % (j, p.i))
        return message[0]

    def round0(p, keys):
        p.run = dict(keys=keys, dsc=H(*[k.public_bytes_raw() for k in keys]), dk={j: MLKEM1024PrivateKey.from_seed_bytes(p.rng.bytes(64)) for j in p.others if j > p.i}, ss={})
        return p.signed(0, [p.rng.bytes(32)] + [k.public_key().public_bytes_raw() for k in p.run["dk"].values()])

    def round1(p, zero):
        p.run["zero"], cts = [p.take(0, j, m) for j, m in enumerate(zero)], []
        for j in range(p.i):
            p.run["ss"][3 - p.i - j], ct = MLKEM1024PublicKey.from_public_bytes(p.run["zero"][j][p.i - j]).encapsulate()
            cts.append(ct)
        return p.signed(1, cts)

    def parts(p, one):
        r, one = p.run, [p.take(1, j, m) for j, m in enumerate(one)]
        r["ss"] |= {3 - p.i - j: dk.decapsulate(one[j][p.i]) for j, dk in r["dk"].items()}
        r["sid"] = H(r["dsc"], *sum(r["zero"] + one, []))
        r["pair"] = {J: xor(H(x, r["sid"], "kappa", size=32), H(p.disk["pair"][J], r["sid"], "carry", size=32)) for J, x in r["ss"].items()}
        r["key"] = {J: H(x, r["sid"], "run key", size=32) for J, x in r["ss"].items()}
        r["part"] = p.rng.bytes(32)
        return {j: (xor(r["part"], pad(r["key"][3 - p.i - j], p.i)), H(r["key"][3 - p.i - j], "tag", p.i, r["part"])) for j in p.others}

    def echo(p, got):
        r, parts = p.run, []
        for j, (body, tag) in got.items():
            parts.append(xor(body, pad(r["key"][3 - p.i - j], j)))
            if tag != H(r["key"][3 - p.i - j], "tag", j, parts[-1]):
                raise Refused("a tag")
        r["sigma"] = xor(r["part"], *parts)
        r["new"] = {J: (x + shift(r["sigma"], r["sid"])[J]) % Q for J, x in p.disk["piece"].items()}
        return {j: p.head(j, p.i) for j in p.others}

    def head(p, j, sender): return H(p.run["key"][3 - p.i - j], "echo", sender, p.run["sigma"], p.run["new"][3 - p.i - j], p.run["pair"][3 - p.i - j])

    def store(p, got):
        if any(tag != p.head(j, j) for j, tag in got.items()):
            raise Refused("an echo")
        p.disk |= dict(piece=p.run["new"], pair=p.run["pair"])
        if "fresh link key" not in p.off:
            del p.disk["link"]
        p.run = None


def refresh(parties, keys):
    """Runs all steps. Returns the name of the run, the recorded parts and the memory of the process at number 0."""
    zero = [p.round0(keys) for p in parties]
    one = [p.round1(zero) for p in parties]
    parts = [p.parts(one) for p in parties]
    sid, memory = parties[0].run["sid"], parties[0].run
    echoes = [p.echo({j: parts[j][p.i] for j in p.others}) for p in parties]
    for p in parties:
        p.store({j: echoes[j][p.i] for j in p.others})
    return sid, parts, memory


def play(off, move, second, seed):
    rng = np.random.default_rng(seed)
    key = stock.Key(rng)
    piece = list(rng.integers(0, Q, (2, D)))
    piece.append((np.concatenate([key.s1.reshape(-1), key.s2.reshape(-1)]) - piece[0] - piece[1]) % Q)
    pair = [rng.bytes(32) for _ in range(3)]
    parties = [Party(i, dict(piece={J: piece[J] for J in range(3) if J != i}, pair={J: pair[J] for J in range(3) if J != i}), off, [seed, i + 1]) for i in range(3)]
    refresh(parties, [p.birth() for p in parties])
    first = dict(parties[0].disk)      # the read of the first epoch
    keys = [p.birth() for p in parties]
    first = dict(parties[0].disk) if move == "after the birth" else first
    if move in ("stand in", "after the birth"):      # the network cuts party 0 off, and runs its code on the disk that it has read
        parties[0] = Party(0, dict(first), ("fresh link key",), [seed, 9])
        parties[0].birth()
    try:
        sid, parts, memory = refresh(parties, keys)
    except Refused as why:
        return "refused at " + str(why)
    sigma, late = memory["sigma"], parties[second].disk
    if move == "watch":      # it tries each pair key of both disks on the recorded parts, and keeps what meets a tag
        tried = {a: x for a in range(3) for body, tag in parts[a].values() for k in [*first["pair"].values(), *late["pair"].values()] for x in [xor(body, pad(k, a))] if tag == H(k, "tag", a, x)}
        if len(tried) < 3:
            return "parts opened: %d" % len(tried)
        sigma = xor(*tried.values())
    old = first["piece"] | {J: (x - shift(sigma, sid)[J]) % Q for J, x in late["piece"].items() if J not in first["piece"]}
    return the_key(key, sum(old.values())[:1280] % Q)


for kind, text, off, move, second in (
        ("event", "the link keys last; the reader of disk 0 plays party 0 in the refresh, and then reads disk 1", ("fresh link key",), "stand in", 1),
        ("event", "the same with disk 2", ("fresh link key",), "stand in", 2),
        ("control", "the link keys are new for the refresh", (), "stand in", 1),
        ("control", "the link keys last, and the reader lets party 0 run", ("fresh link key",), "watch", 1),
        ("event", "all rules; disk 0 is read after the birth, so its reader plays party 0", (), "after the birth", 1),
        ("event", "all rules; party 0 is still held during the refresh, and disk 1 is read after it", (), "hold", 1),
        ("control", "all rules; party 0 is held, and no other disk is read", (), "hold", 0)):
    got = [play(off, move, second, seed) for seed in range(4)]
    report(kind, text + "".join(f" ({w})" for w in {g for g in got if isinstance(g, str)}), sum(g is True for g in got), 4)
