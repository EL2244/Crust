"""The caller gives the signer a public key with bytes of y changed (Section "Three misuses").

    python3 wrong_public_key.py [path/to/faest-ref]

Let a be a byte of the state after the last S-box layer. With the matching byte of y changed by
delta, one constraint takes the value S^-1(a) + S^-1(a + delta). The signer drops it, so its a_0
differs from the verifier's by a known multiple of that value, and the last challenge tests a guess.
The signer uses fresh rho. The search sees only the true public key and the invalid signatures.
"""

import itertools
import random
from multiprocessing import Pool

import numpy as np
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes

from signers import Faest, library, sign
from faest import B, PARAMS, RC, SB, keyexp, rk, shift

INVERSE = [SB.index(a) for a in range(256)]
MSG = b"message"


def states(delta):
    """For each value that the constraint can take, the bytes a that give it."""
    table = {}
    for a in range(256):
        table.setdefault(INVERSE[a] ^ INVERSE[a ^ delta], set()).add(a)
    return table


def query(F, signer, pk, changes):
    """Signs with y[i] changed by delta for each (i, delta), all in the first block of y.

    Returns the candidates for each state byte, and the number of hashes spent.
    """
    y = bytearray(pk[1])
    for i, delta in changes:
        y[i] ^= delta
    wrong = (pk[0], bytes(y))
    sig = signer(wrong)

    inputs, oracles = {}, F.H
    F.H = lambda tag, m, n: oracles(tag, inputs.__setitem__(tag, m) or m, n)
    assert not F.verify(MSG, wrong, sig)
    F.H = oracles
    n, ch3 = F.lb, F.parse(sig)[6]
    last = inputs[11]
    ch2, a0, rest = last[: 3 * n + 8], last[3 * n + 8 : 4 * n + 8], last[4 * n + 8 :]
    scale = 1
    for _ in range(7):
        scale = F.mul(scale, F.lastv[2])

    block, terms = 4 * F.Nst, []
    for i, delta in changes:
        place = shift(list(range(block)), F.Nst, True).index(i)
        later = block - 1 - place + (F.beta - 1) * block * F.R // 2
        weight = F.mul(scale, F.zkhash(ch2, [1] + [0] * later, 0))
        terms.append([(F.mul(weight, F.bc(e)), a) for e, a in states(delta).items()])

    start, tail, count = oracles.sh(ch2), rest + bytes([11]), 0
    for outer in itertools.product(*terms[:-1]):
        base = int.from_bytes(a0, "little")
        for term, _ in outer:
            base ^= term
        for term, a in terms[-1]:
            count += 1
            trial = start.copy()
            trial.update(B(base ^ term, n) + tail)
            if trial.digest(n) == ch3:
                return [s for _, s in outer] + [a], count
    raise AssertionError("no value fits")


def last_key(F, key):
    return rk(keyexp(key, F.Nk, F.Nst, F.R), F.Nst, F.R)


def invert_aes128_schedule(last):
    w = {40 + j: last[4 * j : 4 * j + 4] for j in range(4)}
    for i in range(43, 3, -1):
        t = w[i - 1]
        if i % 4 == 0:
            t = [SB[b] for b in t[1:] + t[:1]]
            t[0] ^= RC[i // 4 - 1]
        w[i - 4] = [p ^ q for p, q in zip(w[i], t)]
    return bytes(w[0] + w[1] + w[2] + w[3])


def setup(name, seed):
    coins = random.Random(repr((name, seed))).randbytes
    F = Faest(name)
    k, pk = F.keygen(coins)
    return F, k, pk, lambda wrong: sign(name, MSG, k, wrong, coins(F.lb))


def byte_by_byte(name):
    """Two calls for each byte of the first block of y, which always leave one candidate."""
    F, k, pk, signer = setup(name, 0)
    found = []
    for i in range(4 * F.Nst):
        (a,) = set.intersection(*(query(F, signer, pk, [(i, d)])[0][0] for d in (1, 2)))
        found.append(a ^ pk[1][i])
    if F.EM:
        assert bytes(a ^ b for a, b in zip(found, last_key(F, pk[0]))) == k
    else:
        assert found == last_key(F, k)
        assert F.lam > 128 or invert_aes128_schedule(found) == k
    what = "key" if F.EM or F.lam == 128 else "last round key"
    return f"PASS {name}: {what} ({len(found)} bytes) in {2 * len(found)} calls"


def five_calls(seed):
    """EM-128f: three bytes of y per call, then a search of the keys that remain."""
    F, k, pk, signer = setup("EM-128f", seed)
    candidates, hashes = [], 0
    for start in range(0, 15, 3):
        found, count = query(F, signer, pk, [(i, 1) for i in range(start, start + 3)])
        candidates += found
        hashes += count
    offset = [a ^ b for a, b in zip(pk[1], last_key(F, pk[0]))]
    heads = itertools.product(*([a ^ b for a in s] for s, b in zip(candidates, offset)))
    keys = np.zeros((np.prod([len(s) for s in candidates]), 16), np.uint8)
    keys[:, :15] = list(heads)
    cipher = Cipher(algorithms.AES(pk[0]), modes.ECB()).encryptor()
    y = np.frombuffer(pk[1], np.uint8)
    for last in range(256):
        keys[:, 15] = last
        images = np.frombuffer(cipher.update(keys.tobytes()), np.uint8).reshape(-1, 16) ^ keys
        for match in keys[(images == y).all(axis=1)]:
            assert match.tobytes() == k
            return hashes, 256 * len(keys)
    raise AssertionError("no key fits")


if __name__ == "__main__":
    assert max(len(a & b) for a in states(1).values() for b in states(2).values()) == 1
    print("Signer:", "faest-ref" if library else "first/faest.py")
    with Pool(4) as pool:
        for line in pool.imap(byte_by_byte, [name for name in PARAMS if name.endswith("f")]):
            print(line, flush=True)
        runs = pool.map(five_calls, range(4), 1)
    hashes, keys = (np.log2(np.mean(column)) for column in zip(*runs))
    print(f"PASS EM-128f: key in five calls, {len(runs)} of {len(runs)} runs,", end=" ")
    print(f"on average 2^{hashes:.1f} hashes and 2^{keys:.1f} candidate keys")
