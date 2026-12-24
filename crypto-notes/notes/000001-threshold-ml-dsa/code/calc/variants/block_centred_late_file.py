"""One block per session: a forgery from a file that is named after W has opened, on a cut challenge (proofs/block-sessions.md, section 5; ideas/test-hidden/fewer-attempts.md).

Run:  python3 block_centred_late_file.py   (about ten minutes)

Signer, coordinator and the real and ideal parts are those of block_centred_inputs.py. Party 1 is honest and party 2 is corrupt.
The challenge is cut: SampleInBall reads only the first bits of the hash, at the signers and at the verifier, which is otherwise that of FIPS 204. With no cut there are 2^225.3 challenges.
Once W has opened, the coordinator keeps two lists: the challenges that Pick gives on the approved message under files of its choice, and those of other messages on the high bits of the best offset. It names the file at which two meet, and the response signs the other message.
"""
import itertools
import math
import os
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import block_centred_inputs as toy
from block_centred_inputs import FILE, Key, Lead, MSG, OTHER, Q, World, centre, make, np, rd, unit
from _moulin_late import decompose, hashlib, pack, sample_in_ball


class Cut(Key):
    def __init__(K, bits):
        super().__init__(1, 4)
        K.bits = bits

    def seed(K, ct): return (int.from_bytes(ct[:3], "big") >> 24 - K.bits).to_bytes(3, "big") if K.bits else ct
    def hash(K, mu, w1): return hashlib.shake_256(mu + pack(w1, 4)).digest(48)

    def challenge(K, mu, p):
        w1 = (p + 512) % 2**14 // 1024
        ct = K.hash(mu, w1)
        c = sample_in_ball(K.seed(ct))
        full = np.correlate(c, c, "full")[255:]
        return w1, ct, c, full[:128] - np.r_[0, full[:128:-1]]

    def passes(K, m, sig):
        """Verify_internal of FIPS 204 on a well-formed signature, with the cut."""
        bits = np.unpackbits(np.frombuffer(sig[48:3248], np.uint8), bitorder="little").reshape(1280, 20).astype(np.int64)
        z, tail, h = 2**19 - (bits << np.arange(20)).sum(1), sig[3248:], np.zeros(1536, bool)
        for i in range(6):
            h[[256 * i + k for k in tail[tail[54 + i] if i else 0:tail[55 + i]]]] = True
        high, low = decompose((K.A.times(z) - K.times(sample_in_ball(K.seed(sig[:48])), K.t1 * 8192 % Q)) % Q)
        return bool(np.abs(z).max() < 2**19 - 196) and K.hash(K.mu(m), (high + h * np.where(low > 0, 1, -1)) % 16) == sig[:48]


def late(W, bits, na):
    """One request for each attempt, on a consent. Gives the forgeries and the candidates on both lists."""
    K = toy.KEYS[0] = Cut(bits)
    C, forged, tried, n = Lead(W), 0, 0, itertools.count()
    B = C.block(na)
    for a in range(na):
        C.approve(B)
        R = C.one(B, [a])
        w = R["W"][0].tobytes()
        best = K.chosen(R["mu"], w, FILE, bound=np.inf)                           # the best offset on the file of the task, for the other message
        at, files, others = int(np.abs(centre(K.unpack(R["W"][0])[:256], 1024)).argmax()), {}, {}
        for e in itertools.count():
            file = FILE[:512] + make(unit(0), unit(0), [unit(at), unit(e) + 2 * unit(e // 256)])[512:] if e else FILE
            x, other = K.chosen(R["mu"], w, file), OTHER + b" %d" % next(n)
            ct = K.hash(K.mu(other), best["w1"])
            files[K.seed(x["ct"])], others[K.seed(ct)], tried = file, (other, ct), tried + 2
            met = next((s for s in (K.seed(x["ct"]), K.seed(ct)) if s in files and s in others), None)
            if met:
                break
        (_, x, z), = C.four(C.upto(R, told=dict(file=files[met]), file=files[met]))
        other, ct = others[met]
        sig = K.assemble(z, dict(c=x["c"], w1=best["w1"], ct=ct), best["o"])
        forged += bool(sig) and K.passes(other, sig)                              # the judge: party 1 approved MSG alone
    return forged, tried


def whole(W):
    """With no cut the verifier above agrees with the stock verifier, on honest signatures and on another message."""
    K = toy.KEYS[0] = Cut(0)
    C = Lead(W, 2, 2, ())
    B = C.block(12)
    sigs = [g for a, x, z in C.run(B) for g in [K.assemble(z, x, x["o"])] if g]
    return sum(K.valid(MSG, g) for g in sigs), all(K.passes(m, g) == K.valid(m, g) for g in sigs for m in (MSG, OTHER))


if __name__ == "__main__":
    bad, over = [], []

    def check(name, holds):
        print(("ok   " if holds else "FAIL ") + name, flush=True)
        bad.extend([] if holds else [name])

    n, same = whole(World(0))
    check("with no cut the verifier of this script agrees with the stock one, on %d valid signatures and on another message" % n, n > 0 and same)
    for bits, na in ((16, 16), (20, 16), (24, 8)):
        forged, tried = late(World(bits, ["no file in the reply"]), bits, na)
        over.append((forged, tried / 2 ** (bits / 2)))
        check("the reply to round 1 names the file, challenge of %d bits: forgeries in %d of %d attempts, 2^(%d + %.1f) candidates for each" % (bits, forged, na, bits // 2, math.log2(over[-1][1] / max(forged, 1))), forged > 0)
    forged, tried = late(World(20), 20, 16)
    check("control, all rules, challenge of 20 bits: forgeries in %d of 16 attempts, from 2^%.1f candidates" % (forged, math.log2(tried)), forged == 0)
    more = math.log2(sum(x for _, x in over) / sum(f for f, _ in over))
    print("     2^(b/2 + %.1f) candidates for a forgery over the three sizes, so 2^%.1f at b = 225.3; a message takes two calls of the hash, and a file one Pick" % (more, (math.log2(math.comb(256, 49)) + 49) / 2 + more))
    sys.exit(bool(bad))
