"""A second program for the vectors of Graupel's key generation: each line of vectors/parts.txt.

Run it in this folder.
    python3 check.py ../vectors/parts.txt              forms each line, and then compares it with the file
    python3 check.py ../vectors/parts.txt --changes    also plants changes, each of which must make a line fail

It is independent of the Rust code, though not of the file, and follows specs/graupel-keygen.md (K),
specs/graupel.md (G), specs/moulin-unaided.md (M), the READMEs, FIPS 203 and FIPS 204. The hash functions, the primes, the list of
rows, Uniform and ML-DSA come from graupel/core/reference. It needs numpy, mpmath and pycryptodomex. It runs in no
constant time and protects nothing.
"""
import bisect
import hashlib
import sys
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from types import SimpleNamespace

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "core/reference")]

import mldsa
import mlkem
import mpmath
import numpy as np
from hashes import Stream, cshake256_xof, encode_string, kmacxof256
from params import QS, q
from table import ROWS, uniform_np

P = 16476570255361  # The engine's prime (K, Table 2).

# The true reading of the texts. A planted change replaces some of these values. A value of -1 reverses an order or gives a sign.
TRUE = dict(
    labels={}, prefix="graupel/keygen/", width=2, ends=1, inputs=1, joined=False,
    head=b"graupel1", framed=True, kind=1, entry=2, counted=True, named=True,
    sizes=2, order=0, order_width=8, by_index=False, half=0, keys=1,
    coin_sign=-1, coin_start=1, coin_width=8, packed_coin=False, number=3, digest_in=True,
    step=lambda line: b"u" + bytes([line]), early_in=(), error_in=(), lines={}, numbers={},
    rule=7, weights=1, last={}, by_weight=False, gauss=(25, 8712, 155), error=(25, 1296, 60), sign_bit=1, word="little",
    half_step=2**53, noise=1, scale=(49, 2), rounding="nearest",
    primes=1, small=27, counts=(5, 6, 6, 10), kinds="rts", base=3,
    rows=ROWS, seeds_last=True, large_first=False, by_secret=True, quarter=1,
    move=-1, centred=True, balanced=True, digit_order=1,
    rho_terms=10, seed_terms=12, seed_cut=0, coin_order=1, endian="little", blocks=1, evaluation=False, truncated=False,
    bits="little", xy=1, entry_sign=1, first_row=0, raised=15, mask=7, tie_sign=1, signed=False,
    from_zero=False, layout="prime", own=True, cut=32,
)

# K, Table 3: the line, the number of its stream, the count of rule weights, and the weights named.
CHAINS = {
    "masks": (1, 0, 12, (5018819977,)),
    "noise of gamma": (2, 0, 19, (650 * 2**43,)),
    "masks long": (3, 0, 3, (60, 6)),
    "masks seed": (3, 51, 5, (4218,)),
    "masks tie low": (4, 0, 6, (6962,)),
    "masks tie high": (4, 1, 5, (6747,)),
    "masks m2": (5, 0, 9, (5764803,)),
    "masks m3": (5, 1, 10, (49407927,)),
    "masks of digits": (6, 0, 12, (5018819977,)),
    "errors of row 30 as a seed row": (8, 30, 2, (22, 8)),
}


def seed(label, n, index=0):
    """The seeds of the core's README."""
    return hashlib.shake_256(b"harness/seed" + index.to_bytes(8, "little") + label.encode()).digest(n)


SID, DIGEST, KEY = seed("sid", 64), seed("digest", 64), seed("key", 64)
SHORT = KEY[:32]
join = lambda parts: b"".join(encode_string(x) for x in parts)
G = lambda label, parts: Stream(cshake256_xof(join(parts), b"", label.encode()))
PRF = lambda key, label, parts: Stream(kmacxof256(key, join(parts), label.encode()))
encapsulation_key = lru_cache(None)(mlkem.encapsulation_key)


@lru_cache(None)
def tails(num, den, cut):
    """G, section 10: the tails of the table for exp(-num k^2 / den), cut at cut, in rising order."""
    with mpmath.workdps(100):
        g = [mpmath.exp(-mpmath.mpf(num * k * k) / den) for k in range(cut + 1)]
        mass = [int(mpmath.floor(2**128 * x / (1 + 2 * mpmath.fsum(g[1:])))) for x in g]
    return [sum(mass[k + 1:]) for k in range(cut)][::-1]


def weights_of_a(scale):
    """K, Table 2: the vector W, with gamma_0 from G, Table 2."""
    gamma0 = Fraction(17365 * 223 * 31483 * 123 * 769**8, 20480 * (17365 * 223 + 31483 * 123) * (197256 * q)**2)
    return [round(2**24 * gamma0 * scale[k > 0]) for k in range(128)]


# The values that the texts print as checks.
assert tails(*TRUE["gauss"])[::154] == [11774187, 0x7C21A7F063B9B5BC14E134EC1D3F5A7E]
assert tails(*TRUE["error"])[::59] == [18475363, 0x75F84F7E13E28A8466513D7E4328647B]
assert weights_of_a(TRUE["scale"])[:2] == [3478207438, 141967651]


@lru_cache(None)
def gauss(label, parts, count, table, sign_bit, word):
    """G, section 10: each draw reads 16 bytes. The variance 25.92 of a row's error gives exp(-25 k^2 / 1296)."""
    data, rising, out = PRF(KEY, label, parts).read(16 * count), tails(*table), []
    for at in range(0, len(data), 16):
        x = int.from_bytes(data[at:at + 16], word)
        size = len(rising) - bisect.bisect_right(rising, x >> 1)
        out.append(-size if x & 1 == sign_bit else size)
    return out


@lru_cache(None)
def listed_weights(label, parts, p):
    return uniform_np(G(label, parts), p, 15360).astype(object)


def ternary(x, count, balanced):
    """The digits of x at 3^0, 3^1 and so on. Balanced digits are -1, 0 and 1."""
    out = []
    for _ in range(count):
        out.append((x + 1) % 3 - 1 if balanced else x % 3)
        x = (x - out[-1]) // 3
    return out


def centre(x, p):
    return (x + p // 2) % p - p // 2


def form(**change):
    """Each line of the file, as text, by name."""
    c = SimpleNamespace(**{**TRUE, **change})
    num = lambda x: x.to_bytes(c.width, "little")
    label = lambda x, prefix=c.prefix: c.labels.get(x, prefix + x)
    out = {}

    # K, section 2, and M, the appendix: the committee, the task and the streams.
    seeds = [seed("vectors/keygen kem", 64, i) if c.by_index else seed(f"vectors/keygen kem/{i}", 64) for i in range(3)]
    keys = [encapsulation_key(s[32 * c.half:32 * c.half + 32]) for s in seeds][::c.keys]
    sizes = [x.to_bytes(c.sizes, "little") for x in (2, 3)[::c.ends]]
    parts = sizes + [c.order.to_bytes(c.order_width, "little")] + ([b"".join(keys)] if c.joined else keys)
    committee = hashlib.sha3_512(join([label("committee", "graupel/").encode()] + parts)).digest()
    members = bytes([3] * c.counted) + b"".join(i.to_bytes(c.entry, "little") for i in (1, 2, 3))
    head = encode_string(c.head) if c.framed else c.head
    out["task"] = head + join([bytes([c.kind]), b"\0", committee, members] + [b""] * c.named)

    ciphertexts = [b"lowhigh"] if c.joined else [b"low", b"high"][::c.inputs]
    out["pair key part"] = PRF(SHORT, label("pair"), [num(x) for x in (2, 1)[::c.ends]] + [DIGEST] + ciphertexts).read(32)
    coin = [c.coin_sign * k**3 % P for k in range(c.coin_start, c.coin_start + 12)]
    coin_part = b"".join(x.to_bytes(c.coin_width, "little") for x in coin)
    if c.packed_coin:
        coin_part = sum(x << 44 * k for k, x in enumerate(coin)).to_bytes(66, "little")
    on_coin = lambda number: tuple([SID, coin_part][::c.inputs] + [num(number)])
    for name in ("projection", "claim", "forms"):
        out["stream " + name] = G(label(name), on_coin(c.number)).read(32)
    for name in ("point", "encrypt"):
        parts = [SID] + [num(x) for x in (1, 3)[::c.ends]] + [DIGEST] * c.digest_in
        out["stream " + name] = PRF(SHORT, label(name), parts[::c.inputs]).read(32)

    # K, section 3, with M, section 3.1, for the stream of a draw.
    def draws(name, line, number, count, table):
        parts = [c.step(c.lines.get(name, line)), num(c.numbers.get(name, number))][::c.inputs]
        parts += c.early_in if line < 7 else c.error_in
        return gauss(label("draw", "moulin-u/"), tuple(parts), count, table, c.sign_bit, c.word)

    def chain(name, count):
        line, number, first, named = CHAINS[name]
        w = [1, 6]
        while len(w) < first:
            w.append(c.rule * w[-1] - w[-2])
        w = (w + list(c.last.get(name, named)))[::c.weights]
        g, n = draws(name, line, number, count * len(w), c.gauss), len(w)
        if c.by_weight:
            return [sum(x * y for x, y in zip(w, g[k::count])) for k in range(count)]
        return [sum(x * y for x, y in zip(w, g[n * k:n * k + n])) for k in range(count)]

    counts = {"masks": 2816, "noise of gamma": 128, "errors of row 30 as a seed row": 8}
    drawn = {name: chain(name, counts.get(name, 4)) for name in CHAINS}
    masks, noise = drawn["masks"], drawn["noise of gamma"]
    errors = draws("errors of row 5", 7, 5, 61440, c.error)
    for name in list(CHAINS)[:-1]:
        out[name] = drawn[name][:4]
    out["errors of row 5"] = errors[:16]
    out["errors of row 30 as a seed row"] = drawn["errors of row 30 as a seed row"]

    # K, steps 23.1 and 23.5.
    W = weights_of_a(c.scale)
    share = [(2**30 * w * a + c.noise * v + c.half_step) >> 54 for w, a, v in zip(W, masks, noise)]
    out["gamma share"] = share[:4]
    offset = {"nearest": 2**23, "down": 0, "up": 2**24 - 1}[c.rounding]
    out["gamma opened"] = [(w * o + offset) >> 24 for w, o in zip(W, masks[:4])]

    # K, section 6.2 and the last paragraph of section 12: claims and groups.
    wide, narrow, on_t, on_shares = c.counts
    kinds = dict(
        r=[p for p in QS[::c.primes] for _ in range(narrow if p < 2**c.small else wide)],
        t=[q] * on_t,
        s=[p for p in QS[:6][::c.primes] for _ in range(on_shares)])
    claims = [p for kind in c.kinds for p in kinds[kind]]
    digits = lambda p: next(n for n in range(99) if c.base**n >= p)
    out["claims"] = [f"{p}/{digits(p)}" for p in claims]
    rows = [(name, ring) for name, count, ring, *_ in c.rows for _ in range(count)]
    small = [r for r, (_, ring) in enumerate(rows) if ring == 2]
    large = [r for r, (_, ring) in enumerate(rows) if ring == 1]
    large.sort(key=lambda r: c.seeds_last and rows[r][0] == "seed")
    group = {r: (n + 6 * (n >= 45 or not c.large_first), 0) for n, r in enumerate(large)}
    for n, r in enumerate(small):  # The signing-key row and the zero rows come first, then the rows of each lock secret.
        g, quarter = divmod(n, 4) if n < 4 or c.by_secret else (1 + (n - 4) % 5, (n - 4) // 5)
        group[r] = (g + 45 * c.large_first, range(4)[::c.quarter][quarter])
    out["groups"] = ["%d/%d" % group[r] for r in range(len(rows))]

    p, count = claims[0], digits(claims[0])
    read = (lambda x: centre(x, p)) if c.centred else (lambda x: x % p)
    total = sum(3**k * n for k, n in enumerate(masks[:count][::c.digit_order]))
    out["joined digits"] = [total % p]
    out["moves of the digits"] = [c.move * x for x in ternary(read(total), count, c.balanced)]

    # K, steps 23.5, 24.1 and 24.3: the seeds, the part of t and the public key.
    value = lambda terms: sum(x * P**k for k, x in enumerate(coin[::c.coin_order][:terms]))
    rho = (value(c.rho_terms) % 2**256).to_bytes(32, c.endian)
    out["rho"] = rho
    out["seed of the table"] = (value(c.seed_terms) % 2**512).to_bytes(64, c.endian)[c.seed_cut:c.seed_cut + 32]
    s = np.array([x % q for x in masks[::c.blocks]]).reshape(11, 256)
    product = mldsa.matvec_ntt(mldsa.expand_a(rho), s[:5] if c.evaluation else mldsa.ntt(s[:5]))
    t = ((product if c.evaluation else mldsa.intt(product)) + s[5:]) % q
    out["part of t"] = list(t[0][:4])
    t1 = mldsa.power2round(t)[0]
    out["public key"] = hashlib.shake_256(mldsa.pk_encode(rho, t >> 13 if c.truncated else t1)).digest(32)

    # K, section 6.1: the matrix. A vector of n values meets the first n columns.
    def project(vector, shown):
        rows = []
        for k in range(c.first_row, c.first_row + shown):
            data = np.frombuffer(G(label("projection"), on_coin(k)).read(len(vector) // 4), dtype=np.uint8)
            x, y = np.unpackbits(data, bitorder=c.bits).reshape(-1, 2).T.tolist()[::c.xy]
            rows.append(c.entry_sign * sum(v * a * (1 - 2 * b) for v, a, b in zip(vector, x, y)))
        return rows

    out["projected errors"] = projected = project(errors, 8)
    out["raised"] = [x + c.mask + 2**c.raised for x in projected]
    out["projected tie"] = project([2**24 * g - c.tie_sign * w * a for g, w, a in zip(share, W, masks)], 4)
    shown = (lambda x: centre(x, P)) if c.signed else (lambda x: x % P)
    out["projected values"] = [shown(x) for x in project([x % P for x in masks], 4)]

    # K, section 6.2: the digit sums of claim 0, and the values listed in round 29.
    split = [ternary(read(i**3), count, c.balanced)[::c.digit_order] for i in range(len(masks))]
    out["digit sums"] = [shown(sum(v[k] * z for v, z in zip(split, masks))) for k in range(count)]
    words = np.array([2654435761 * i % 2**32 // c.cut for i in range(92520)], dtype=object)
    at_prime = {
        "prime": words.reshape(6, 15420),
        "value": words.reshape(15420, 6).T,
        "claims first": np.roll(words.reshape(6, 15420), -60, axis=1),
        "claims last": np.hstack([words[:92160].reshape(6, 15360), words[92160:].reshape(6, 60)]),
    }[c.layout]
    first = 0 if c.from_zero else sum(len(kinds[kind]) for kind in c.kinds[:c.kinds.index("s")])
    listed = []
    for n, p in enumerate(kinds["s"]):
        point = at_prime[QS.index(p)]
        beta = listed_weights(label("claim"), on_coin(first + n), p)
        listed.append((beta.dot(point[:15360]) + point[15360 + n % (60 if c.own else on_shares)]) % p)
    out["listed"] = listed
    return {name: v.hex() if isinstance(v, bytes) else " ".join(map(str, v)) for name, v in out.items()}


def swap(x, y):
    return {x: TRUE["prefix"] + y, y: TRUE["prefix"] + x}


CHANGES = {
    # Labels.
    "label graupel/keygen/committee": dict(labels={"committee": "graupel/keygen/committee"}),
    "label graupel/pair": dict(labels={"pair": "graupel/pair"}),
    "labels moulin-u/pair and moulin-u/encrypt": dict(labels={x: "moulin-u/" + x for x in ("pair", "encrypt")}),
    "labels point and encrypt swapped": dict(labels=swap("point", "encrypt")),
    "labels projection and claim swapped": dict(labels=swap("projection", "claim")),
    "labels claim and forms swapped": dict(labels=swap("claim", "forms")),
    "prefix graupel/ with no keygen": dict(prefix="graupel/"),
    "prefix graupel/keygen- with a hyphen": dict(prefix="graupel/keygen-"),
    "label graupel/keygen/draw": dict(labels={"draw": "graupel/keygen/draw"}),
    "label graupel/draw": dict(labels={"draw": "graupel/draw"}),
    "label moulin-graupel/keygen/draw": dict(labels={"draw": "moulin-graupel/keygen/draw"}),
    # The committee and the task.
    "the task begins with moulin-u": dict(head=b"moulin-u"),
    "the first eight bytes of the task are not a part": dict(framed=False),
    "kind 2": dict(kind=2),
    "entries of the list of parties in one byte": dict(entry=1),
    "no count before the list of parties": dict(counted=False),
    "the empty name adds no part": dict(named=False),
    "T and N in one byte each": dict(sizes=1),
    "order number 1": dict(order=1),
    "order number in two bytes": dict(order_width=2),
    "the party's number as the index of its seed": dict(by_index=True),
    "z for d": dict(half=1),
    "keys backwards": dict(keys=-1),
    "keys in one part, and ciphertexts in one part": dict(joined=True),
    # Inputs of the streams.
    "numbers in one byte": dict(width=1),
    "numbers in four bytes": dict(width=4),
    "pairs of numbers swapped": dict(ends=-1),
    "inputs backwards": dict(inputs=-1),
    "the coin with the other sign": dict(coin_sign=1),
    "the coin from k = 0": dict(coin_start=0),
    "values of the coin in six bytes": dict(coin_width=6),
    "the coin packed at 44 bits": dict(packed_coin=True),
    "stream number 4": dict(number=4),
    "no digest in a point or in Encrypt": dict(digest_in=False),
    # Draws.
    "the line's number as a digit": dict(step=lambda line: b"u%d" % line),
    "lines counted from 0": dict(step=lambda line: b"u" + bytes([line - 1])),
    "the line's number before the letter": dict(step=lambda line: bytes([line]) + b"u"),
    "an empty last part on lines 1 to 6": dict(early_in=(b"",)),
    "an empty last part on lines 7 and 8": dict(error_in=(b"",)),
    "the digest as last part on lines 7 and 8": dict(error_in=(DIGEST,)),
    "the masks of digits on line 1": dict(lines={"masks of digits": 1}),
    "a seed row on line 7": dict(lines={"errors of row 30 as a seed row": 7}),
    "seed groups counted from 0": dict(numbers={"masks seed": 0}),
    "numbers of the tie's limbs swapped": dict(numbers={"masks tie low": 1, "masks tie high": 0}),
    "numbers of m2 and m3 swapped": dict(numbers={"masks m2": 1, "masks m3": 0}),
    "rows counted from 1": dict(numbers={"errors of row 5": 6, "errors of row 30 as a seed row": 31}),
    "the rule for weights takes 6 for 7": dict(rule=6),
    "weights backwards": dict(weights=-1),
    "draws weight after weight": dict(by_weight=True),
    **{f"last weight plus 1 in {name}": dict(last={name: named[:-1] + (named[-1] + 1,)})
       for name, (*_, named) in CHAINS.items()},
    "named weights swapped": dict(last={name: named[::-1] for name, (*_, named) in CHAINS.items()}),
    "Gauss with 8,713 for 8,712": dict(gauss=(25, 8713, 155)),
    "Gauss cut at 70": dict(gauss=(25, 8712, 70)),
    "errors of variance 25.94": dict(error=(25, 1297, 60)),
    "errors of deviation 4.53": dict(error=(10000, 410418, 60)),
    "errors by exp(-k^2 / 25.92)": dict(error=(25, 648, 60)),
    "errors cut at 24": dict(error=(25, 1296, 24)),
    "a draw is negative if its word is even": dict(sign_bit=0),
    "words of a draw high byte first": dict(word="big"),
    # Gamma.
    "the share of gamma rounds down": dict(half_step=0),
    "the noise of gamma with the other sign": dict(noise=-1),
    "W from (48, 2, ..., 2)": dict(scale=(48, 2)),
    "W from (49, 1, ..., 1)": dict(scale=(49, 1)),
    "opened gamma rounds down": dict(rounding="down"),
    "opened gamma rounds up": dict(rounding="up"),
    # Claims, groups and digits.
    "primes backwards": dict(primes=-1),
    "six claims below 2^26": dict(small=26),
    "six claims below 2^28": dict(small=28),
    "five claims at each prime": dict(counts=(5, 5, 6, 10)),
    "five claims on t": dict(counts=(5, 6, 5, 10)),
    "nine claims on shares at each prime": dict(counts=(5, 6, 6, 9)),
    "claims on shares before those on t": dict(kinds="rst"),
    "claims on t first": dict(kinds="trs"),
    "digits counted in base 2": dict(base=2),
    "seed rows end the table": dict(rows=ROWS[:11] + ROWS[12:] + ROWS[11:12]),
    "rows of the small ring end the table": dict(rows=ROWS[3:] + ROWS[:3]),
    "seed groups in the table's order": dict(seeds_last=False),
    "groups of the large ring first": dict(large_first=True),
    "lock rows dealt to groups in turn": dict(by_secret=False),
    "quarters backwards": dict(quarter=-1),
    "digits added in step 23.2": dict(move=1),
    "weights not centred": dict(centred=False),
    "digits 0, 1 and 2": dict(balanced=False),
    "high digit first": dict(digit_order=-1),
    # The seeds, t and the public key.
    "rho from twelve values": dict(rho_terms=12),
    "the table's seed from ten values": dict(seed_terms=10),
    "the table's seed from eleven values": dict(seed_terms=11),
    "the table's seed from the last 32 bytes": dict(seed_cut=32),
    "the coin backwards in the seeds": dict(coin_order=-1),
    "seeds high byte first": dict(endian="big"),
    "masks on s backwards": dict(blocks=-1),
    "masks on s in evaluation form": dict(evaluation=True),
    "t1 by truncation": dict(truncated=True),
    # The matrix.
    "high bit of each byte first": dict(bits="big"),
    "x and y swapped": dict(xy=-1),
    "entries with the other sign": dict(entry_sign=-1),
    "rows of the matrix from 1": dict(first_row=1),
    "raised by the whole range": dict(raised=16),
    "raised with no mask": dict(mask=0),
    "the tie adds W a": dict(tie_sign=-1),
    "values modulo P shown centred": dict(signed=True),
    # The listed values.
    "claims on shares counted from 0": dict(from_zero=True),
    "a point value after value": dict(layout="value"),
    "values on claims first at each prime": dict(layout="claims first"),
    "values on claims after all primes": dict(layout="claims last"),
    "values on claims counted within a prime": dict(own=False),
    "words of the point cut to 26 bits": dict(cut=64),
}


def main(path, changes):
    formed = form()
    text = Path(path).read_text().splitlines()
    pairs = [line.partition(" = ")[::2] for line in text if line.strip() and not line.startswith("#")]
    given = dict(pairs)
    names = list(formed) + [name for name in given if name not in formed]
    twice = {name for name in given if sum(name == x for x, _ in pairs) > 1}
    failed = [name for name in names if formed.get(name) != given.get(name) or name in twice]
    for n, name in enumerate(names, 1):
        why = " (the file lacks it)" * (name not in given) + " (not formed)" * (name not in formed)
        why += " (the file holds it twice)" * (name in twice)
        print(f"{n} {name}: {'FAIL' + why if name in failed else 'pass'}")
    print(f"lines: {len(names) - len(failed)} of {len(names)} pass")
    if not changes:
        return bool(failed)
    caught, missed = set(), 0
    for text, change in CHANGES.items():
        other = form(**change)
        hit = [n for n, name in enumerate(names, 1) if name not in failed and other[name] != given[name]]
        caught.update(hit)
        missed += not hit
        print(f"change, {text}: {'fails ' + ' '.join(map(str, hit)) if hit else 'NOT CAUGHT'}")
    print(f"changes: {len(CHANGES) - missed} of {len(CHANGES)} caught")
    print(f"lines that fail under some change: {len(caught)} of {len(names)}")
    return bool(failed or missed or len(caught) < len(names))


if __name__ == "__main__":
    files = [x for x in sys.argv[1:] if x != "--changes"]
    if len(files) != 1:
        sys.exit("Usage: python3 check.py FILE [--changes]")
    sys.exit(main(files[0], "--changes" in sys.argv))
