"""For gostep.py: the records of a run, the branches that are disclosed, and the search for secrets by value."""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/..")
import kinds as inputs

# Branches whose outcome the caller learns: a key or nonce out of range, r or s zero, a zero denominator.
DISCLOSED = r"inRange\(.*== 0|r\.isZero\(\)\|s\.isZero\(\) == 1|failed == 1|k\.q\[0\] != 4"
# Operations after which the caller holds a key.  After any other, a copy of the key or the nonce fails the run.
HOLDS = r"key_draw|api_(bytes|generate_public|parse_)"


def records(lib, curve, op, kinds):
    """Two random records and one of zeros (1, 2, .. for scalars that must not be 0), all with the public inputs of the first."""
    data, _ = inputs.table(curve, kinds, 1, f"{lib}.{curve}.{op}", "^$")
    size, n, at = int.from_bytes(data[4:8], "little"), inputs.CURVES[curve].size, 0
    r = [bytearray(data[9 + i * (size + 1):][:size]) for i in range(2)] + [bytearray(size)]
    for i, k in enumerate(re.sub(r"(\d)(.)", lambda m: m[2] * int(m[1]), kinds)):
        w = n * (2 if k in "PQWpqw" else 1)
        for x in r[1:]:
            if k.islower(): x[at:at + w] = r[0][at:at + w]
        if k == "N": r[2][at + w - 1] = i + 1
        at += w
    return r


def table(r):
    return len(r).to_bytes(4, "little") + len(r[0]).to_bytes(4, "little") + b"".join(b"\0" + x for x in r)


def copies(curve, kinds, record, left):
    """Copies of key and nonce (also halved, inverted, in Montgomery's form; as bytes, or as limbs of 60 bits with alternate bits flipped) among the bytes left[place]."""
    cv, out = inputs.CURVES[curve], {}
    n, L = cv.n, cv.size
    R = 1 << (n.bit_length() + 63) // 64 * 64
    names = [name for name, (count, k) in zip(("key", "nonce"), re.findall(r"(\d?)(\D)", kinds)) if k == "N" for _ in range(int(count or 1))]
    for name, x in ((name, int.from_bytes(record[L * i:L * (i + 1)], "big")) for i, name in enumerate(names)):
        for form, v in ((name, x), (name + "*R", x * R % n), (name + "/2", x * pow(2, -1, n) % n), ("R/" + name, pow(x, -1, n) * R % n)):
            limbs = b"".join((v >> 60 * i & (1 << 60) - 1 ^ 0x5555555555555555).to_bytes(8, "little") for i in range(1, 5))
            for place, b in left.items():
                if c := sum(b.count(v.to_bytes(L, e)[8:40]) for e in ("big", "little")): out[f"{form} in {place}"] = c
                if c := b.count(limbs): out[f"limbs of {form} in {place}"] = c
    return out
