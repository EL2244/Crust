"""Pair keys through relays (proofs/other-sets-machinery.md, section 3), on real ML-KEM-1024 and ML-DSA-87.

Run: python3 sets_machinery_links.py
Seven holders, two of them corrupt. The attacker sees all messages, may change them, and is handed the secrets of chosen
encapsulations between honest holders, as if it had broken them. We count the pair keys and hidden seeds that it computes.
Keys and the name of the run are given, and SHAKE256 stands for F and H'. Each play runs once for each honest holder as m, and the attacker tries all its ways to read values in each play.
"""
import hashlib
import os
from itertools import combinations

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa, mlkem

N, F_, KEY, MAC, DIG = 7, 2, 36, 32, 72
C = {5, 6}                             # the corrupt holders
HONEST = [j for j in range(N) if j not in C]
PAIRS = list(combinations(range(N), 2))


def enc(*xs):
    out = b""
    for x in xs:
        x = x if isinstance(x, bytes) else repr(x).encode()
        out += len(x).to_bytes(4, "little") + x
    return out


H = lambda word, n, *xs: hashlib.shake_256(b"H" + enc(word, *xs)).digest(n)
F = lambda k, word, n, *xs: hashlib.shake_256(b"F" + enc(k, word, *xs)).digest(n)
xor = lambda a, b: bytes(x ^ y for x, y in zip(a, b))
lo = lambda a, b: (min(a, b), max(a, b))
derives = lambda j, a, b: a if (a + b + j) % 2 == 0 else b          # the near end of the pair a < b, which derives the value of relay j
listed = lambda j, v: [p for p in PAIRS if j not in p and v in p and derives(j, *p) != v]


class Rules:
    def __init__(s, relays=True, signed=False, drop=()):
        s.relays, s.signed, s.drop = relays, signed, drop

    def link(s, name, a, b, ct, sec):
        a, b = lo(a, b)
        return H("link", KEY, name, a, b, ct[a, b], ct[b, a], sec[a, b], sec[b, a])

    def value(s, lam, name, j, a, b):
        return F(lam, "relay", KEY, name, j, *((derives(j, a, b),) if "pair" in s.drop else (a, b)))

    def pad(s, lam, name, j, v, n):
        return F(lam, "relay-send", n, name, *(lo(j, v) if "direction" in s.drop else (j, v)))

    def part(s, lam, name, j, v, values):
        body = xor(values, s.pad(lam, name, j, v, len(values)))
        return body, F(lam, "relay-mac", MAC, name, j, v, H("list", DIG, body))

    def pair(s, name, a, b, lam, values):
        a, b = lo(a, b)
        if not s.relays:
            return lam
        return H("pair", KEY, name, a, b, F(lam, "direct", KEY, name, a, b), *[values[j] for j in range(N) if j not in (a, b)])


def maker(U):
    rest = [j for j in range(N) if j not in U]
    return rest[sum(U) % len(rest)], rest[(sum(U) + 1) % len(rest)]


def guesses(R, name, spy, msg):
    """The attacker's three tables of values of relays, by end, pair and relay, from messages and the link keys that it holds: as they are,
    with the pad of a known list laid on the list in the other direction, and with a value carried to all pairs of its near end."""
    def read(pads):
        out = {}
        for j in range(N):
            for p in PAIRS:
                if j not in p:
                    d = derives(j, *p)
                    o = p[0] + p[1] - d
                    at = KEY * listed(j, o).index(p)
                    if (d, j) in spy:
                        out[d, p, j] = R.value(spy[d, j], name, j, *p)
                    if (j, o) in msg and len(msg[j, o][0]) <= at:                  # a list that was cut gives an empty value
                        out[o, p, j] = b""
                    elif len(pads.get((j, o), b"")) >= at + KEY:
                        out[o, p, j] = xor(msg[j, o][0], pads[j, o])[at:at + KEY]
                        out.setdefault((d, p, j), out[o, p, j])
        return out
    pads = {(j, v): R.pad(spy[v, j], name, j, v, len(msg[j, v][0])) for j, v in msg if (v, j) in spy}
    back = dict(pads)
    for j, v in msg:
        if (j, v) not in pads and (v, j) in msg and all((v, derives(v, *p)) in spy for p in listed(v, j)):
            back[j, v] = xor(msg[v, j][0], b"".join(R.value(spy[v, derives(v, *p)], name, v, *p) for p in listed(v, j)))
    plain = read(pads)
    wide = dict(plain)
    for (v, p, j), x in plain.items():
        for p2 in PAIRS:
            if j not in p2 and derives(j, *p2) == derives(j, *p):
                wide.setdefault((p2[0], p2, j), x), wide.setdefault((p2[1], p2, j), x)
    return plain, read(back), wide


def run(R, m, given, swap=(), bend=None, cut=False):
    """given: ordered pairs (sender, receiver) whose secrets the attacker holds. swap: the receivers toward which it replaces the ciphertext of m by its own,
    and then plays m. bend: a receiver, and the pair whose value in its list from m it shifts by one bit; a corrupt near end follows. cut: it empties all lists from m.
    It also sends the lists of each holder that has stopped at a signature, toward all whose end of the link it holds."""
    dk = [mlkem.MLKEM1024PrivateKey.generate() for _ in range(N)]
    sk = [mldsa.MLDSA87PrivateKey.generate() for _ in range(N)]
    name = H("name", DIG, *[k.public_key().public_bytes_raw() for k in dk], *[os.urandom(DIG) for _ in range(N)])
    ct, sec = {}, {}
    for j in range(N):
        for l in range(N):
            if j != l:
                sec[j, l], ct[j, l] = dk[l].public_key().encapsulate()
    lists = {j: [H("ct", DIG, ct[j, l]) for l in range(N) if l != j] for j in range(N)}
    sigs = {j: sk[j].sign(enc(name, j, *lists[j]), b"seed-engine/setup") for j in range(N)}
    seen, known = dict(ct), {p: sec[p] for p in sec if p in given or set(p) & C}
    sent = dict(known)                                              # secrets as their senders hold them
    for v in swap:
        known[m, v], seen[m, v] = dk[v].public_key().encapsulate()
    # step 1: each end's view of its links
    lam, stop = {}, {}
    for j in range(N):
        for l in range(N):
            if l != j and R.signed and "signature" not in R.drop and j not in C:
                got = [H("ct", DIG, seen[l, j]) if v == j else d for v, d in zip([v for v in range(N) if v != l], lists[l])]
                try:
                    sk[l].public_key().verify(sigs[l], enc(name, l, *got), b"seed-engine/setup")
                except InvalidSignature:
                    stop[j] = "signature"
        if j not in stop:
            lam.update({(j, l): R.link(name, j, l, {(j, l): ct[j, l], (l, j): seen[l, j]}, {(j, l): sec[j, l], (l, j): dk[j].decapsulate(seen[l, j])}) for l in range(N) if l != j})
    # the attacker's view of each end of each link, where it has both secrets
    spy = {(j, l): R.link(name, j, l, {(j, l): ct[j, l], (l, j): seen[l, j]}, {(j, l): sent[j, l], (l, j): known[l, j]}) for j, l in sent if (l, j) in known}
    val, msg = {}, {}
    if R.relays:
        msg = {(j, v): R.part(lam[j, v], name, j, v, b"".join(R.value(lam[j, derives(j, *p)], name, j, *p) for p in listed(j, v))) for j, v in lam}
        for j, v in [(m, v) for v in swap] + [(j, v) for j in stop for v in range(N)]:      # it plays j, under the receiver's end of the link
            if (v, j) in spy:
                msg[j, v] = R.part(spy[v, j], name, j, v, b"".join(R.value(spy[derives(j, *p), j], name, j, *p) if (derives(j, *p), j) in spy else bytes(KEY) for p in listed(j, v)))
        if bend:
            (body, tag), at = msg[m, bend[0]], KEY * listed(m, bend[0]).index(bend[1])
            msg[m, bend[0]] = (body[:at] + bytes([body[at] ^ 1]) + body[at + 1:], tag)
        if cut:
            msg.update({(j, v): (b"", x[1]) for (j, v), x in msg.items() if j == m and v not in C})
        # step 2
        for j, v in [(j, v) for v, j in lam]:
            if (j, v) not in msg:
                stop.setdefault(v, "a part is missing")
                continue
            body, tag = msg[j, v]
            if "count" not in R.drop and len(body) != KEY * len(listed(j, v)):
                stop.setdefault(v, "count")
            if "mac" not in R.drop and tag != F(lam[v, j], "relay-mac", MAC, name, j, v, H("list", DIG, body)):
                stop.setdefault(v, "MAC")
            clear = xor(body, R.pad(lam[v, j], name, j, v, len(body)))
            val.update({(v, p, j): clear[KEY * i:KEY * (i + 1)] for i, p in enumerate(listed(j, v))})
            val.update({(v, p, j): R.value(lam[v, j], name, j, *p) for p in PAIRS if j not in p and v in p and derives(j, *p) == v})
        if bend and (c := max(bend[1])) in C:
            val[c, bend[1], m] = xor(val[c, bend[1], m], b"\1" + bytes(KEY))
    key = {(v, l): R.pair(name, v, l, lam[v, l], {j: val.get((v, lo(v, l), j)) for j in range(N)}) for v, l in lam if v not in stop}
    tables = guesses(R, name, spy, msg)
    tried = {(v, l): [R.pair(name, v, l, spy[v, l], {j: x.get((v, lo(v, l), j)) for j in range(N)}) for x in tables] for v, l in spy}
    ends, formed = sum(key[e] in tried.get(e, ()) for e in key if not set(e) & C), sum(not set(e) & C for e in key)
    played = m in stop and all((l, m) in tried for l in range(N) if l != m)      # m has stopped, and the attacker goes on in its place
    if played:
        key.update({(m, l): tried[l, m][0] for l in range(N) if l != m})
    # seeds, echo and store, as in the engine's set-up
    on = {v for v, _ in key}
    seeds, parts = {j: {} for j in range(N)}, {}
    for U in combinations(range(N), F_):
        a, b = maker(U)
        for x, y in ((a, b), (b, a)):
            if x in on:
                seeds[x][U] = F(key[x, y], "key", KEY, name, U)
        parts.update({(v, U): xor(seeds[a][U], F(key[a, v], "send", KEY, name, U, a, v)) for v in range(N) if a in on and v not in U and v not in (a, b)})
    U = tuple(sorted(C))
    a, b = maker(U)
    found = [F(k, "key", KEY, name, U) for e in ((a, b), (b, a)) for k in tried.get(e, ())] + [xor(x, F(k, "send", KEY, name, U, a, v)) for (v, W), x in parts.items() if W == U for k in tried.get((a, v), ())]
    seed = seeds[b if played and a == m else a].get(U) in found      # the value at its maker, or at the next holder if the attacker plays the maker
    if len(on) < N:
        stop.update({v: "a part is missing" for v in range(N) if v not in stop})
    else:
        for (v, U), x in parts.items():
            seeds[v][U] = xor(x, F(key[v, maker(U)[0]], "send", KEY, name, U, maker(U)[0], v))
        both = lambda j, l: H("both", DIG, *[H("seed", DIG, seeds[j][U], name, U) for U in sorted(seeds[j]) if l not in U])
        stop.update({j: "echo" for j in HONEST if j not in stop and any(F(key[l, j], "echo", MAC, name, l, j, both(l, j)) != F(key[j, l], "echo", MAC, name, l, j, both(j, l)) for l in range(N) if l != j)})
    return sum(j not in stop for j in HONEST), ends, int(seed), {stop[j] for j in HONEST if j in stop}, formed


pairs = [(j, l) for j in HONEST for l in HONEST if j != l]
none, off, more, every = (lambda m: set()), (lambda m: {p for p in pairs if m not in p}), (lambda m: {p for p in pairs if p[0] != m}), (lambda m: set(pairs))
one, each = (lambda m: [min(set(HONEST) - {m})]), (lambda m: [v for v in range(N) if v != m])
bad = []


def play(text, want, R, given, **move):
    stored, ends, seed, stops, formed = zip(*[run(R, m, given(m), **{k: x(m) for k, x in move.items()}) for m in HONEST])
    stops = sorted(set().union(*stops))
    ok = want(stored, ends, seed, stops)
    print(("ok   " if ok else "FAIL ") + f"{text}: {list(stored)} store, the attacker has {list(ends)} ends" + (f" of {list(formed)} that are formed" if min(formed) < 20 else "") + f" and {list(seed)} seeds" + (f"; stops at: {', '.join(stops)}" if stops else ""))
    bad.extend([] if ok else [text])


safe = lambda *at: lambda stored, ends, seed, stops: set(stored) == {0 if at else 5} and not any(ends + seed) and set(at) <= set(stops)
all_but = lambda j: tuple(int(m != j) for m in HONEST)
bent, own = (lambda m, bad=bad_: next((v, p) for v in HONEST if v != m for p in listed(m, v) if bool(set(p) & C) == bad) for bad_ in (False, True))
print(f"For m = 0 to 4: the honest holders that store, of 5, the honest ends that the attacker has, of 20, and whether it has the hidden seed, which holder {maker(tuple(sorted(C)))[0]} makes")
play("honest run, relays", safe(), Rules(), none)
play("honest run, relays and signatures", safe(), Rules(signed=True), none)
print("The attacker holds the 12 secrets between honest holders other than m")
play("  control, no relays", lambda stored, ends, seed, stops: set(stored) == {5} and set(ends) == {12} and seed == all_but(1), Rules(relays=False), off)
play("  relays", safe(), Rules(), off)
play("  relays, a ciphertext from m is replaced", safe("MAC"), Rules(), off, swap=one)
play("  relays, all ciphertexts from m are replaced", safe("MAC"), Rules(), off, swap=each)
play("  relays, a list from m is shifted at the value of an honest pair", safe("MAC"), Rules(), off, bend=bent)
play("  the same with no MAC on lists: keys differ and the echo fails", lambda *r: safe("echo")(*r) and r[3] == ["echo"], Rules(drop=("mac",)), off, bend=bent)
play("  relays, a list from m is shifted at the value of a pair with a cheater, who follows", safe("MAC"), Rules(), off, bend=own)
play("  the same with no MAC on lists", safe(), Rules(drop=("mac",)), off, bend=own)
play("  no MAC on lists, the lists from m are cut", safe("count"), Rules(drop=("mac",)), off, cut=lambda m: True)
play("  control, the same with no test of the count either", lambda stored, ends, seed, stops: min(ends) > 0 and stops == ["echo"], Rules(drop=("mac", "count")), off, cut=lambda m: True)
play("  control, the label of a value omits the pair", lambda stored, ends, seed, stops: min(ends) > 0 and set(stored) == {5}, Rules(drop=("pair",)), off)
play("  control, the label of a pad omits the direction", lambda stored, ends, seed, stops: min(ends) > 0 and set(stored) == {5}, Rules(drop=("direction",)), off)
print("It also holds the 4 secrets that honest holders sent to m")
play("  relays, nothing is changed", safe(), Rules(), more)
for text, swap, gain in (("a ciphertext from m is replaced", one, lambda stored, ends, seed, stops: set(stored) == {0} and set(ends) == {4}),
                         ("all ciphertexts from m are replaced", each, lambda stored, ends, seed, stops: set(stored) == {4} and set(ends) == {16} and all(seed))):
    play("  control, relays with no signature, " + text, gain, Rules(), more, swap=swap)
    play("  relays and signatures, the same move", safe("signature"), Rules(signed=True), more, swap=swap)
    play("  control, the signature is not tested", gain, Rules(signed=True, drop=("signature",)), more, swap=swap)
print("It holds all 20 secrets")
play("  control, relays", lambda stored, ends, seed, stops: set(ends) == {20} and all(seed), Rules(), every)
play("  control, relays and signatures, a ciphertext from m is replaced", lambda stored, ends, seed, stops: set(ends) == {16}, Rules(signed=True), every, swap=one)
raise SystemExit(1 if bad else 0)
