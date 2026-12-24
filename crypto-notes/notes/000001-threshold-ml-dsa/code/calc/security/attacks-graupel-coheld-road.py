"""Co-held Graupel has no resharing (ideas/test-hidden/graupel-spare.md). An audit opens a seed, so each gap in what a holder tests gives the key.

Run: python3 attacks-graupel-coheld-road.py   (seconds)
No protocol is written for this step. The model fixes the plain idea, from 3 of 5 to 3 of 5, on the parts of s1 alone.
Each old seed fixes a pad key for each new set. Its runner sends the key to each new holder under ML-KEM-1024, in an item
that hashes the encapsulation key and the pad key. A new seed hashes its pad keys. An old piece sends its part less the
expansions of its pad keys, in the round of its items, and a new piece sends these expansions less its part. A holder that is
shown a signed claim (ML-DSA-65) on a message, or on 40 weighted values that test the new file, and forms another one opens
its seed or its pad keys. A receiver whose pad key misses its hash opens the seed of its ML-KEM key, or its coins in a variant
where it encapsulates. A judge gets such openings from their sender on an authentic link. The run's name hashes the ML-KEM keys
by sender and stands for a signature on them. At load a party tests the hashes of its own seeds and the keys for messages. Old parties 1 and 3 and
new parties 129 and 131 are corrupt, so one old and one new seed are hidden. Each play runs without one test, and its control
with it. No run holds all tests, and the list need not be complete.
"""
import itertools
import runpy

from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PrivateKey
from cryptography.hazmat.primitives.asymmetric.mlkem import MLKEM1024PrivateKey

from _graupel import *
from _graupel_ring import CODE

KEM = runpy.run_path(str(CODE / "graupel/keygen/reference/mlkem.py"))
secret, fresh = draw_secrets(seed("road", 64), Ring(1)), Source("road")
OLD, NEW, S, S2 = [(1, 2), (3, 4), (3, 5), (4, 5)], [(129, 130), (131, 132), (131, 133), (132, 133)], (1, 3, 4), (129, 131, 132)
HIDDEN, HIDDEN2, PARTIES2 = (4, 5), (132, 133), range(129, 134)


def flat(x):
    if isinstance(x, (tuple, list)):
        return hashes.enc_args([flat(y) for y in x])
    return x.astype("<i8").tobytes() if isinstance(x, np.ndarray) else x


digest = lambda label, *x: Hash(label, *map(flat, x))
short = lambda label, *x: G(label, *map(flat, x)).read(48)
part = lambda run, B, k: uniform(G("piece", run, flat(B), k, "s1"), q, 1280)
expand = lambda t: uniform(G("pad", t), q, 1280)
runner = lambda B, signers: min((i for i in B if i in signers), default=None)
kem = lambda s: MLKEM1024PrivateKey.from_seed_bytes(s)
public = lambda k: k.public_key().public_bytes_raw()
signer = lambda: MLDSA65PrivateKey.from_seed_bytes(fresh(32))
holds = lambda key, m, sig: stock_accepts(public(key), m, sig)
forged = lambda s1: forges(secret["pk"], centred(s1, q).reshape(5, 256))


def encapsulate(ek, m):
    """Encaps_internal of FIPS 203, so that coins can be opened."""
    p, ntt, times = 3329, KEM["ntt"], KEM["multiply"]
    bits = lambda data, d: [int.from_bytes(data, "little") >> d * i & (1 << d) - 1 for i in range(256)]
    squeeze = lambda f, d: sum((((v << d) + p // 2) // p % (1 << d)) << d * i for i, v in enumerate(f)).to_bytes(32 * d, "little")

    def back(f):
        f, i, n = list(f), 127, 2
        while n <= 128:
            for start in range(0, 256, 2 * n):
                z, i = pow(17, KEM["REV"][i], p), i - 1
                for j in range(start, start + n):
                    f[j], f[j + n] = (f[j] + f[j + n]) % p, z * (f[j + n] - f[j]) % p
            n *= 2
        return np.array(f) * 3303 % p

    g = hashlib.sha3_512(m + hashlib.sha3_256(ek).digest()).digest()
    noise = [np.array(KEM["sample_cbd"](g[32:], n)) for n in range(9)]
    y = [ntt(e.tolist()) for e in noise[:4]]
    inner = lambda row: back(np.sum([times(a, b) for a, b in zip(row, y)], axis=0) % p)
    u = [inner([KEM["sample_ntt"](ek[1536:] + bytes([i, j])) for j in range(4)]) + noise[4 + i] for i in range(4)]
    v = inner([bits(ek[384 * i:384 * i + 384], 12) for i in range(4)]) + noise[8] + 1665 * np.array(bits(m, 1))
    return g[:32], b"".join(squeeze((x % p).tolist(), 11) for x in u) + squeeze((v % p).tolist(), 5)


class Run:
    """An honest run. fit says whether old runners test the new family against its threshold before they send."""

    def __init__(w, family=NEW, fit=False):
        w.family, w.rn, w.k = family, fresh(64), {B: fresh(48) for B in OLD}
        w.corr = (secret["s"][:5].ravel() - sum(part(w.rn, B, k) for B, k in w.k.items())) % q
        w.sig = {i: signer() for i in (1, 2, 3, 4, 5, *PARTIES2)}
        w.kid = digest("key", w.rn, OLD, w.corr, [short("seed-hash", w.rn, B, k) for B, k in w.k.items()], [public(w.sig[i]) for i in range(1, 6)])
        w.kem = {(h, s): fresh(64) for h in PARTIES2 for s in S}
        w.rn2 = digest("run", w.kid, family, S, S2, [public(w.sig[i]) for i in PARTIES2], [public(kem(x)) for x in w.kem.values()])
        if fit and not all(any(set(B) <= set(X) for B in family) for X in itertools.combinations(PARTIES2, 3)):
            raise Refuse("the family does not fit")
        w.t = {(B, B2): short("piece", w.rn, B, w.k[B], "reshare", w.rn2, B2) for B in OLD for B2 in family}
        w.items = {(B, B2, h): w.item(runner(B, S), B, B2, h, public(kem(w.kem[h, runner(B, S)])), w.t[B, B2]) for B, B2 in w.t for h in B2}
        assert all(w.read(runner(B, S), B, B2, h, x, w.kem[h, runner(B, S)]) == w.t[B, B2] for (B, B2, h), x in w.items.items())
        w.old = {B: (part(w.rn, B, w.k[B]) - sum(expand(w.t[B, B2]) for B2 in family)) % q for B in OLD}
        w.k2 = {B2: short("new-seed", w.rn2, B2, [w.t[B, B2] for B in OLD]) for B2 in family}
        w.new = {B2: (sum(expand(w.t[B, B2]) for B in OLD) - part(w.rn2, B2, w.k2[B2])) % q for B2 in family}
        w.corr2 = (w.corr + sum(w.old.values()) + sum(w.new.values())) % q
        w.hashes, w.keys = {B: short("seed-hash", w.rn2, B, k) for B, k in w.k2.items()}, {i: w.sig[i] for i in PARTIES2}

    def item(w, sender, B, B2, h, ek, t):
        shared, capsule = encapsulate(ek, fresh(32))
        return digest("ek", ek), capsule, xor(t, short("carry", w.rn2, sender, h, B, B2, shared)), short("pad-hash", w.rn2, B, B2, t)

    def read(w, sender, B, B2, h, item, s):
        return xor(item[2], short("carry", w.rn2, sender, h, B, B2, kem(s).decapsulate(item[1])))

    def name(w, listed, keys):
        return digest("key", w.rn2, w.family, w.corr2, list(listed.values()), [public(k) for k in keys.values()])

    def values(w, kid, B, k):
        weights = np.frombuffer(G("weights", kid).read(40 * 1280), dtype=np.uint8).reshape(40, 1280).astype(np.int64) - 128
        return weights @ part(w.rn2, B, k) + uniform(G("piece", w.rn2, flat(B), k, "blind", kid), 2**55, 40)

    # What the corrupt parties form from their own seeds and keys, the public messages and one opened value.
    def from_old(w, k):
        return w.corr + sum(part(w.rn, B, w.k[B]) for B in OLD if B != HIDDEN) + part(w.rn, HIDDEN, k)

    def from_pad(w, t):
        known = sum(expand(w.t[HIDDEN, B]) for B in w.family if B != HIDDEN2)
        return w.corr + sum(part(w.rn, B, w.k[B]) for B in OLD if B != HIDDEN) + w.old[HIDDEN] + known + expand(t)

    def from_new(w, k):
        return w.corr2 + sum(part(w.rn2, B, w.k2[B]) for B in w.family if B != HIDDEN2) + part(w.rn2, HIDDEN2, k)


w = Run()
assert forged(w.from_new(w.k2[HIDDEN2]))
both = (("play", False), ("control", True))


def audit(kind, who, B, signers, claimed, true, opened, rule):
    """A holder tests the signature and, under the rule, that the signer runs the set. It opens if the claim is false."""
    m = digest(kind, w.rn2, who, B, claimed)
    if holds(w.sig[who], m, w.sig[who].sign(m)) and not (rule and runner(B, signers) != who) and claimed != true:
        return opened


print("1. A holder answers a signed statement by a party that does not run the set.")
kid2 = w.name(w.hashes, w.keys)
for kind, rule in both:
    for text, who, B, signers, true, opened, use in (
            ("an old piece", 1, HIDDEN, S, w.old[HIDDEN], w.k[HIDDEN], w.from_old),
            ("a new piece", 129, HIDDEN2, S2, w.new[HIDDEN2], w.t[HIDDEN, HIDDEN2], w.from_pad),
            ("the 40 values", 129, HIDDEN2, S2, w.values(kid2, HIDDEN2, w.k2[HIDDEN2]), w.k2[HIDDEN2], w.from_new)):
        got = audit(text, who, B, signers, fresh(64), digest("message", true), opened, rule)
        report(kind, f"party {who} signs {text} of the hidden set, {'with' if rule else 'without'} the test; a forgery", got and forged(use(got)))

print("2. The new family is tested against its threshold only after pad keys and messages have left.")
for kind, fit in both:
    try:
        small = Run([(129, 131)], fit)
        got = forged(small.corr2 + part(small.rn2, (129, 131), small.k2[129, 131]))
    except Refuse:
        got = False
    report(kind, f"the request names one set of two corrupt parties, {'tested first' if fit else 'not tested first'}; a forgery", got)

print("3. A list hashes an encapsulation key or a capsule that its receiver never signed for this sender.")


def receive(sender, B, item, by_hash, test):
    """Party 132 takes its key by the listed hash or by the sender, and opens the seed of this key if the pad key misses its hash."""
    own = {s: digest("ek", public(kem(w.kem[132, s]))) for s in S}
    if test and item[0] != own[sender]:
        return None
    s = w.kem[132, next(s for s in S if own[s] == item[0]) if by_hash else sender]
    return s if short("pad-hash", w.rn2, B, HIDDEN2, w.read(sender, B, HIDDEN2, 132, item, s)) != item[3] else None


def judge_item(sender, B, item, sig, opened, test):
    """On a signed item for 132 and the opened seed of a key. Under the rule it first compares the listed key with the one of 132 for this sender."""
    if holds(w.sig[sender], digest("item", w.rn2, sender, B, item), sig):
        if test and item[0] != digest("ek", public(kem(w.kem[132, sender]))):
            return sender
        true = digest("ek", public(kem(opened))) == item[0]
        return sender if true and short("pad-hash", w.rn2, B, HIDDEN2, w.read(sender, B, HIDDEN2, 132, item, opened)) != item[3] else 132


def judge_capsule(ek, listed, sig, coins, signed, test):
    """Where 132 encapsulates, on the capsule that runner 1 lists and the opened coins. Under the rule 132 has signed this capsule."""
    if holds(w.sig[1], digest("listed", w.rn2, 1, listed), sig):
        if test and not holds(w.sig[132], digest("capsule", w.rn2, 132, 1, listed), signed):
            return 1
        return 132 if encapsulate(ek, coins)[1] != listed else None


true = w.items[HIDDEN, HIDDEN2, 132]
for kind, test in both:
    s = receive(1, (1, 2), (*true[:2], fresh(48), fresh(48)), True, test)
    report(kind, "runner 1 lists the key that 132 made for runner 4, and 132 finds its key by the hash; a forgery",
           s and forged(w.from_pad(w.read(4, HIDDEN, HIDDEN2, 132, true, s))))
    item = w.item(1, (1, 2), HIDDEN2, 132, public(kem(fresh(64))), w.t[(1, 2), HIDDEN2])
    who = judge_item(1, (1, 2), item, w.sig[1].sign(digest("item", w.rn2, 1, (1, 2), item)), receive(1, (1, 2), item, False, False), test)
    report(kind, f"runner 1 lists a key of its own, and 132 opens its true seed; the judge names {who}; it names honest 132", who == 132)
    ek, coins = public(kem(fresh(64))), fresh(32)
    made, other = encapsulate(ek, coins)[1], encapsulate(ek, fresh(32))[1]
    who = judge_capsule(ek, other, w.sig[1].sign(digest("listed", w.rn2, 1, other)), coins, w.sig[132].sign(digest("capsule", w.rn2, 132, 1, made)), test)
    report(kind, f"runner 1 lists a capsule of its own, and 132 opens its true coins; the judge names {who}; it names honest 132", who == 132)

print("4. An old key for messages outlives the old seeds. Host 4 has erased and falls, and holder 5 has not yet seen the key file.")
for kind, erased in both:
    halves = fresh(99)
    m = digest("statement", w.kid, S, 4, digest("digests", halves), HIDDEN, claim := fresh(64))
    sig = (signer() if erased else w.sig[4]).sign(m)
    opens = holds(w.sig[4], m, sig) and runner(HIDDEN, S) == 4 and claim != digest("piece", w.rn, HIDDEN, w.k[HIDDEN], halves)
    report(kind, f"the key is {'erased with the seeds' if erased else 'kept'}; a false statement opens the old seed; a forgery", opens and forged(w.from_old(w.k[HIDDEN])))

print("5. A signer gives two values where one is due. Runner 3 hands 132 and 133 two pad keys for the hidden new set, each with its hash.")
took = {132: {B: w.t[B, HIDDEN2] for B in OLD}}
took[133] = {**took[132], (3, 4): fresh(48)}
message = lambda t: digest("message", (sum(map(expand, t.values())) - part(w.rn2, HIDDEN2, short("new-seed", w.rn2, HIDDEN2, list(t.values())))) % q)
lists = lambda t: digest("lists", [short("pad-hash", w.rn2, B, HIDDEN2, x) for B, x in t.items()])
for kind, bound in both:
    statement = lambda t: digest("new piece", w.rn2, 132, HIDDEN2, message(took[132]), lists(t) if bound else b"")
    opens = holds(w.sig[132], statement(took[133]), w.sig[132].sign(statement(took[132]))) and message(took[133]) != message(took[132])
    report(kind, f"the true statement of runner 132 {'names the hashes of the pad keys that it took' if bound else 'names no such hashes'}; holder 133 opens its pad keys; a forgery",
           opens and forged(w.from_pad(took[133][HIDDEN])))

print("6. A party acts on a file before the file has passed its tests at load.")


def judge_values(listed, keys, values, sig, k):
    """On a file, the signed values of runner 132 and an opened seed."""
    kid = w.name(listed, keys)
    if holds(keys[132], digest("values", kid, HIDDEN2, 132, values), sig) and short("seed-hash", w.rn2, HIDDEN2, k) == listed[HIDDEN2]:
        return 132 if (w.values(kid, HIDDEN2, k) != values).any() else None


for kind, load in both:
    k = fresh(48)
    moved = {**w.hashes, HIDDEN2: short("seed-hash", w.rn2, HIDDEN2, k)}
    values = w.values(w.name(moved, w.keys), HIDDEN2, w.k2[HIDDEN2])
    signs = not (load and moved[HIDDEN2] != short("seed-hash", w.rn2, HIDDEN2, w.k2[HIDDEN2]))
    values = values if signs else w.values(kid2, HIDDEN2, w.k2[HIDDEN2])  # else its statement on the true file is shown
    sig = w.sig[132].sign(digest("values", w.name(moved, w.keys) if signs else kid2, HIDDEN2, 132, values))
    report(kind, "the file lists the hash of another seed, and a judge with this file names honest runner 132", judge_values(moved, w.keys, values, sig, k) == 132)
    keys2 = {**w.keys, 132: signer()}
    kid, claim = w.name(w.hashes, keys2), fresh(64)
    m = digest("values", kid, HIDDEN2, 132, claim)
    acts = not (load and public(keys2[132]) != public(w.sig[132])) and holds(keys2[132], m, keys2[132].sign(m))
    report(kind, "the file lists another key for runner 132; holder 133 opens the new seed; a forgery",
           acts and claim != digest("message", w.values(kid, HIDDEN2, w.k2[HIDDEN2])) and forged(w.from_new(w.k2[HIDDEN2])))
values = w.values(kid2, HIDDEN2, w.k2[HIDDEN2])
report("control", "on the true file the judge names 132", judge_values(w.hashes, w.keys, values, w.sig[132].sign(digest("values", kid2, HIDDEN2, 132, values)), w.k2[HIDDEN2]))
