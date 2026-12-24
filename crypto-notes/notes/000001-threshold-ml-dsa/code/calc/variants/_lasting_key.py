"""Parts that the toys lasting_key_*.py on specs/group-key.md share: ideal commitments and proofs, polynomials, machines, blocks and outputs.

Values are linear forms modulo a small prime (_inputs_kit). A product needs one factor that is a number, which counts as known to the adversary.
The key is s1 with a second part s2, the matrix is a number a that is hashed from rho, t = a s1 + s2, w = a y1 + y2 and z = y1 + c s1.
The second part y2 + c s2 of a released response is short, so it counts as shown. A play reads only messages and the state of corrupt machines.
"""
from itertools import combinations

from _inputs_kit import *

LEN = 12      # heights in an epoch


def vec(xs): return np.array([x if isinstance(x, Lin) else Lin(x) for x in xs], object)
def same(a, b): return plain(a) == plain(b)
def number(*a): return 2 + int.from_bytes(flow(8, "number", *a), "little") % (PRIME - 40) + 30      # a challenge, off the small points
def const(x): return x.c.get(0, 0) if set(x.c) <= {0} else None
def times(a, b): return b * const(a) if const(a) is not None else a * const(b)
def faults(K): return (len(K) - 1) // 3
def quorum(K): return 2 * faults(K) + 1
def place(K, vk): return K.index(vk) + 1
def epoch(height): return height // LEN + 1
def distinct(xs): return len(set(xs)) == len(xs)


def weights(points, at=0):
    """Lagrange weights of these points for the value at a point."""
    out = {}
    for j in points:
        num = den = 1
        for l in points:
            if l != j:
                num, den = num * (at - l) % PRIME, den * (j - l) % PRIME
        out[j] = num * pow(den, -1, PRIME) % PRIME
    return out


def read(pts, at=0): return sum(pts[j] * w for j, w in weights(list(pts), at).items())
def value(coef, at): return sum(c * pow(at, k, PRIME) for k, c in enumerate(coef))
def fits(pts, d): return all(same(read(dict(list(pts.items())[:d + 1]), j), pts[j]) for j in list(pts)[d + 1:])


def decode(pts, f, need=None):
    """f + 1 points of the polynomial of degree f through need (2f + 1) of these points, or None."""
    for S in combinations(pts, f + 1):
        base = {j: pts[j] for j in S}
        if sum(j in base or same(read(base, j), v) for j, v in pts.items()) >= (need or 2 * f + 1):
            return base


def cauchy(rows, cols): return [[pow(1000 + r - c, -1, PRIME) for c in cols] for r in range(rows)]


class World(Net):
    """The net of the kit, with commitments, proofs, keys that come from values, and hashes that confirm guesses."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.chain, n.coms, n.proved, n.coins, n.formkeys, n.salted, n.bad, n.base = b"chain", {}, set(), {}, [], [], set(), None

    def on(n, rule):
        """For rules on how all machines form a string or a value, corrupt ones too."""
        n.met.add(rule)
        return rule not in n.drop

    def covered(n, post): return post["vals"], post["com"], post["proof"]      # what the signature on a post covers, beside the hash of the output
    def numbers(n, count): return vec(n.rng.integers(1, PRIME, count))
    def watch(n, form): n.forms.append(n.secret(1)[0] - form)      # the form is a value of the key

    def keyof(n, form, *label):
        """Bytes that follow from a value. The adversary knows them once it knows the value."""
        out = flow(32, "keyof", form, label)
        n.formkeys.append((form, out))
        return out

    def digest(n, forms, salt, *label):
        """A hash of short values. It shows them once the salt (a value, or None) is known."""
        n.salted.append((salt, forms))
        return H("digest", forms, salt, label)

    def commit(n, val, opening):
        com = H("com", val, opening)
        n.coms[com] = (wire(val), opening)
        return com

    def opens(n, com, val, opening): return com == H("com", val, opening)

    def prove(n, rel, statement, witness, coins=None):
        """rel(n, statement, witness) decides. Two statements on one string of coins show the witness."""
        token = H("proof", rel.__name__, statement)
        if rel(n, statement, witness):
            n.proved.add(token)
        if coins is not None and n.coins.setdefault(coins, token) != token:
            n.show(witness)
        return token

    def holds(n, rel, statement, token): return token in n.proved and token == H("proof", rel.__name__, statement)

    def seal(n, ek, coins, key):
        ct, ss = n.encaps(ek, coins)
        box = xor(key, flow(32, "pad", ss))
        n.rule((ss,), key)
        return ct + box

    def unseal(n, dk, ct):
        """A reply to a made-up ciphertext gives the decryption key away, as many such replies do for K-PKE."""
        if (flow(32, "kem", dk), ct[:32]) not in n.kem:
            n.tell(dk)
        return xor(ct[32:], flow(32, "pad", n.decaps(dk, ct[:32])))

    def left(n, form, pivots, hidden):
        r = {k: v for k, v in form.c.items() if k in hidden}
        while r and (lead := max(r)) in pivots:
            t, p = r[lead], pivots[lead]
            r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % PRIME] if v}
        return r

    def settle(n):
        """Closes the view: keys, opened commitments, keys from known values and hashes with known salts."""
        done = set()
        while True:
            known = n.close()
            for com, (val, opening) in n.coms.items():
                if opening in known and com in known and com not in done:
                    done.add(com), n.show(val)
            hidden, pivots = {v for (k, _, _), v in n.var.items() if k not in n.known} | set(n.keyvars), {}
            for form in n.forms:
                if r := n.left(form, pivots, hidden):
                    inv = pow(r[max(r)], -1, PRIME)
                    pivots[max(r)] = {k: v * inv % PRIME for k, v in r.items()}
            n.base = pivots, hidden
            more = [("key", i) for i, (x, b) in enumerate(n.formkeys) if b not in n.known and not n.left(x, *n.base)]
            more += [("salt", i) for i, (x, _) in enumerate(n.salted) if ("salt", i) not in done and (x is None or not n.left(x, *n.base))]
            for kind, i in more:
                done.add((kind, i))
                n.tell(n.formkeys[i][1]) if kind == "key" else n.show(n.salted[i][1])
            if not more and len(n.close()) == len(known) and all(c in done or o not in n.known or c not in n.known for c, (_, o) in n.coms.items()):
                return

    def knows(n, *forms):
        n.settle()
        return all(not n.left(x, *n.base) for x in forms)

    def falls(n):
        n.settle()
        return n.fixes() > 0


class Machine(Party):
    """One party: an identity key, a seed, the list of its operator, a store that outlives restarts, and memory."""

    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.sk, s.vk = net.pair("sig")
        s.seed, s.list, s.store, s.mem, s.blocks = s.fresh(), [], {}, {}, {}
        if corrupt:
            net.tell(s.sk)

    def restart(s): s.mem = {}
    def draw(s, count, *label): return s.net.stream(s.fresh(), count, *label)
    def string(s, kind, fields): return (s.net.chain, kind if s.net.on("contexts") else "", fields)
    def sign(s, kind, *fields): return s.net.show(s.net.sign(s.sk, *s.string(kind, fields)))
    def valid(s, vk, sig, kind, *fields): return s.net.valid(vk, sig, *s.string(kind, fields))

    def signers(s, K, sigs, kind, *fields):
        """The places of K with a valid signature. sigs holds pairs (key, signature). Without the rule a repeat counts again."""
        good = [vk for vk, sig in sigs if vk in K and s.valid(vk, sig, kind, *fields)]
        return list(dict.fromkeys(good)) if s.keeps("distinct") else good

    def expose(s):
        """The adversary reads this machine. Plays call it on corrupt ones before they ask what the view shows."""
        s.net.show([s.store, s.mem])

    def path(s, d):
        """The digests from d back to a block of height 0, as far as the machine holds the blocks."""
        out = []
        while d in s.blocks:
            out.append(d)
            d = s.blocks[d]["parent"]
        return out

    def name_of(s, d):
        """The name of the epoch of block d, by parent digests."""
        e = epoch(s.blocks[d]["height"])
        for x in s.path(d):
            if epoch(s.blocks[x]["height"]) != e or s.blocks[x]["height"] == 0:
                return x


def block(parent, height, names=None, record=None, messages=()):
    """names holds committee, newcomers and the hash in force, in a last block or the first one."""
    return dict(parent=parent, height=height, names=names, record=record, messages=list(messages))


def digest(b): return H("block", b)
def committee(ms): return tuple(m.vk for m in ms)


def machines(net, count, corrupt, kind=Machine, tag="m"):
    """count machines, where corrupt holds indices from 1."""
    return [kind(net, "%s%d" % (tag, j), j in corrupt) for j in range(1, count + 1)]


def follows(n, st, w):
    """The post: com holds the sum of weights times (mask plus offset), for masks under the listed commitments."""
    (com, vals), (share, opening, masks) = st, w
    return len(masks) == len(vals["coms"]) == len(vals["offsets"]) == len(vals["dealers"]) and distinct(vals["dealers"]) and n.opens(com, share, opening) and all(n.opens(c, *m) for c, m in zip(vals["coms"], masks)) and same(share, sum((m[0] + o) * x for m, o, x in zip(masks, vals["offsets"], weights(vals["dealers"]).values())))


def born(net, ms, revealed=(), number_=1, size=1):
    """An ideal past: a key and a later output on the committee of ms, with true posts. The shares at the places in revealed are shown."""
    K, s1, s2, rho = committee(ms), net.secret(size), net.stream(net.rng.bytes(32), size, "s2"), net.rng.bytes(32)
    return lay(net, ms, s1, rho, net.show(s1 * number(rho) + s2), revealed, number_) + (s1, s2)


def lay(net, ms, s1, rho, t, revealed=(), number_=1):
    """A later output of this key on the committee of ms, from one ideal dealer. It gives the output and all posts."""
    K = committee(ms)
    coef, posts, held = [s1] + [net.stream(net.rng.bytes(32), len(s1), "coef") for _ in range(quorum(K) - 1)], {}, {}
    for j, m in enumerate(ms, 1):
        share, o, o2 = value(coef, j), net.rng.bytes(32), m.fresh()
        vals = dict(dealers=[1], coms=[net.commit(share, o)], offsets=[share * 0])
        com = net.commit(share, o2)
        posts[m.vk], held[m.vk] = dict(vals=vals, com=com, proof=net.prove(follows, (com, vals), (share, o2, [(share, o)]))), (share, o2)
        if j in revealed or m.corrupt:
            net.show(share)
    out = dict(first=False, rho=rho, t=t, parties=K, digests=[H("values", posts[k]["vals"]) for k in K])
    for m in ms:
        posts[m.vk] = sealed(m, out, posts[m.vk])
        m.store.setdefault("outputs", {})[H("output", out)] = dict(out=out, number=number_, share=held[m.vk][0], opening=held[m.vk][1], post=posts[m.vk])
    return net.show(out), net.show(posts)


def sealed(m, out, post): return dict(post, sig=m.sign("own post", H("output", out), *m.net.covered(post)))
def seal_holds(s, out, vk, post): return s.valid(vk, post.get("sig"), "own post", H("output", out), *s.net.covered(post))


def post_holds(s, out, vk, post, signed=False):
    """The row "take a post" of Table C. A toy that carries posts inside signed messages leaves the signature out."""
    if signed:
        s.need(signed_post=lambda: seal_holds(s, out, vk, post))
    s.need(post_digest=lambda: vk in out["parties"] and H("values", post["vals"]) == out["digests"][out["parties"].index(vk)], post_proof=lambda: s.net.holds(follows, (post["com"], post["vals"]), post["proof"]))


def main(parts, make=World):
    """parts holds (title, table, idle, honest). It prints one line for each check, and ends with exit 1 after a failure."""
    bad = []

    def check(name, ok):
        print(("ok   " if ok else "FAIL ") + name, flush=True)
        bad.extend([] if ok else [name])
    for title, table, idle, honest in parts:
        print(title)
        controls(check, table, idle, honest, make)
    raise SystemExit(1 if bad else 0)
