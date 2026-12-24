"""Late copies and a second store in the online phases of Moulin, at the true ring (proofs/resets-moulin-majority.md, Table E).

Run:  python3 sealed_layer_phases.py   (under a minute)

The toy of sealed_layer_inputs.py signs for a linear check, with no matrix, verdict, cover or rejection. Three moves of Table E turn on these parts, and this script plays them on the phases
of six, four and three rounds of _strong_moulin.py. Real: the ML-DSA-65 key, tags, tests of fit, pads, verdicts, covers, Pick and the test of rejection. Ideal: key runs, pair keys and the batch
with the entry of the key and the deposit. Hosts make no draw, so a party takes the task of a batch once, which stands for its fresh nonce, and the period of 10 serves the judge alone.
A batch lasts 20 and an approval 30. One list stands for the two rounds of OpenLong, and mu is formed at Pick. One party is corrupt. The coordinator reads messages, public values
and the state of this party. A play on the key wins if it finds the secret s1 and signs with it, for the verifier of the package cryptography, a message that nobody approved.
It also has to keep to the count of Corollary D in true time.
"""
import copy
import itertools
import os
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import _strong_moulin as base
from _moulin_sketch_rounds import einv
from _strong_moulin import *
from _two_nonces_parties import Key, centre, expand_a

PERIOD, LIFE, WORD, KEYS = 10, 20, 30, (KEY, Key(2))
MINE = ("expiry at a request", "expiry in a phase", "public key kept")      # the rules that a play may drop; all other tests stay, and the last check does not count them
POINTS = [pow(1753, 2 * k + 1, Q) for k in range(256)]
FORTH = np.array([[pow(x, j, Q) for j in range(256)] for x in POINTS], np.int64)
BACK = np.array([[pow(x, -j, Q) * pow(256, -1, Q) % Q for x in POINTS] for j in range(256)], np.int64)
ntt = lambda x: np.asarray(x).reshape(-1, 256) % Q @ FORTH.T % Q
intt = lambda x: (x @ BACK.T % Q).ravel()
total = lambda got, part, m: sum(g[part] for g in got.values()) % m


class Timed(Host):
    """A host with a clock. Batches and approvals have deadlines, and a batch keeps the record that Admit tested."""

    def start(s, older=None):
        super().start(older)
        s.until = {}

    def keeps(s, rule): return super().keeps(rule) if rule in MINE else not s.corrupt

    def twin(s):
        t = copy.copy(s)
        t.disk, t.batches, t.phases, t.approvals, t.until, t.log, t.later = copy.deepcopy((s.disk, s.batches, s.phases, s.approvals, s.until, s.log, s.later))
        return t

    def act(s, f, B, m, rule, msg):
        s.held(B)
        if s.net.now > B["until"] and s.keeps(rule):
            s.batches, s.phases = {k: v for k, v in s.batches.items() if v is not B}, {k: R for k, R in s.phases.items() if R["B"] is not B}
            raise Refused(rule)
        s.need(the_approval_stands=s.j not in B["W"] or m[0] == 255 or s.net.now <= s.until.get(m, -1))      # the string of a key file goes by the mark
        if not s.corrupt:
            s.net.steps.append(dict(who=s.j, at=s.net.now, id=len(s.net.steps), up=B["line"], bid=B["bid"]))
            B["line"] = len(s.net.steps) - 1
        hand, s.disk = s.disk, B["rec"]      # share and pairwise keys come from the record, and the public key from the record or from the store at hand
        base.KEY = KEYS[(B["rec"] if s.keeps("public key kept") else hand)["key"]]
        try:
            return f(s, **msg)
        finally:
            s.disk, base.KEY = hand, KEY

    @step("m", "W?")
    def approve(s, **msg):
        out = Host.approve(s, **msg)
        if out:
            s.until[msg["m"]] = s.net.now + WORD
        return out

    @step("bid", "name", "version", "S", "W", "n")
    def task(s, **msg):
        s.held((s.j, msg["bid"]) not in s.net.taken)
        s.net.taken.add((s.j, msg["bid"]))
        out = Host.task(s, **msg)
        if out:
            s.batches[msg["bid"]].update(until=s.net.now + LIFE, rec=copy.deepcopy(s.disk), line=None, bid=msg["bid"])
        return out

    @step("bid", "I", "m", "kind")
    def request(s, **msg): return s.act(Host.request, s.batches.get(msg["bid"]), msg["m"], "expiry at a request", msg)

    @step("th", "xs", "tags")
    def six(s, **msg): return s.act(Host.six, *map(s.phases.get(msg["th"], {}).get, "Bm"), "expiry in a phase", msg)

    @step("th", "x", "y?")
    def short(s, **msg): return s.act(Host.short, *map(s.phases.get(msg["th"], {}).get, "Bm"), "expiry in a phase", msg)


class Clocked(World):
    def __init__(W, seed=0, drop=()):
        super().__init__(seed, drop)
        W.now, W.steps, W.taken = 0, [], set()

    def committee(W, *a):
        K = super().committee(*a)
        return K | dict(p={j: Timed(W, j, j in K["bad"]) for j in K["p"]})

    def store(W, K, key=0):
        base.KEY = KEYS[key]
        super().store(K)
        base.KEY = KEY
        [p.disk.update(key=key) for p in K["p"].values()]
        return K

    def clocked(W, K):
        """The premise of Corollary D: f + e < T in each interval of a period and a lifetime, for e parties with two steps on one batch that lie on no line."""
        def above(a, b):
            while b is not None and b != a:
                b = W.steps[b]["up"]
            return b == a
        pairs = [(x["who"], x["at"], y["at"]) for x, y in itertools.combinations(W.steps, 2) if (x["who"], x["bid"]) == (y["who"], y["bid"]) and not above(x["id"], y["id"])]
        return all(K["desc"]["f"] + len({w for w, a, b in pairs if t <= a and b <= t + PERIOD + LIFE}) < K["desc"]["T"] for _, t, _ in pairs)

    def wins(W, K, s1):
        if s1 is None or not np.array_equal(s1 % Q, KEY.s[:1280] % Q) or not W.clocked(K):
            return False
        m = b"\0\3ctxa message that nobody approved"
        for _ in range(100):
            y = W.rng.integers(1 - 2**19, 2**19, 1280)
            w1 = decompose(KEY.A.times(y))[0]
            ct = hashlib.shake_256(KEY.mu(m) + (w1[0::2] | w1[1::2] << 4).astype(np.uint8).tobytes()).digest(48)
            c = sample_in_ball(ct)
            sig = KEY.encode((y + times(c, s1)) % Q, w1, ct, c)
            if sig and KEY.verifies(m, sig):
                return True
        return False


def over(x, c):
    """x divided by the polynomial c, if the result is as short as a key."""
    d = ntt(c)[0]
    s = centre(intt(ntt(x) * np.array([pow(int(t), -1, Q) for t in d]) % Q), Q) if d.all() else None
    return s if s is not None and np.abs(s).max() <= 4 else None


def solve(M, d):
    """The vector y with M y = d, for a matrix of six rows and five columns of polynomials, or None."""
    M, d, out = ntt(M).reshape(6, 5, 256), ntt(d), np.zeros((5, 256), np.int64)
    for k in range(256):
        rows = [[int(t) for t in M[r, :, k]] + [int(d[r, k])] for r in range(6)]
        for i in range(5):
            j = next(j for j in range(i, 6) if rows[j][i])
            rows[i], rows[j] = rows[j], rows[i]
            rows[i] = [t * pow(rows[i][i], -1, Q) % Q for t in rows[i]]
            rows = [r if j == i else [(t - r[i] * u) % Q for t, u in zip(r, rows[i])] for j, r in enumerate(rows)]
        if rows[5][5]:
            return None
        out[:, k] = [r[5] for r in rows[:5]]
    return intt(out)


def start(W, form, T, bad, version):
    K = W.key(form, T, 3, 1, (bad,), "")
    signers = K["desc"]["lines"][:T]
    return K, W.message(K, {j: signers for j in signers}), W.batch(K, version, (1, 2, 3), signers)


def ask(hosts, B, I, m, kind): return H(B["th"], I, m, kind), {j: p.request(bid=B["bid"], I=I, m=m, kind=kind) for j, p in hosts.items()}
def twins(hosts): return {j: p.twin() for j, p in hosts.items()}


def rounds(hosts, th, got, before=lambda r, got: None):
    """The replies of six rounds. It gives the lists by round and the last messages, or None for these once a party has stopped."""
    lists = {}
    for r in range(1, 5):
        if None in got.values():
            return lists, None
        before(r, got)
        lists[r] = {j: x["x"] for j, x in got.items()}
        got = {j: p.six(th=th, xs=lists[r], tags={l: x["tags"][j] for l, x in got.items() if l != j}) for j, p in hosts.items()}
    return lists, None if None in got.values() else got


def responses(B, m, I, lists, got):
    """Challenge and response of each attempt that was answered."""
    c = picks(m, B["e"].wpub, I, at({j: lists[2][j] for j in (2, 3)}, 0, Q))
    return {a: (c[a][3], at({j: got[j]["z"][a] for j in (2, 3)}, 0, Q)) for a in got[2]["z"]}


def request(W):
    """Six rounds, 3 of 3. Copies of a ready batch wake after 100 and take its attempts again, on the string of the key file, which needs no word."""
    K, m, B = start(W, "major", 3, 1, "plain")
    I, other = tuple(B["free"]), file_of(K["desc"], K["name"])
    late, found = twins(K["p"]), []
    for hosts, x in ((K["p"], m), (late, other)):
        lists, got = rounds(hosts, *ask(hosts, B, I, x, 6))
        if not got:
            return False
        found.append(responses(B, x, I, lists, got))
        W.now += 100
    return any(W.wins(K, over(z - found[1][a][1], c - found[1][a][0])) for a, (c, z) in found[0].items() if a in found[1])


def four(W, T):
    """Helped Moulin at T of 3, beside a corrupt signer, on the string of the key file. One copy of each honest signer wakes after 100 and gets a false w, with the sums of both checks
    from the phase that signed."""
    K, _, B = start(W, "helped", T, 2, "helped")
    hosts, own, m = {j: K["p"][j] for j in B["W"]}, B["e"].own, file_of(K["desc"], K["name"])

    def rest(hosts, th, a, w, told=None):
        c = picks(m, B["e"].wpub, (a,), w)
        got = {j: p.short(th=th, x=w) for j, p in hosts.items()} if c else {0: None}
        if None in got.values():
            return None
        v, ow = total(got, "x", P), told[0] if told else (total(got, "y", Q) + own["DwA"][[a]]) % Q
        got = {j: p.short(th=th, x=v, y=ow) for j, p in hosts.items()}
        o = told[1] if told else (total(got, "x", P) + mac(own, np.zeros(4, np.int64), a, c[a], v[0])) % P
        got = {j: p.short(th=th, x=o, y=(total(got, "y", Q) + own["aphi"][[a]]) % Q) for j, p in hosts.items()}
        return c[a], (total(got, "z", P)[0] + own["covphi"][a].ravel()) % P % Q, (ow, o)

    for a in B["free"]:
        th, got = ask(hosts, B, (a,), m, 4)
        late, w = twins(hosts), total(got, "x", Q)
        one = rest(hosts, th, a, w)
        if one and W.assemble(B, m, a, one[0], one[1]):
            W.now += 100
            two = rest(late, th, a, (w + (Q // 3) * unit(0, 1536)) % Q, one[2])
            return bool(two) and W.wins(K, over(one[1] - two[1], one[0][3] - two[0][3]))


def three(W, good=None, word=True):
    """Three rounds, 3 of 3. Copies of the honest signers wake 100 apart. Two wakings show, in the verdict of the cheater, the value of the key of the check on one change of w.
    Later ones pass a multiple of this change, until the test accepts. With word, the applications approve the message again at each copy that wakes.
    A good party is not copied, and its messages of the phase that signed stand in."""
    K, m, B = start(W, "major", 3, 1, "three")

    def rest(hosts, th, a, x, whole=True, old=({}, {})):
        c = picks(m, B["e"].wpub, (a,), x)
        two = {j: p.short(th=th, x=x) for j, p in hosts.items()} | old[0] if c else {0: None}
        if None in two.values():
            return None
        v, y = total(two, "x", P), total(two, "y", Q)
        if not whole:
            return (y[0, 0] + hosts[1].phases[th]["kept"][0]) % Q
        last = {j: p.short(th=th, x=v, y=y) for j, p in hosts.items()} | old[1]
        return c[a], total(last, "z", P)[0] % Q, (two, last)

    for a in B["free"]:
        th, got = ask(K["p"], B, (a,), m, 3)
        frozen, x = twins({j: p for j, p in K["p"].items() if j != good}), total(got, "x", Q)
        one = rest(K["p"], th, a, x)
        if one and W.assemble(B, m, a, one[0], one[1]):
            break
    else:
        return False
    old = [{j: t for j, t in r.items() if j == good} for r in one[2]]
    move = lambda k, chi: (x + np.r_[k * (Q // 3) * unit(0, 1536), chi]) % Q
    shown = []

    def wake():
        W.now += 100
        hosts = twins(frozen)
        [p.approve(m=m, W=B["W"]) for p in hosts.values() if word]
        return hosts
    for chi in (0 * unit(0, 16), unit(0, 16)):
        shown.append(rest(wake(), th, a, move(1, chi), False, old))
        if shown[-1] is None:
            return False
    fit = -emul(shown[0], einv((shown[1] - shown[0]) % Q, Q), Q) % Q
    for k in range(1, 9):
        two = rest(wake(), th, a, move(k, k * fit), True, old)
        s1 = over(one[1] - two[1], one[0][3] - two[0][3]) if two else None
        if s1 is not None:
            wakings.append(k + 2)
            return W.wins(K, s1)
    return False


def second(W, when):
    """Six rounds, 3 of 3, no copy. Processes on the stores from before the key took a second key on the description, on a second word of the operators. Party 3 holds its store of this key
    for one step of a phase: the reply to round 1, where it forms its share of w, or the reply on w, where it forms the challenge. The cheater puts its share of w on the line through the other two."""
    K = W.key("major", 3, 3, 1, (1,), "")
    again = K | dict(p={j: Timed(W, j, j in K["bad"]) for j in K["p"]})
    if not all([p.approve_make(desc=K["desc"]) for p in again["p"].values()]):
        return None
    hosts, first, other = K["p"], K["p"][3].disk, W.store(again, 1)["p"][3].disk
    m, B = W.message(K, {j: (1, 2, 3) for j in hosts}), W.batch(K, "plain", (1, 2, 3))
    I, mine = tuple(B["free"]), hosts[1].batches[B["bid"]]
    th, got = ask(hosts, B, I, m, 6)

    def before(r, got):
        hosts[3].disk = other if r == when else first
        if r == 2:
            got[1] = hosts[1].echo(hosts[1].phases[th], (2 * got[2]["x"] - got[3]["x"]) % Q)
    return K, m, B, I, mine, *rounds(hosts, th, got, before)


def matrices(W, when=1):
    """Shares of w under two matrices give the mask of the nonce, and an accepted attempt then gives the key."""
    K, m, B, I, mine, lists, got = second(W, when)
    for a, (c, z) in responses(B, m, I, lists, got).items() if got else ():
        one, two = (2 * KEYS[0].image(mine["hat"][a]) - lists[2][2][a]) % Q, (3 * KEYS[1].image(mine["hat"][a]) - lists[2][3][a]) * pow(2, -1, Q) % Q
        hat = solve(expand_a(KEYS[0].pk[:32]) - expand_a(KEYS[1].pk[:32]), one - two)
        if hat is not None:
            return W.wins(K, over(z - hat, c))
    return False


def challenges(W):
    """The two honest shares of v answer two challenges. Beside the shares of the cheater each gives the true v, under one mask. The judge reads the batch, and asks that no response left."""
    K, m, B, I, mine, lists, got = second(W, 2)
    w, seen_by = at({j: lists[2][j] for j in (2, 3)}, 0, Q), {}
    for j, key in ((2, 0), (3, 1)):
        base.KEY = KEYS[key]
        seen_by[j] = picks(m, B["e"].wpub, I, w)
        base.KEY = KEY
    form = lambda V, c: np.array([int(big(V) @ big(weights(c))) % P])
    told = {j: {a: at({1: form(mine["V"][a], c), j: lists[3][j][i:i + 1]}, 0, P) for i, (a, c) in enumerate(x.items())} for j, x in seen_by.items()}
    true = lambda a, c: at({j: form(B["e"].part[j]["V"][a], c) for j in (2, 3)}, 0, P)
    return any(seen_by[2][a][2] != seen_by[3][a][2] and all(told[j][a] == true(a, seen_by[j][a]) for j in (2, 3)) for a in seen_by[2].keys() & seen_by[3].keys()) and not got


def honest(form, T, version, kind):
    def run(W):
        K, m, B = start(W, form, T, 0, version)
        W.now += LIFE
        sig = W.sign(B, m, kind)
        return bool(sig) and KEY.verifies(m, sig) and not W.refused
    return run


wakings, bad = [], []
check = lambda text, ok: (print(("ok   " if ok else "FAIL ") + text, flush=True), bad.extend([] if ok else [text]))
on = lambda f, count, **k: [lambda W: f(W, **k)] * count
table = [("expiry at a request, expiry in a phase", "expiry at a request and in a phase: the key, from one waking in six rounds", on(request, 3)),
         ("expiry in a phase", "expiry in a phase of four rounds, at 2 of 3 and 3 of 3: the key, from one waking", on(four, 2, T=2) + on(four, 1, T=3)),
         ("expiry in a phase", "expiry in a phase of three rounds: the key, from three wakings or more, each with a new approval", on(three, 3)),
         ("public key kept", "the public key is kept: the key, with no copy, from shares of w under two matrices", on(matrices, 3)),
         ("public key kept", "the same at the challenge alone: v on two challenges under one mask, before the tags of round 4 stop the phase", on(challenges, 3))]
idle = [("expiry at a request", "expiry at a request alone", on(request, 1)),
        ("expiry in a phase", "expiry in a phase of three rounds, beside one honest signer that is not copied", on(three, 1, good=3)),
        ("expiry in a phase", "expiry in a phase of three rounds, if the approval has ended", on(three, 1, word=False))]
controls(check, table, idle, [honest("major", 3, "plain", 6), honest("major", 3, "three", 3), honest("helped", 2, "helped", 4)], Clocked)
print("     wakings in the plays of three rounds: %s" % ", ".join(map(str, wakings)))
sys.exit(bool(bad))
