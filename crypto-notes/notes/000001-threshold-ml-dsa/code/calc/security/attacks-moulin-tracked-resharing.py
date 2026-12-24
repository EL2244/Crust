"""A flawed resharing for tracked Moulin: the wrap by a blind dealer and modulo 3, the split run with its two cures, a move that nobody approved, records that outlive a refresh, and a store.

Run: python3 attacks-moulin-tracked-resharing.py   (about a minute)

A run follows section 1 of proofs/key-leaks.md, on all of s1 but in the first play. Real: lines, pads, words, the faulty and the affine receiving step, approvals, consents under ML-DSA-65 host keys, records and offsets.
X25519 under keys from the seeds stands in for the pair seeds. Ideal: the linear check, which shows its verdict alone, and views, which are one hash of all that was sent.
"The key" means a signature on a message that nobody approved, for the stock verifier.
"""
import hashlib
import multiprocessing

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa, x25519

from _mldsa65 import *

P = 240 * Q * 2**13 + 1
H = lambda *x, n=48: shake256(b"".join(b"%d:%s" % (len(v), v) for v in (v if isinstance(v, bytes) else v.tobytes() if isinstance(v, np.ndarray) else repr(v).encode() for v in x)), n)
values = lambda n, *x: (np.frombuffer(H(*x, n=8 * n), "<u8") % Q).astype(np.int64)
at_zero = lambda points: sum(w * v % Q for w, v in zip(lagrange(list(points), 0), points.values())) % Q


class Host:
    """A machine with its host key, its old share and the approvals of its application."""

    def __init__(h, name, rng, share=None):
        h.name, h.share, h.approved, h.records, h.disk, h.runs = name, share, [], [], [share], []
        h.key = mldsa.MLDSA65PrivateKey.from_seed_bytes(rng.bytes(32))
        h.public = h.key.public_key()


def valid(host, sig, *text):
    try:
        host.public.verify(sig, H(*text))
        return True
    except (InvalidSignature, TypeError):
        return False


class Plan:
    """What an approval names: dealers with the index of their old share, receivers with their new index, all host keys, and the new threshold."""

    def __init__(p, dealers, receivers, T, size=L * N):
        p.dealers, p.receivers, p.T, p.size = dealers, receivers, T, size
        p.hosts = list(dealers) + [h for h in receivers if h not in dealers]
        p.text = ([(h.name, i) for h, i in dealers.items()], [(h.name, i) for h, i in receivers.items()], [H(h.public.public_bytes_raw()) for h in p.hosts], T)


def from_seed(plan, seed, host):
    """All that a seed gives: the key for pair seeds, and for a dealer its line with one more coordinate, which blinds the late test."""
    line = [values(plan.size + 1, "line", seed, k) for k in range(plan.T)] if host in plan.dealers else None
    return x25519.X25519PrivateKey.from_private_bytes(H("pairs", seed, n=32)), line


def pad(plan, secret, firsts, i, j, me):
    return values(plan.size + 1, "pad", secret.exchange(firsts[j if me is i else i][1]), i.name, j.name)


def at(line, x): return sum(c * pow(x, k, Q) % Q for k, c in enumerate(line)) % Q


def receive(form, x, pads, dealers):
    if form == "affine":
        return None if (x >= dealers * Q).any() else (x - pads) % Q
    return centre(x - pads, P) % Q


class Process:
    """One party in one run. rules is a set with the words affine, secret, early (no opening after the first consent), approval,
    erase (a new share replaces the old one, with the records that were made from it), records (it replaces all records of the key) and leave (the party leaves all other runs in this step)."""

    def __init__(s, host, plan, rules, rng, played=False):
        """A played process is the adversary's, at the place of this host. It needs no approval, and signs only once the host key has leaked."""
        if "approval" in rules and not played:
            host.approved.remove(plan.text)
        s.host, s.plan, s.rules, s.seed, s.tau, s.state = host, plan, rules, rng.bytes(32), rng.bytes(32), "live"
        s.secret, s.line = from_seed(plan, s.seed, host)
        host.runs = [p for p in host.runs if p.seed] + [s]
        s.first = (H("seed", s.seed), s.secret.public_key(), H("pledge", host.name, s.tau) if "secret" in rules else b"")

    def words(s, firsts):
        assert firsts[s.host] is s.first
        s.firsts = firsts
        return {j: (at(s.line, x) + pad(s.plan, s.secret, firsts, s.host, j, s.host)) % Q for j, x in s.plan.receivers.items() if j is not s.host} if s.line else {}

    def take(s, x):
        others = [i for i in s.plan.dealers if i is not s.host]
        got = receive("affine" if "affine" in s.rules else "faulty", x, sum(pad(s.plan, s.secret, s.firsts, i, s.host, s.host) for i in others), len(others))
        s.point = None if got is None else (got + (at(s.line, s.plan.receivers[s.host]) if s.line else 0)) % Q

    def consent(s, words):
        if s.state != "live" or not s.passed:
            return None
        s.view, s.state = view(s.plan, s.firsts, words), "consented"
        return s.host.key.sign(H("first", s.view))

    def store(s, consents):
        if s.state != "consented" or not all(valid(h, consents.get(h), "first", s.view) for h in s.plan.hosts):
            return None
        plan, offset = s.plan, None
        if s.line:
            weight = dict(zip(plan.dealers, lagrange(list(plan.dealers.values()), 0)))[s.host] if s.host.share is not None else 0
            offset = (weight * (s.host.share if weight else 0) - s.line[0][:plan.size]) % Q
        s.host.records.append(dict(plan=plan, rules=s.rules, view=s.view, firsts=s.firsts, offset=offset, point=getattr(s, "point", None)))
        last, s.seed, s.secret, s.line, s.state = (s.host.key.sign(H("last", s.view)), s.tau), None, None, None, "stored"
        return last

    def open(s):
        if s.state == "live" or s.state == "consented" and "early" not in s.rules:
            seed = s.seed
            s.leave()
            return seed

    def leave(s): s.seed, s.tau, s.secret, s.line, s.state = None, None, None, None, "left"


def view(plan, firsts, words):
    return H("view", plan.text, *[x for h in plan.hosts for x in (firsts[h][0], firsts[h][1].public_bytes_raw(), firsts[h][2])], *[H(w) for row in words.values() for w in row.values()])


def acts(host, lasts, text):
    """Step 5, from the disk: the record of this view if all last consents count."""
    r = next((x for x in host.records if x["view"] == text), None)
    good = lambda h: h in lasts and valid(h, lasts[h][0], "last", r["view"]) and ("secret" not in r["rules"] or H("pledge", h.name, lasts[h][1]) == r["firsts"][h][2])
    return r if r and all(good(h) for h in r["plan"].hosts) else None


def on_a_line(plan, points):
    """The ideal check."""
    xs = list(points)
    return all(p is not None for p in points.values()) and all((sum(w * points[a] % Q for w, a in zip(lagrange(xs[:plan.T], x), xs)) % Q == points[x]).all() for x in xs[plan.T:])


class Run:
    """Steps 1 and 2, with a coordinator that adds modulo P. change may alter the words of a corrupt dealer and the sums. approve is the number of runs that the applications now allow."""

    def __init__(r, plan, rules, rng, change=None, played=(), approve=1):
        for h in plan.hosts * approve:
            h.approved += [plan.text] * (h not in played)
        r.plan, r.p = plan, {h: Process(h, plan, rules, rng, h in played) for h in plan.hosts}
        r.firsts = {h: p.first for h, p in r.p.items()}
        r.words = {h: p.words(r.firsts) for h, p in r.p.items()}
        r.sums = change(r) if change else {}
        for j in plan.receivers:
            r.p[j].take(r.sums.get(j, sum(row[j] for row in r.words.values() if j in row) % P))
        r.passed = on_a_line(plan, {x: r.p[j].point for j, x in plan.receivers.items()})
        for p in r.p.values():
            p.passed = r.passed

    def finish(r, deliver=None):
        """Steps 3 to 5. The receivers in deliver, or all, get the offsets and take their new shares."""
        consents = {h: p.consent(r.words) for h, p in r.p.items()}
        lasts = {h: p.store(consents) for h, p in r.p.items()}
        r.offsets = {h: acts(h, lasts, r.p[h].view)["offset"] for h in r.plan.dealers}
        r.end(r.plan.receivers if deliver is None else deliver)
        return r.offsets

    def end(r, hosts):
        for h in hosts:
            rules, own = r.p[h].rules, next(x for x in h.records if x["view"] == r.p[h].view)
            h.share = (own["point"][:r.plan.size] + sum(r.offsets.values())) % Q
            h.disk = [h.share] + h.disk * ("erase" not in rules)
            h.records = [x for x in h.records if x is not own and "records" not in rules and ("erase" not in rules or x["offset"] is None)]
            [p.leave() for p in h.runs if p.seed and "leave" in rules]

    def replay(r, seeds):
        """The dealers whose words differ from what their seeds give."""
        out = []
        for i in r.plan.dealers:
            secret, line = from_seed(r.plan, seeds[i], i)
            out += [i.name] * any((w != (at(line, r.plan.receivers[j]) + pad(r.plan, secret, r.firsts, i, j, i)) % Q).any() for j, w in r.words[i].items())
        return out


def shared(rng, secret, T, n):
    line = [secret % Q] + [rng.integers(0, Q, secret.size) for _ in range(T - 1)]
    return [Host("host %d" % i, rng, at(line, i)) for i in range(1, n + 1)]


def signs(key, s1, rng):
    s1 = centre(s1[:L * N]).reshape(L, N)
    return bool(np.abs(s1).max() <= ETA) and forges(key.pk, s1, rng)


ALL = {"affine", "secret", "approval", "erase", "records", "leave"}


# ---- The wrap

def blind_dealer(rules, runs=4000):
    """A refresh at 2 of 3 on one coefficient. Party 2 alone is corrupt and does not see the word of party 1. The coordinator is honest, tests no range, and opens each failed run."""
    rng, passed, right, named = np.random.default_rng(1), 0, 0, 0
    aim = P // 2 + (Q + 1) // 2
    for _ in range(runs):
        s = rng.integers(-4, 5, 1)
        a, b, c = shared(rng, s, 2, 3)
        plan = Plan({a: 1, b: 2}, {a: 1, b: 2, c: 3}, 2, 1)

        def change(r):
            me = r.p[b]
            me.line[0] = (aim - 3 * me.line[1]) % Q
            r.words[b] = me.words(r.firsts)
            r.words[b][c][0] = aim + pad(plan, me.secret, r.firsts, b, c, b)[0]
            r.mine = (r.words[a][b] - pad(plan, me.secret, r.firsts, a, b, b))[0]
            return {}
        r = Run(plan, rules, rng, change)
        if r.passed:
            kappa = (3 * r.mine - b.share[0] + r.finish()[a][0]) % Q * ((Q + 1) // 2) % Q
            passed, right = passed + 1, right + ((kappa < Q // 2) == (s[0] % 2 == 0))
        else:
            named += r.replay({h: p.open() for h, p in r.p.items()}) == [b.name]
    return passed > 0 and right == passed, "%d of %d runs pass, %d parities are right, and %d runs name the dealer" % (passed, runs, right, named)


def thirds(rules, size=1792, most=900):
    """Refreshes at 2 of 3 of a ternary key, dealt by parties 1 and 3. The coordinator and party 3 are corrupt and aim three coefficients at the top third of the pad toward party 2. An approval allows 64 runs."""
    rng = np.random.default_rng(2)
    s, got, third, half = rng.integers(-1, 2, size), [], pow(3, -1, Q), (Q + 1) // 2
    a, b, c = shared(rng, s, 2, 3)
    plan, aim = Plan({a: 1, c: 3}, {a: 1, b: 2, c: 3}, 2, size), P // 2 + 2 * Q // 3 + 1
    for approvals in range(1, most + 1):
        k = slice(len(got), min(len(got) + 3, size))

        def change(r):
            me = r.p[c]
            me.line[0][k] = (aim - r.words[a][b][k] - 2 * me.line[1][k]) % Q
            r.words[c] = me.words(r.firsts)
            x = r.words[a][b] + r.words[c][b]
            x[k] = aim + pad(plan, me.secret, r.firsts, c, b, c)[k]
            r.mine = (r.words[a][c] - pad(plan, me.secret, r.firsts, a, c, c))[k]
            return {b: x}
        r = next((r for r in (Run(plan, rules, rng, change) for _ in range(64)) if r.passed), None)
        if r:
            old, offsets = c.share, r.finish()
            bar = (r.words[a][b][k] - (old[k] * half - offsets[a][k] + 2 * r.mine) % Q * third) % Q        # the pad plus s / 3
            got += [max((-1, 0, 1), key=lambda v: (x - v * third) % Q) for x in bar]
        if len(got) == size:
            break
    right = int((np.array(got, dtype=np.int64) == s[:len(got)]).sum())
    return right == size if "affine" not in rules else len(got) > 0, "%d of %d coefficients after %d approvals" % (right, size, approvals)


# ---- The split run

def split(rules, when, leak=True, new=0, planted=False, birth=False):
    """Parties 1 and 2 deal. With new = 0 it is a refresh at 2 of 3 with party 2 corrupt, and party 3 is asked to open. Else the key moves to 3 of new, nobody but the coordinator is corrupt, and three receivers are asked.
    when tells whether they are asked after their first consent, or before it while the others wait, or before it with a leak after the deadline of the others.
    A party that has opened is then asked to consent and to store as well. With planted the coordinator plays the place of party 3 from the start. With birth all three deal masks, the key less the masks is public, and party 1 is to accept the key."""
    rng = np.random.default_rng(3)
    key = Key(rng)
    old = shared(rng, key.s1.ravel(), 2, 3)
    if birth:
        for h in old:
            h.share = None
    fresh = [Host("new %d" % i, rng) for i in range(1, new + 1)]
    plan = Plan({h: i for i, h in enumerate(old[:2 + birth], 1)}, {h: i for i, h in enumerate(fresh or old, 1)}, 3 if new else 2)
    corrupt, asked = ([], fresh[:3]) if new else ([old[1]], [old[2]])
    r = Run(plan, rules, rng, played=asked * planted)
    public = (key.s1.ravel() - at_zero({x: r.p[j].point[:plan.size] for j, x in list(plan.receivers.items())[:plan.T]})) % Q if birth else None
    points, text = {plan.receivers[j]: r.p[j].point for j in corrupt + asked * planted}, view(plan, r.firsts, r.words)
    consents = {h: p.consent(r.words) for h, p in r.p.items() if h not in asked or when == "after"}
    shown = {j: r.p[j].tau for j in asked if planted}
    for j in asked * (not planted):
        seed = r.p[j].open()
        if seed:
            assert r.p[j].consent(r.words) is None and r.p[j].store(consents) is None and r.p[j].tau is None
            secret = from_seed(plan, seed, j)
            points[plan.receivers[j]] = (sum(r.words[i][j] - pad(plan, secret[0], r.firsts, i, j, j) for i in plan.dealers if i is not j) + (at(secret[1], plan.receivers[j]) if birth else 0)) % Q
        r.p[j].leave()
    if when == "late":
        [p.leave() for p in r.p.values()]
    if leak:
        consents |= {j: j.key.sign(H("first", text)) for j in asked if when != "after"}
    lasts = {h: x for h, p in r.p.items() if h not in asked and (x := p.store(consents))}
    lasts |= {j: (j.key.sign(H("last", text)), shown.get(j, b"")) for j in asked if leak}
    acted = [acts(h, lasts, text) for h in (old[:1] if birth else plan.dealers)]
    if not all(acted):
        return False, "no honest party acts"
    if len(points) < plan.T:
        return False, "the dealers release, and the place that left holds no share"
    return signs(key, at_zero(points)[:plan.size] + (public if birth else sum(x["offset"] for x in acted)), rng), ""


def further_run(ended, own_key=False):
    """Both rules, 2 of 3 with party 2 corrupt. All leave a first run at their deadline, and then the key of party 3 leaks. The coordinator starts another run under the approval, unless it has ended, and plays place 3.
    With own_key nothing leaks, and the coordinator lists a host key of its own under the name of party 3."""
    rng, rules = np.random.default_rng(8), ALL | {"early"}
    key = Key(rng)
    a, b, c = shared(rng, key.s1.ravel(), 2, 3)
    plan = Plan({a: 1, b: 2}, {a: 1, b: 2, c: 3}, 2)
    [p.leave() for p in Run(plan, rules, rng, approve=64).p.values()]
    if ended:
        a.approved.clear()
    if own_key:
        c = Host(c.name, rng)
        plan = Plan({a: 1, b: 2}, {a: 1, b: 2, c: 3}, 2)
    try:
        r = Run(plan, rules, rng, played=[b, c], approve=0)
    except ValueError:
        return False, "party 1 has no approval"
    return signs(key, at_zero({2: r.p[b].point, 3: r.p[c].point})[:plan.size] + sum(r.finish().values()), rng), ""


def late_test(rules, opens):
    """2 of 3. After the first consents each receiver shows a random row on its point, under the dealt blind, and party 2 lies. Three values of a line with one false do not tell which.
    The coordinator is honest and asks all to open. It drops a seed that misses its hash. It names a dealer whose words or a receiver whose value differ from the replay,
    or the one party with no seed. The cheater opens its seed, keeps it, or shows a false one."""
    rng = np.random.default_rng(4)
    hosts = shared(rng, rng.integers(-4, 5, L * N), 2, 3)
    plan = Plan({hosts[0]: 1, hosts[1]: 2}, {h: i for i, h in enumerate(hosts, 1)}, 2)
    r = Run(plan, rules, rng)
    [p.consent(r.words) for p in r.p.values()]
    row = np.append(rng.integers(0, Q, plan.size), 1)
    shown = {h: (int((row * p.point % Q).sum()) + (h is hosts[1])) % Q for h, p in r.p.items()}
    assert not on_a_line(plan, {x: np.array([shown[h]]) for h, x in plan.receivers.items()})
    seeds = {h: p.open() if opens == "opens" or h is not hosts[1] else bytes(32) * (opens == "false") for h, p in r.p.items()}
    seeds = {h: x if x and H("seed", x) == r.firsts[h][0] else None for h, x in seeds.items()}
    lines, silent = [from_seed(plan, seeds[i], i)[1] for i in plan.dealers if seeds[i]], [h.name for h in hosts if not seeds[h]]
    named = silent if len(silent) == 1 else not silent and r.replay(seeds) or [h.name for h, x in plan.receivers.items() if not silent and int((row * (sum(at(f, x) for f in lines) % Q) % Q).sum()) % Q != shown[h]]
    return named != [hosts[1].name], "%d parties open" % (3 - len(silent))


def unasked(rules):
    """The coordinator asks two honest holders to move the key to one party of its own at threshold 1. No application has approved this."""
    rng = np.random.default_rng(5)
    key = Key(rng)
    old, own = shared(rng, key.s1.ravel(), 2, 3), Host("own", rng)
    plan = Plan({old[0]: 1, old[1]: 2}, {own: 1}, 1)
    try:
        r = Run(plan, rules, rng, played=[own], approve=0)
    except ValueError:
        return False, "no approval"
    r.finish()
    return signs(key, own.share, rng), ""


# ---- Stores

def left_share(rules):
    """3 of 5. Two shares are read, the key is refreshed, and then the disk of a third party is read."""
    rng = np.random.default_rng(6)
    key = Key(rng)
    hosts = shared(rng, key.s1.ravel(), 3, 5)
    read = {i: hosts[i - 1].share for i in (1, 2)}
    Run(Plan({h: i for i, h in enumerate(hosts[:3], 1)}, {h: i for i, h in enumerate(hosts, 1)}, 3), rules, rng).finish()
    return any(signs(key, at_zero(read | {4: x}), rng) for x in hosts[3].disk), ""


def left_record(rules):
    """3 of 5. The coordinator takes a run to its end and keeps the offsets, so each record holds a share beside them. Two records are read, a later refresh ends, and then the disk of party 4, which did not deal, is read."""
    rng = np.random.default_rng(6)
    key = Key(rng)
    hosts = shared(rng, key.s1.ravel(), 3, 5)
    plan = Plan({h: i for i, h in enumerate(hosts[:3], 1)}, {h: i for i, h in enumerate(hosts, 1)}, 3)
    total = sum(Run(plan, rules, rng).finish(deliver=()).values())
    read = {i: hosts[i - 1].records[0]["point"][:plan.size] for i in (1, 2)}
    Run(plan, rules, rng).finish()
    return any(signs(key, at_zero(read | {4: x}) + total, rng) for x in hosts[3].disk + [x["point"][:plan.size] for x in hosts[3].records]), ""


def held_run(rules):
    """3 of 5. In a first run all store but party 4, which waits after its first consent, and two records are read. A second run ends at party 4 alone.
    Then party 4 gets the consents of the first run and stores, the dealers release for it and end the second run, and the disk of party 4 is read."""
    rng = np.random.default_rng(6)
    key = Key(rng)
    hosts = shared(rng, key.s1.ravel(), 3, 5)
    plan, late = Plan({h: i for i, h in enumerate(hosts[:3], 1)}, {h: i for i, h in enumerate(hosts, 1)}, 3), hosts[3]
    first = Run(plan, rules, rng)
    consents = {h: p.consent(first.words) for h, p in first.p.items()}
    lasts = {h: p.store(consents) for h, p in first.p.items() if h is not late}
    read = {i: hosts[i - 1].records[0]["point"][:plan.size] for i in (1, 2)}
    second = Run(plan, rules, rng)
    second.finish([late])
    last = first.p[late].store(consents)
    acted = [acts(h, lasts | ({late: last} if last else {}), first.p[h].view) for h in plan.dealers]
    second.end([h for h in hosts if h is not late])
    if not all(acted):
        return False, "no dealer releases for the first run"
    return any(signs(key, at_zero(read | {4: x["point"][:plan.size]}) + sum(a["offset"] for a in acted), rng) for x in late.records), ""


def writer(sealed):
    """2 of 3 with party 2 corrupt. Party 1 keeps its share under a tag, in the clear or under a stream, and a failed load changes nothing. A writer sets one byte, causes a start and sees whether the load passes."""
    rng = np.random.default_rng(7)
    key, secret = Key(rng), rng.bytes(32)
    a, b, _ = shared(rng, key.s1.ravel(), 2, 3)
    plain = a.share.astype("<u4").view(np.uint8).reshape(-1, 4)[:, :3].ravel()
    file = bytearray((plain ^ np.frombuffer(H("stream", secret, n=len(plain)), np.uint8) * sealed).tobytes())
    tag, starts, seen = hashlib.blake2b(file, key=secret).digest(), 0, []
    for k in range(len(file)):
        for v in range(256):
            file[k], starts = v, starts + 1
            if hashlib.blake2b(file, key=secret).digest() == tag:
                seen.append(v)
                break
    share = np.array(seen, dtype=np.int64).reshape(-1, 3) @ [1, 256, 65536]
    return signs(key, at_zero({1: share % Q, 2: b.share}), rng), "%d starts" % starts


KEY, BITS = ("the key", "no key"), ("it shows", "nothing shows")
BASE, FAULTY, NAMED = ALL - {"secret"}, ALL - {"affine"}, ("the cheater is not named", "the cheater is named")
ROWS = [("event", "the faulty step, a blind dealer and an honest coordinator: a parity", blind_dealer, (FAULTY,), BITS),
        ("control", "the affine step", blind_dealer, (ALL, 500), BITS),
        ("event", "the faulty step, parties 1 and 3 deal: a ternary s1 of 1,792 coefficients", thirds, (FAULTY,), BITS),
        ("control", "the affine step", thirds, (ALL, 1792, 20), BITS),
        ("event", "the split run, 2 of 3, one corrupt party and one late key", split, (BASE, "after"), KEY),
        ("event", "to 3 of 5, nobody corrupt and three late keys", split, (BASE, "after", True, 5), KEY),
        ("event", "in a key generation, 2 of 3", split, (BASE, "after", True, 0, False, True), KEY),
        ("control", "no key leaks", split, (BASE, "after", False), KEY),
        ("control", "the run secret", split, (ALL, "after"), KEY),
        ("control", "the run secret, to 3 of 5", split, (ALL, "after", True, 5), KEY),
        ("control", "the run secret, in a key generation", split, (ALL, "after", True, 0, False, True), KEY),
        ("control", "no opening after the first consent", split, (BASE | {"early"}, "after"), KEY),
        ("event", "no opening after the first consent, an opening before it, and a leak while the others wait", split, (BASE | {"early"}, "before"), KEY),
        ("control", "the same move against the run secret", split, (ALL, "before"), KEY),
        ("event", "the run secret, a place that the coordinator plays, and a leak while the others wait", split, (ALL, "before", True, 0, True), KEY),
        ("event", "the same against both rules", split, (ALL | {"early"}, "before", True, 0, True), KEY),
        ("control", "the leak comes after the deadline of the others, in this run", split, (ALL, "late", True, 0, True), KEY),
        ("event", "both rules, a leak after the deadline, and a further run under the open approval", further_run, (False,), KEY),
        ("control", "the approval has ended too", further_run, (True,), KEY),
        ("control", "no leak, and a host key of the coordinator under the name of party 3", further_run, (False, True), KEY),
        ("event", "no opening after the first consent, a lie in a later test at 2 of 3", late_test, (BASE | {"early"}, "keeps"), NAMED),
        ("control", "the run secret in its place, and the cheater opens", late_test, (ALL, "opens"), NAMED),
        ("control", "the same, and the cheater keeps its seed", late_test, (ALL, "keeps"), NAMED),
        ("control", "the same, and it shows a false seed", late_test, (ALL, "false"), NAMED),
        ("event", "no approval, a move to one party at threshold 1", unasked, (ALL - {"approval"},), KEY),
        ("control", "all rules", unasked, (ALL,), KEY),
        ("event", "an old share stays on a disk, two reads before the refresh and one after", left_share, (ALL - {"erase", "records"},), KEY),
        ("control", "it is erased", left_share, (ALL,), KEY),
        ("event", "the record of an undelivered run stays at a receiver, two reads before a later refresh and one after", left_record, (ALL - {"records"} | {"early"},), KEY),
        ("control", "a new share replaces all records", left_record, (ALL - {"leave"},), KEY),
        ("event", "the same rule, and a receiver that waits in the first run until it has ended the second", held_run, (ALL - {"leave"} | {"early"},), KEY),
        ("control", "it leaves all other runs when it ends one", held_run, (ALL,), KEY),
        ("event", "a writer of a share in the clear under a tag", writer, (False,), KEY),
        ("control", "the share lies under a stream", writer, (True,), KEY)]


def play(k): return ROWS[k][2](*ROWS[k][3])


if __name__ == "__main__":
    with multiprocessing.get_context("fork").Pool(4) as pool:
        for (kind, text, _, _, words), (good, remark) in zip(ROWS, pool.map(play, range(len(ROWS)), 1)):
            report(kind, text + (" (%s)" % remark if remark else ""), good, words)
    print("the chance (q^2 - 1) / (8 q^2) of a pass by a blind dealer: %.6f" % ((Q * Q - 1) / (8 * Q * Q)))
