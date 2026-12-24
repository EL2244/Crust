"""Computes each line of ../vectors/*.txt again, from the number of the run and the coordinator's stored indices.
Controls then change one input of each file and must differ, and changed values must end at the test that the text names.
Usage: python3 check.py [files]"""
from copy import copy
from hashlib import shake_256
from itertools import count, islice
from multiprocessing import Pool

import fixed_set
import groups
import pieces
from params import NUMBERS, Row
from session import *

STORED = (Path(__file__).resolve().parents[3] / "specs" / "reference" / "glaze-centred-reduced.bin").read_bytes()
LEAD, DATE, INPUTS = bytes([7] * 32), 1_800_000_000, ("row", "run", "keys", "plan", "choice")


def stream(seed, size): return shake_256(seed).digest(size)
def digest(b): return stream(b, 32).hex()
def text(x): return " ".join(map(str, x))
def words(*x, kind="<i4"): return np.concatenate(x).astype(kind).tobytes()
def lines(path): return [(k, v.strip()) for k, v in (x.split(" =") for x in Path(path).read_text().splitlines() if not x.startswith("#"))]
def put(at, x): return lambda b: b[:at] + x + b[at + len(x):]
def flip(at): return lambda b: put(at % len(b), bytes([b[at] ^ 1]))(b)
def honest(name, i, value): return value  # A test puts another function in its place, which changes a value that party i gets or holds.


# Whole runs

def seeds(run, changed=None):
    """The seeds of the harness. A control names one purpose, whose seeds change."""
    def seed(purpose, party, counter, size):
        return stream(b"harness/seed" + le(counter, 8) + f"\0run {run}/{purpose}/{party}".encode() + b"!" * (purpose == changed), size)
    return seed


class World:
    """The processes of all parties and a coordinator with a stock of spare sessions, as in tests/common/world.rs."""

    def __init__(self, keys, seed, choices, log, change=honest):
        self.keys, self.seed, self.choices, self.log, self.change, self.g = keys, seed, choices, log, change, next(iter(keys.values())).g
        self.file, self.hosts, self.stock, self.started, self.begun, self.used, self.asks, self.waits = Install(self.g, STORED), {}, [], 0, 0, 0, 0, 0

    def begin(self, phase): self.phase, self.step = phase, 0

    def send(self, name, to, requests):
        replies = []
        for i, request in zip(to, requests):
            x, got, account = self.change("before " + name, i, self.hosts[i]), self.change(name, i, request), self.change("account " + name, i, LEAD)
            fresh = self.seed("fresh", i - self.g.P.first, self.begun, 48)
            replies.append(self.change("after " + name, i, x.Commit(account, got, fresh) if name == "Commit" else x.step(account, name, got)))
        self.log(f"{self.phase} {self.step} to", requests)
        self.log(f"{self.phase} {self.step} from", replies)
        self.step += 1
        return replies

    def indices(self, g, file, v):
        r = Reader(self.choices.pop(0))
        return {j: r.number(2) for j, bit in enumerate(r.codes(1, g.P.K)) if bit}

    def open(self, S, phase):
        self.begun += 1
        self.begin(phase)
        self.stock.append(Session(self.g, self.file, S, self.seed("session", 0, self.begun, 32), self.send).ahead(self.indices))

    def expire(self, s):
        for i, cm in zip(s.S, s.cms):
            if i in self.hosts:
                self.hosts[i].Expire(LEAD, cm)

    def crash(self, ended):
        self.hosts = {i: x for i, x in self.hosts.items() if i not in ended}
        for s in [s for s in self.stock if set(s.S) & set(ended)]:
            self.stock.remove(s)
            self.expire(s)

    def refill(self, S, n):
        self.waits += 1
        for _ in range(n):
            self.open(S, "Online")

    def sign(self, S, spare, ctx, msg):
        g = self.g
        for i in S:
            if i not in self.hosts:
                x = self.hosts[i] = Process(bytes([i - g.P.first] * 32), le(self.started, 32))
                x.take_up(self.keys[i], DATE)
                x.accounts.add(LEAD)
                x.files[g.gid, self.file.fd] = self.file
            self.hosts[i].sets.add((g.gid, S))
            self.hosts[i].messages = {(g.gid, ctx, msg)}
        self.started += 1
        while True:
            while sum(s.S == S for s in self.stock) < spare:
                self.open(S, "Offline")
            if not any(s.S == S for s in self.stock):
                self.open(S, "Online")
            s, sig = next(s for s in self.stock if s.S == S), None
            self.stock.remove(s)
            self.used += 1
            if s.v.S1:
                self.begin("Online")
                s.flag(ctx, msg)
                for j in s.agreed:
                    if not sig:
                        self.asks += 1
                        sig = s.respond(j, lambda n: self.refill(S, n))
            self.expire(s)
            if sig:
                return sig


def members(P, mask): return tuple(P.first + b for b in range(P.N) if mask >> b & 1)


def sessions(keys, given, seed, log, change=honest):
    w = World(keys, seed, [bytes.fromhex(v) for k, v in given if k == "choice"], log, change)
    for m, plan in enumerate(v for k, v in given if k == "plan"):
        ended, S, spare = map(int, plan.split())
        w.crash(members(w.g.P, ended))
        yield "signature", digest(w.sign(S := members(w.g.P, S), spare, b"ctx", le(m, 8)))
        yield "credits", text(w.hosts[i].credit[w.g.gid, LEAD] for i in S)
        yield "counts", text([w.begun, w.used, w.asks, w.waits])


def cheats(g, S):
    """Changes to values that the second signer gets or holds in the first signature, each with the test that must end the run."""
    P, other = g.P, bytes([8] * 32)

    def holds(**values):
        def change(process):
            process.__dict__.update(values)
            return process
        return change

    def twice(name):  # The request comes twice, with no host in front of the state.
        def change(process):
            step = process.step
            process.step = lambda account, at, request: [step(account, at, request) for _ in range(1 + (at == name))][-1]
            return process
        return change

    class Empty(dict):
        def __setitem__(self, key, value): pass

    out = [*[("Commit", {"Commit": f}) for f in (flip(0), flip(1), lambda b: b + b"\0", lambda b: b[:-1])],
           ("Commit", {"account Commit": lambda _: other}), *[("Stays()", {"account " + name: lambda _: other}) for name in STEPS[1:]],
           *[("C0", {name: put(0, le(STEPS.index(name), 1))}) for name in STEPS[1:5]], *[("C0", {"before " + x: twice(x)}) for x in STEPS[1:4]],
           ("echo", {"before Sign": twice("Sign")}),  # (E1) comes before (C0), so the flagged state waits.
           ("set", {"before Open": holds(sets=set())}), ("C1'", {"Open": flip(73)}), ("C1'", {"before Open": holds(files={})}),
           ("C1", {"Open": flip(137 + 8 * (P.kind != FIXED) + 128)}), ("C11", {"before Refine": holds(files={})}), ("C3", {"Refine": flip(73)}),
           ("C6", {"before Reveal": holds(messages=set())}), ("C6", {"Reveal": flip(-1)}), ("C7", {"Sign": flip(73)}),
           ("a second wait", {"before Commit": holds(credit=Empty())}), ("list", {"Respond": lambda b: b[:73]}),
           ("list", {"Respond": lambda b: b[:74]}), ("C8'", {"before Respond": twice("Respond"), "before Reveal": holds(credit={(g.gid, LEAD): 99})}),
           *[("echo", {"after " + name: flip(15)}) for name in STEPS], *[("echo", {name: flip(65)}) for name in STEPS],
           *[("reply", {"after " + name: lambda b: b + b"\0"}) for name in STEPS[:5]]]
    if P.kind == FIXED:
        return out + [("far from the coarse point", {"after Respond": lambda b: flip(-1)(b) if len(b) > 17 else b})]
    out += [("set", {"Open": flip(137)}), ("C9", {"Sign": flip(-1)}), ("C9", {"after Reveal": flip(-1)})]
    return out + [("reply", {"after Respond": lambda b: b[:-3] + b"\xff" * 3 if len(b) > 17 else b})] * (P.kind == GROUPS)


def whole(path):
    """Computes the file of a run, controls with one input changed, which stop at the first round that differs, and the cheats."""
    given, log = lines(path), []
    one, want = dict(given), [x for x in given if x[0] not in INPUTS]
    P, first = row(int(one["row"])), sum(x[0].split()[0] not in ("Keygen", "Offline", "Online") for x in want)
    make = {"fixed": fixed_set.make, "pieces": pieces.make, "deal": groups.make_by_deal, "rounds": groups.make_by_rounds}[one["keys"]]
    def joined(messages): return digest(b"".join(stream(x, 32) for x in messages))

    def differs(run, at):
        seen = iter(want[at:])
        try:
            return run(lambda name, messages: require((name, joined(messages)) == next(seen), "differs"))
        except Abort as error:
            return str(error) == "differs"

    keys, stored = make(P, seeds(one["run"]), lambda name, messages: log.append((name, joined(messages))))
    g, at = next(iter(keys.values())).g, first + len(log)
    out = [("public key", digest(g.pk)), ("description", g.did.hex()), ("gid", g.gid.hex()), ("file name", Install(g, STORED).fd.hex()),
           ("stored", digest(b"".join(stored)))]
    try:
        out += sessions(keys, given, seeds(one["run"]), lambda name, messages: log.append((name, joined(messages))))
    except (Abort, KeyError, IndexError):
        pass  # The stored indices no longer fit, and lines are missing.
    wrong = [a[0] for a, b in [*zip(want[:first], out), *zip(want[first:], log)] if a != b]
    yield f"{len(want)} lines", not wrong and len(want) == len(out + log), wrong[:3]
    def other(keep): return not make(P, seeds(one["run"], "deal" if one["keys"] == "deal" else "run"), keep)
    yield "control on the bytes of the run", differs(other, first), ""
    for name in "session", "fresh":
        yield "control on " + name, differs(lambda keep: not list(sessions(keys, given, seeds(one["run"], name), keep)), at), ""
    S = members(P, int(next(v for k, v in given if k == "plan").split()[1]))
    listed, missed = cheats(g, S), []
    for test, changes in listed:
        end = None
        try:
            next(sessions(keys, given, seeds(one["run"]), lambda *_: None, lambda name, i, x: changes[name](x) if i == S[1] and name in changes else x))
        except Exception as error:
            end = str(error) if isinstance(error, Abort) else repr(error)
        missed += [(test, list(changes), end)] * (end != test)
    yield f"{len(listed)} changes end at their tests", not missed, missed


# Single functions

def below(seed, n, modulus): return unpack(stream(seed, 2 * n), 16) % modulus
def values(n, a, size): return (a * np.arange(n)**2 + np.arange(n)) % size - size // 2
def places(P, n): return [256 * rho + x for rho in P.scored for x in sorted((7 * i + 11 * (rho - 1) + n) % 256 for i in range(P.m))]


def sums(g):
    end, D = g.N * g.D + g.e, g.D
    W = [Weights(g, A)[1] for A in (0, D - 1, 2 * D + D // 3, end // 3 + 17, end // 2, end - 3 * D, end - g.e - 1, end - 1)]
    return digest(b"".join(le(min(sum(w[:i + 1]), 2**96), 16) for w in W for i in range(2 * g.h)))


def of_no_row():
    at = np.array([0, 1, 100000, 250000, 261887, 261888, 261889, 270000, 400000, -261888, -900000])
    yield from ((f"tri {x}", text(Tri(isqrt(x), G // 2 - abs(at)))) for x in (1, 6 << 28, 25350000000))
    for e in -1, 0, 2**20, 2**80, 3 * 2**80, 2**87 - 2**20, 2**87, 2**125:
        lo, hi = 0, 2**96
        while lo < hi:
            lo, hi = ((lo + hi) // 2 + 1, hi) if Accept(e, le((lo + hi) // 2, 12)) else (lo, (lo + hi) // 2)
        yield f"accept {e}", str(lo)
    yield "residues", text(x % PP for x in (0, 1, -1, PP - 1, PP, -PP, 2**30, -2**30, 2**60 + 7))
    yield "inverses", text(pow(x, -1, PP) for x in (1, 2, 25, PP - 1))


def of_row(P, names):
    r, both, den = P.number, P.N1 + P.N2, P.den
    yield "record", f"{len(P.record())} {digest_of(P).hex()}"
    yield from (("wide", sums(third(P))), ("coarse", sums(coarse(P))), ("fine", sums(fine(P))))
    yield "first", f"{first_size(P)} {digest(words(First(P, Bytes(bytes([r] * 64), FIRST, 0, 0, 0, first_size(P)))))}"
    a, b = EncA(P, below(b"a", P.N2, 16 * Ls(P))), EncB(P, below(b"b", refined(P), P.L2))
    assert (len(a), len(b)) == (lenA(P), lenB(P)) and EncA(P, DecA(P, Reader(a))) == a and EncB(P, DecB(P, Reader(b))) == b
    yield "enc", f"{len(a)} {digest(a)} {len(b)} {digest(b)}"
    yield "moves", digest(b"".join(le(sum(2**i for i in x), 2) for x in Moves(P.nl)))
    fit = list(islice(((x, c) for x in count() if (c := Fit(P, le(x, P.dsa.ctilde))) is not None), 4))
    yield "fit", text(x for x, _ in fit)
    for n, (_, c) in enumerate(fit):
        yield f"admit {n}", text([*(Margin(P, places(P, n), c) or ["none"]), int(Admit(P, places(P, n), c))])
    for name, sign in ("up", 1), ("down", -1):
        x = sign * (values(both, 7, 2001) * den + np.arange(both) % 256 % den)
        e = power(P, places(P, 0), times(fit[0][1], x), values(P.N1, 3, 90001), values(P.N2, 5, 30001))
        yield "exponent " + name, f"{e} {max(reduced(P, e), 0)}"  # Accept gives one verdict for all e up to 0.
    yield "reduced", text(max(reduced(P, e), 0) for e in (-1, 0, 1, den**2 - 1, den**2, den**2 + 1, (den**2 << 60) + 5))
    one, two = (reach(P, R) + 1 for R in (P.R1, P.R2))
    assert all(InRange(P, np.repeat([one - a, b - two], [P.N1, P.N2])) == (a and b) for a in (0, 1) for b in (0, 1))
    yield "range", text([den, one, one, two, two])
    for first, n in (0, 3), (2**20 + 62, 2), (999 * 2**20 + 5, 3):
        found = [x for s in range(first, first + n) if (x := Sample(P, bytes([1] * 32), bytes([2] * 64), s))]
        yield f"samples {first}", f"{n} {n - len(found)} {digest(b''.join(pack(c, 8) + pack(I, 8) for c, I in found))}"
    yield from (("terms zeros", digest(pack(Terms(P, bytes(136)), 8))), ("terms short", str(Terms(P, bytes([255] * 136))).lower()))

    g = Record(P=P, gid=bytes([r] * 64), rho=bytes([1] * 32), t1=values(P.N2, 5, 1024) + 512, t0=values(P.N2, 7, 8191))

    def picks(mu, U, a, I):
        found = Candidates(g, mu, I, a)
        def show(x): return digest(x[1] + pack(x[0], 8))[:16] if x else "none"
        return text(show(Choose(copy(P).set(nk=P.ng), found, u)) for u in range(P.ng)) + " / " + show(Choose(P, found, U))

    (cm, p), (cm1, p1, p2), (y, k, n) = Low(g, 3, bytes([4] * 48)), High(g, 3, bytes([5] * 48)), Nonce(P, g.rho, bytes([r] * 64), 1)
    yield from (("low", digest(cm + pack(p.ravel(), 8))), ("high", digest(cm1 + pack(p1.ravel(), 4) + pack(p2.ravel(), 8))))
    yield "nonce", digest(words(y, n) + words(k, kind="<i2"))
    files = {name: Install(g, x) for name, x in dict(stored=STORED, stream=stream(b"file", SIZE), ones=bytes([255] * SIZE)).items()}
    base = below(bytes([r]), P.N2, 16 * Ls(P))
    for name, file in files.items():
        yield "file " + name, f"{file.fd[:16].hex()} {digest(words(Centre(file, np.arange(256)**3 * 7919 % q)))}"
        for e in 0, 511, 40000, 65535:
            u, o = Off(g, file, e, base[:256] % P.L0)
            yield f"off {name} {e}", digest(words(u[:256], o))
    yield from ((f"rate {name}", text(Rate(g, files[name], bytes([r] * 32)))) for name in ("stored", "stream"))
    for n in range(2):
        v = Record(S=[base], p=[[0]], p1=[[below(b"top", P.N2, 16)]], S1=[below(b"sum", refined(P), P.L2)], I=[places(P, n)],
                   p2=[[below(b"pads", refined(P), 9 * P.L2)]], o=[Off(g, files["stored"], 1000 * n, base[:256] % P.L0)[1]])
        yield f"pick {n}", picks(bytes([n] * 64), num(H(b"pick", [bytes([n] * 64), bytes([n] * 96), le(n, 2)])), Point(P, v, 0), v.I[0])
    name = next(x for x in names if x.startswith("set "))  # The name gives the sums and the index.
    n, e = map(int, name.split()[1:])
    S = below(bytes([r, n]), P.N2, 16 * Ls(P))
    I, _, o = Places(g, files["stored"], Record(S=[S] * 4, p=[], vw=bytes([1] * 64), sd=[bytes([2] * 48)]), 3, e)
    yield name, f"{score(P, (S + (o + P.dA // 2) // P.dA)[256:] % P.L).sum()} {digest(pack(I or [0], 8))}"
    g.t0, a = np.zeros(P.N2, np.int64), np.tile([1000, G - 999], P.N2 // 2)  # Places and scores tie.
    yield from ((name, picks(bytes([6] * 64), num(bytes([7] * 64)), x, places(P, 0))) for name, x in (("ties", a), ("centres", 0 * a)))
    found = Candidates(g, bytes([6] * 64), places(P, 0), a)
    yield "needs", str(found[-1][1] + 1 if len(found) == P.ng else P.nl)
    if P.kind == FIXED:
        key, sid, U = bytes([r] * 32), bytes([r] * 64), fixed_set.others(P, 2)
        x = fixed_set.Draw(P, key, sid, U, 1)
        yield "piece", f"{digest(words(x))} {int(fixed_set.Norms(P, x))}"
        yield "hits", text(Hits(P, key, HR(P, b"check", [sid, U, le(1, 1)]), x[None], range(2**20 - 150, 2**20 + 150))[0])
    yield from {PIECES: pieces.lines, GROUPS: groups.lines}.get(P.kind, lambda *_: [])(P, digest, words, text)


def part(job):
    """The lines of one row, or of none, and controls that raise one integer of the row (by 1, and R2 by 999) and stop at the first line that differs."""
    path, r = job
    given = [(k.split(" ", 1)[1] if r else k, v) for k, v in lines(path) if k.split()[0] == str(r) or not r and not k[0].isdigit()]
    out = list(of_row(Row(r), dict(given)) if r else of_no_row())
    wrong = [a[0] for a, b in zip(given, out) if a != b]
    yield f"row {r}, {len(given)} lines", not wrong and len(given) == len(out), wrong[:3]
    if r == 1:
        yield from rates(Record(P=Row(r), gid=bytes(64), rho=bytes([1] * 32), t1=np.arange(Row(r).N2) % 1024), Install, Rate, Session)
    for name in ("cW", "chi", "lm", "nl", "R2") if r else ():
        P = Row(r)
        P.set(**{name: getattr(P, name) + (1 if name != "R2" else 999)})
        yield f"row {r}, control on {name}", any(a != b for a, b in islice(zip(given, of_row(P, dict(given))), 1, None) if a[0] != "class"), ""


def shares(path):
    given, out = lines(path), [(k, digest(x)) for k, x in pieces.shares()]
    yield f"{len(given)} lines", given == out, [a[0] for a, b in zip(given, out) if a != b][:3]
    yield "control on the salt", any(a != (b[0], digest(b[1])) for a, b in zip(given, pieces.shares(bytes(64)))), ""


def refuses(call, *x):
    try:
        return not call(*x)
    except Abort:
        return True


def takes_no_false_drawn(module, make):
    """Whether Take refuses the parcels of a dealer that changes Drawn under a true tag, and takes those of the twin. No Load runs."""
    def under(change):
        true, load = module.make_store, groups.LoadDeal
        def bent(g, i, *x):
            store = true(g, i, *x)
            body = change(store[:-48])
            return body + groups.tag(g, i, body) + store[-16:]
        module.make_store, groups.LoadDeal = bent, lambda *_: None
        try:
            return refuses(make)
        finally:
            module.make_store, groups.LoadDeal = true, load
    return [under(flip(-1)), under(lambda x: x)] == [True, False]


def switched(file):
    """The stored file, whose row 0 adds at 3 offsets in 16 a vector that moves 28 places to an edge."""
    v = Centre(file, np.array([G // 2 * (p % 7 == 1 and p < 196) for p in range(256)]))
    row = bytes(598) + le(590, 2) + bytes(422)
    return bytes(128) + STORED[128:65536] + row + STORED[66558:225088] + b"".join(le(int(x) % 2**24, 3) for x in v) + STORED[225856:]


def rates(g, Install, Rate, Session):
    """A file that passes both sums of Rate fails on single trials, and seeds of zeros are refused."""
    poor = Install(g, switched(Install(g, STORED)))
    first, second, largest, _, verdict = Rate(g, poor, bytes([1] * 32))
    yield "Rate tests each trial", first <= 2**25 and second <= 2**46 and largest < 2**18 and not verdict, ""
    stored, zero = Install(g, STORED), np.zeros(256, np.int64)
    yield "Centre gives 0 at 0, and v0 of the stored file meets the size bound of Rate", not Centre(stored, zero).any() and Centre(stored, zero + G // 2).any() and abs(stored.v0).max() <= 2**17, ""
    for name, call in ("Rate", lambda x: Rate(g, poor, x)), ("a session", lambda x: Session(g, poor, [1], x, None)):
        yield name + " refuses a seed of zeros", [refuses(call, x) for x in (bytes(32), bytes(31) + b"\1")] == [True, False], ""


def own_matrix(job):
    """Key generation on a row with its own rho, and a control on the fresh bytes."""
    path, r = job
    P, given = row(r), [x for x in lines(path) if x[0].split()[0] == str(r)]
    make = {FIXED: fixed_set.make, PIECES: pieces.make}.get(P.kind, groups.make_by_deal if r == 215 else groups.make_by_rounds)

    def run(changed):
        sent = {}
        keys, stored = make(P, seeds(0, changed), lambda name, messages: sent.setdefault(name, messages))
        g = next(iter(keys.values())).g
        out = [("rho", g.pk[:32].hex()), ("public key", digest(g.pk)), ("gid", g.gid.hex()), ("stored", digest(b"".join(stored)))]
        marks = b"".join(H(b"mark", [x, le(n, 1)]) for x in sent["Keygen 0 from"] for n in range(1, 6))
        return [(f"{r} {a}", b) for a, b in out + [("marks", digest(marks))] * (P.kind == FIXED)]

    out = run(None)
    yield f"row {r}, {len(given)} lines", given == out, [a[0] for a, b in zip(given, out) if a != b][:3]
    yield f"row {r}, control on the bytes of the run", run("deal" if r == 215 else "run")[0] != given[0], ""
    if r == 215:
        yield f"row {r}, Take refuses a false Drawn", takes_no_false_drawn(groups, lambda: make(P, seeds(0), lambda *_: None)), ""
    if P.kind == PIECES:
        def ends(first=lambda reply, last: [], **test):
            try:
                return digest(b"".join(make(P, seeds(0), lambda *_: None, first, **test)[1]))
            except Abort as error:
                return f"{error}, party {error.party}" if error.party else str(error)
        twin = {}
        make(P, seeds(0, "run"), lambda name, messages: twin.setdefault(name, messages))
        x = twin["Keygen 0 from"][1]  # In round 1 the test of the own body alone refuses the own entry of another run.
        false = ends(lambda b, last: [last, b[1:], b + b"0", flip(9)(b), flip(-9)(b), flip(len(b) // 2)(b), b[:len(x)] + x + b[2 * len(x):]])
        yield f"row {r}, late and false replies are not taken", false == dict(given)[f"{r} stored"], false
        yield f"row {r}, control: the true reply is taken", ends(lambda b, last: [b]) == "taken", ""
        other = [twin[f"Keygen {n} from"][1] for n in range(8)]
        false = ends(ahead=lambda x: [*x[:-1], x[-1][1:], x[-1] + b"0", flip(0)(x[-1]), flip(-1)(x[-1]), *other[1:len(x)][-1:]])
        yield f"row {r}, late and false entries are not taken", false == dict(given)[f"{r} stored"], false
        yield f"row {r}, control: the true entry is taken, and so is one of another run in round 1", [ends(ahead=lambda x: x[-1:]), ends(ahead=lambda x: other[:1])] == ["taken"] * 2, ""
        def at(n, f, liars=(2,)): return {j: lambda name, body: f(body) if name == n else body for j in liars}
        def first(v): return put(0, le(v, 3))  # The first or the last value of the image is v, under a true digest.
        def last(v): return lambda b: put(len(b) - 35, le(2 * v + b[-35] % 2, 3))(b)
        named = [("V4", 2, at(4, flip(31))), ("V4", 3, at(4, flip(0), (5, 3))), ("V5", 2, at(7, flip(0))), ("V5", 2, at(7, flip(-1))), ("V5", 2, at(5, flip(0))),
                 ("V5", 4, at(7, flip(9), (4, 5))), *[("V5", 2, at("opening", f(q))) for f in (first, last)]]
        for where, tests in (" at the coordinator", True), ("", False):
            wrong = [(test, j) for test, j, x in named if ends(lies=x, tests=tests) != f"{test}{where}, party {j}"]
            yield f"row {r}, {len(named)} false coins and openings name their senders{where or ' at the parties'}", not wrong, wrong
        yield f"row {r}, a signed entry of a false length is not taken", {ends(lies=at(n, f)) for f, rounds in ((lambda b: b + b"0", range(1, 8)), (lambda b: b[1:], (1, 2, 3, 4, 5, 7))) for n in rounds} == {"not taken"}, ""
        yield f"row {r}, a false seed names nobody, and a value below q passes", ends(lies=at(2, flip(0))) == "V3" and all(len(ends(lies=at("opening", f(q - 1)))) == 64 for f in (first, last)), ""

        def end(call):
            try:
                call()
            except Abort as error:
                return f"{error}, party {error.party}" if error.party else str(error)
        listed = pieces.describe(P, [pieces.enrolment(seeds(0)("seed", i - 1, 0, 64)) for i in P.parties])
        wrong = [x for x in pieces.probes(listed, [twin[f"Keygen {n} from"] for n in range(8)], end) if x[0] != x[1]]
        yield f"row {r}, changed lists, records and descriptions end at their tests", not wrong, wrong[:3]
        def begins(fresh): return next(pieces.Run(listed, seeds(0)("seed", 0, 0, 64), fresh, {"marks": []}))
        yield f"row {r}, fresh bytes of zeros start no run", [refuses(begins, x) for x in (bytes(32), bytes(31) + b"\1")] == [True, False], ""
    if P.kind == FIXED:
        def starts(first, fresh={}):
            listed = {i: bytes([i]) * 32 for i in P.parties}
            description = fixed_set.describe(P, b"demo", [fixed_set.key_pair(x)[0] for x in (listed | first).values()])
            return fixed_set.KeyGen(description, listed | first, {i: bytes([i + 9]) * 32 for i in listed} | fresh)
        yield f"row {r}, a seed of zeros starts no run", [refuses(starts, x) for x in ({1: bytes(32)}, {})] == [True, False], ""
        yield f"row {r}, nor do fresh bytes of zeros or equal to the seed", all(refuses(lambda x: starts({}, {2: x}), x) for x in (bytes(32), bytes([2]) * 32)), ""
    keys, n = {FIXED: (fixed_set.identity, 32), PIECES: (pieces.enrolment, 64)}.get(P.kind, (groups.identity, 64))
    yield f"row {r}, a seed of zeros has no keys", [refuses(keys, x) for x in (bytes(n), bytes(n - 1) + b"\1")] == [True, False], ""


def work(job):
    name = Path(job[0]).name
    return list({"parts.txt": part, "keys.txt": own_matrix}[name](job) if name in ("parts.txt", "keys.txt") else (shares if name == "shares.txt" else whole)(job[0]))


if __name__ == "__main__":
    files = sys.argv[1:] or sorted(map(str, (Path(__file__).resolve().parents[1] / "vectors").glob("*.txt")), reverse=True)  # the longest jobs first
    jobs = [(f, r) for f in files for r in ([0, *NUMBERS] if f.endswith("parts.txt") else range(211, 217) if f.endswith("keys.txt") else [0])]
    good = bool(jobs)
    with Pool(4) as pool:
        for (path, _), results in zip(jobs, pool.imap(work, jobs)):
            for name, passed, note in results:
                good &= bool(passed)
                print(Path(path).name, name + ":", "pass" if passed else "FAIL", note or "", flush=True)
    sys.exit(not good)
