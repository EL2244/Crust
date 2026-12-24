"""The logged form of proofs/glaze-lasting-copies.md, and the sealed form (gates, seals and strings) of ideas/test-hidden/glaze-lasting-hardened.md, wrapped around the model of _lasting_session.py.

Real: rules M1 to M3, L1 to L3 and resume of the logged form, and the tests, gates and seals of the sealed form, act on messages of a session with rows, digits and marks, at the sizes of that model.
As in the core, a start hashes its bytes with the own key and a count, and all draws of the session follow from the start and the nonces. Only Commit and Prove take bytes again.
Ideal: hashes, the dealt store, and a block of scalars modulo 8191. Commit fixes a nonce y, Score sends u + c y for a share u with no dither,
Prove tests the own score and opens the row u + m X at one place, and Answer sends y + c s under pair masks.
A set-up is its first and its last write. A process holds one string and one run, private parts are bound by a list of digests, replies of a step have one length, no step waits, and time does not show.
A copy shares the net, the store and, unless a play restores it, the log. A step of the logged form has three parts (take, compute, write), and a copy may fall between them.
"""
import ast
import copy

import numpy as np

from _inputs_kit import H, Net, Refused, flow, step, wire, xor
from _lasting_session import *

PR, DIGIT, KEY = 8191, ("multiply", "done", "accept"), b"signing key"
STEPS = "upload toss1 project toss2 early multiply program1 program2 toss3 lanes toss4 final done check accept commit_ reveal score prove answer".split()
PRIVATE, CAP = ("hand", "tags", "hidden"), 1024
SESSION = STEPS[:STEPS.index("commit_")] + ["start"]
CORE = set()


class Mine(set):
    """The rules of the wrapped model have rows in lasting_pool_toy.py, so only the new ones count here."""

    def add(m, x): return None if x in CORE else set.add(m, x)


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.met, n.reading, n.supply, n.seen, n.sealed, n.resume = Mine(), "count", lambda: n.rng.bytes(32), {}, {}, False
        n.after = n.inside = lambda p: None  # what the adversary does after a session, and after a take
        n.world = deal(n)
        for st in n.world[0]:
            st["root"], st["own"], st["s"] = n.rng.bytes(32), n.rng.bytes(32), int(n.rng.integers(PR))
        n.logs = [Log(n, st, i) for i, st in enumerate(n.world[0])]


def uses(net, rule): return net.met.add(rule) or rule not in net.drop
def log_tag(net, st, i, d): return H("log", st["root"], (KEY, i) if uses(net, "key and party in the tag") else 0, d)


class Log:
    def __init__(g, net, st, i):
        g.d = dict(count=0, setups=0, note=None, nodes=frozenset(), name=st["name"], marks=frozenset(), ver=0, open={})
        g.tag = log_tag(net, st, i, g.d)

    def save(g): return copy.deepcopy(g.d), g.tag
    def restore(g, x): g.d, g.tag = copy.deepcopy(x[0]), x[1]


def clone(p):
    q = copy.copy(p)
    q.__dict__ = {k: copy.copy(v) if isinstance(v, (dict, set, list)) else v for k, v in p.__dict__.items()}
    return q


class Core(Signer):
    sid, base, last = None, b"", None

    def __init__(s, net, i, corrupt=False, build=1):
        super().__init__(net, i, net.world[0][i], corrupt)
        s.build, s.blocks, s.approved, s.log = build, {}, {"m", "m'"}, net.logs[i]

    def gauss(s, w, n): return super().gauss(w, n)[::-1 if s.build == 2 and w == SY else 1]  # another build reads the same coins in another order
    def asked(s, m): return m in s.approved
    def hedge(s, name, request, x): return H("hedge", s.st["own"] if s.keeps("own key in the hedge") else b"", KEY, s.i, name, request, x)
    def row(s, b): return map(int, res(2, PR, "list", s.base, s.sid, b))  # the share u and the mask of its row, which List draws in the session

    def upload(s, **msg):
        """A process refuses the sid of its last pool."""
        out = super().upload(**msg)
        if out is not None and s.sid == s.last and not s.corrupt:
            s.at = None
            return s.net.refused.append((s.i, "upload", "last sid"))
        s.last = s.last if out is None else s.sid
        return out

    def block(s, b, state):
        if s.at != "ready" or s.blocks.get((s.sid, b), ("fresh",))[0] != state or s.st["marks"] & set(s.S):
            raise Refused("state")
        x, s.blocks[s.sid, b] = s.blocks.get((s.sid, b)), ("spent",)
        return x

    @step("b")
    def commit_(s, b):
        s.block(b, "fresh")
        y, salt = int(s.net.rng.integers(PR)), s.fresh()
        s.blocks[s.sid, b], s.nonce_ = ("committed", y, salt), y
        return H("cm", y, salt)

    @step("b", "cms", "m")
    def reveal(s, b, cms, m):
        if not s.asked(m):
            raise Refused("approval")  # in the core this refusal changes nothing
        _, y, salt = s.block(b, "committed")
        if cms.get(s.i) != H("cm", y, salt):
            raise Refused("content")
        s.blocks[s.sid, b] = "bound", y, None, H("content", s.dg, b, cms, m)
        return salt

    @step("b", "c")
    def score(s, b, c):
        (_, y, _, content), (u, _) = s.block(b, "bound"), s.row(b)
        s.blocks[s.sid, b] = "scored", y, c, content, (u + c * y) % PR
        return (u + c * y) % PR

    @step("b", "scores")
    def prove(s, b, scores):
        """One opening hides the row, and two openings at different places show it."""
        x, (u, m) = s.block(b, "scored"), s.row(b)
        if scores.get(s.i) != x[4]:
            raise Refused("own score")
        s.blocks[s.sid, b], place = ("proved",) + x[1:], 1 + int(s.net.rng.integers(PR - 1))
        return place, (u + m * place) % PR

    @step("b")
    def answer(s, b):
        _, y, c, content, _ = s.block(b, "proved")
        return int(y + c * s.st["s"] + s.zs(1, PR, "mask", content, c)[0]) % PR

    @step("calls")
    def several(s, calls):
        """A round with more than one call."""
        s.need(a_block_once_in_a_round=len({m["b"] for _, m in calls}) == len(calls))
        out = [getattr(Core, name)(s, **m) for name, m in calls]
        if None in out:
            raise Refused("call")
        return out

    @step("b")
    def retire(s, b):
        s.blocks[s.sid, b] = ("spent",)
        return True

    def plain(s, name, msg, coins=None, count=0):
        """One call of the wrapped model, on the name and marks of the log. With no coins a call that takes bytes reads the source."""
        if not s.sound():
            return s.no("tag of the log")
        if not s.named():
            return s.no("name read")
        s.st, s.disk, source = dict(s.st, marks=set(s.log.d["marks"])), set(), s.net.rng
        if name == "start":
            seed = s.hedge(name, (msg, count if s.keeps("count of the core") else 0), coins or s.net.supply())
        elif name in SESSION:
            seed = H("draws", s.base, msg.get("nonces") if name == "upload" else s.sid, name)
        else:
            seed = s.hedge(name, (s.sid, msg), coins or s.net.supply())
        s.net.rng = np.random.default_rng(list(H("stream", seed)))
        try:
            out = getattr(Core, name)(s, **msg)
        finally:
            s.net.rng = source
        if name == "start" and out is not None:
            s.base = seed
        return out

    def named(s): return not s.keeps("name read") or s.log.d["name"] == s.st["name"]

    def mark(s, ver, marks, new):
        """The write of marks. If the version has moved, the act starts again from the read, and the tests give the same verdicts."""
        if not s.sound():
            return s.no("tag of the log")
        if not s.named():
            return s.no("name read")
        if s.keeps("version") and (s.log.d["ver"], s.log.d["marks"]) != (ver, marks) and s.log.d["marks"] & set(s.S):
            return s.no("version")
        s.put(marks=(s.log.d["marks"] if s.keeps("version") else marks) | new, ver=s.log.d["ver"] + 1)
        return True

    def drop(s):
        if not s.sound():
            return s.no("tag of the log")
        s.put(name=None, marks=frozenset(), ver=s.log.d["ver"] + 1, open={} if s.keeps("drop closes entries") else s.log.d["open"])

    def setup(s, first=None):
        """The first write of a set-up. The run is noted by its first node, or with no node by a new count of starts."""
        d = s.log.d
        if not s.sound():
            return s.no("tag of the log")
        if d["setups"] >= CAP or d["name"] is not None:
            return s.no("first write")
        if first is not None and s.keeps("first nodes kept") and first in d["nodes"]:
            return s.no("first nodes kept")
        s.run = first or d["count"] + 1
        s.put(setups=d["setups"] + 1, note=s.run, **(dict(nodes=d["nodes"] | {first}) if first else dict(count=s.run)))
        return True

    def sound(s): return not s.keeps("tag of the log") or s.log.tag == log_tag(s.net, s.st, s.i, s.log.d)  # each act that reads the log tests this first

    def stand(s, name):
        """The last write of a set-up."""
        if not s.sound():
            return s.no("tag of the log")
        if s.keeps("tests at the last write") and (s.log.d["note"] != s.run or s.log.d["name"] is not None):
            return s.no("tests at the last write")
        s.put(name=name, note=None if s.keeps("note cleared") else s.run)
        return True

    def put(s, **x):
        s.log.d.update(x)
        s.log.tag = log_tag(s.net, s.st, s.i, s.log.d)

    def no(s, rule):
        s.net.refused.append((s.i, "", rule))
        s.at = s.job = None


class Logged(Core):
    job = num = n = h = v = None

    def no(s, rule):
        """A refusal that reads the log or the caller. The process erases its values, and so takes no further request."""
        at = s.at
        super().no(rule)
        if s.keeps("erased at a refusal"):
            s.num = s.n = s.h = s.v = None
            s.base, s.blocks = b"", {}
        else:
            s.at = at

    def new(s):
        """Plays reuse objects, so a start or a resume first clears what an earlier run left."""
        if s.keeps("a start is a new process"):
            s.at, s.job, s.sid, s.base, s.blocks = None, None, None, b"", {}

    def entry(s): return s.log.d["open"].get(s.num, (None, None))[:2]
    def move(s): s.put(open=s.log.d["open"] | {s.num: (s.n, s.h) + s.log.d["open"].get(s.num, (0, 0, s.build, None))[2:]})

    def asked(s, m): return s.keeps("no second ask") or m in s.approved  # a call takes its approval from the test before the take or the replay

    def root(s, c, build, task, r):
        """v and the first value of the chain."""
        cv, ch = c if s.keeps("count in v") else 0, c if s.keeps("count in the chain") else 0
        return H("root", s.st["root"] if s.keeps("root key") else b"", KEY, s.i, cv, build, r), H("chain", ch, task, build, r)

    def admit(s, name, msg):
        """The tests before the write of a take."""
        if name != "start" and s.h is None:
            return s.net.refused.append((s.i, name, "erased at a refusal"))
        if any(x == "reveal" and m.get("m") not in s.approved for x, m in (msg["calls"] if name == "several" else [(name, msg)])):
            return s.net.refused.append((s.i, name, "approval"))
        if name != "start" and s.job is not None and s.keeps("one call at a time"):
            return s.net.refused.append((s.i, "", "one call at a time"))
        return s.sound() or s.no("tag of the log")

    def take(s, name, msg):
        if not s.admit(name, msg):
            return None
        if name == "start":
            s.new()
            d, r = s.log.d, s.net.supply()
            s.num, s.n = d["count"] + 1, 1
            s.v, s.h = s.root(s.num, s.build, msg, r)
            s.put(count=s.num, open=d["open"] | {s.num: (1, s.h, s.build, r if s.net.resume else None)})
        else:
            if s.keeps("take") and s.entry() != (s.n, s.h):
                return s.no("take")
            s.n, s.h = s.n + 1, H("chain", s.h, name, msg)
            s.move()
        s.job = name, msg
        return True

    def compute(s):
        (name, msg), before = s.job, len(s.net.refused)
        ver, marks = s.log.d["ver"], s.log.d["marks"]
        out = s.plain(name, msg, H("coins", s.v, s.h) if s.keeps("coins from the chain") else None, s.num)
        if any(x[2] == "approval" for x in s.net.refused[before:]) and s.keeps("end on the caller"):
            s.no("end on the caller")
        if s.job is not None:  # a refusal on log or caller has cleared it
            s.job = name, out, ver, marks, s.st["marks"] - marks

    def write(s):
        if s.job is None:
            return None
        (name, out, ver, marks, new), s.job = s.job, None
        if name in DIGIT:
            if not s.sound():
                return s.no("tag of the log")
            if s.keeps("entry in the write of marks") and s.keeps("take") and s.entry() != (s.n, s.h):
                return s.no("entry in the write of marks")
            if not s.mark(ver, marks, new):
                return None
        return out

    def call(s, name, msg):
        msg = wire(msg)
        if name != "start" and not s.keeps("take before keys"):
            if not s.admit(name, msg):
                return None
            h, s.h, s.job = s.h, H("chain", s.h, name, msg), (name, msg)
            s.compute()
            if s.job is None:
                return None
            job, s.job, s.h = s.job, None, h
            s.job = job if s.take(name, msg) else None
        elif s.take(name, msg):
            s.net.inside(s)
            s.compute()
        else:
            return None
        return s.write()

    def start(s, **msg): return s.call("start", msg)
    def retire(s, b): return s.call("retire", dict(b=b)) if s.keeps("words of the caller are taken") else s.plain("retire", dict(b=b))

    def resume(s, c, requests):
        """A new process runs the requests of an open entry again and sends the last reply."""
        s.new()
        if not s.sound():
            return s.no("tag of the log")
        e, requests = s.log.d["open"].get(c), wire(requests)
        if e is None or e[3] is None or not s.named():
            return s.no("entry")
        s.num, (s.v, h) = c, s.root(c, e[2], requests[0][1], e[3])
        chain = [h]
        for name, msg in requests[1:]:
            chain.append(H("chain", chain[-1], name, msg))
        for rule, ok in (("chain before replay", (len(chain), chain[-1]) == e[:2]), ("build", e[2] == s.build), ("marks at resume", not s.log.d["marks"] & set(requests[0][1]["S"])),
                         ("approvals at resume", all(m["m"] in s.approved for y, k in requests for x, m in (k["calls"] if y == "several" else [(y, k)]) if x == "reveal"))):
            if s.keeps(rule) and not ok:
                return s.no(rule)
        for s.n, (s.h, s.job) in enumerate(zip(chain, requests), 1):
            s.compute()
            if s.job is None:
                return None  # a refusal on log or caller has ended the process
            (name, out, ver, marks, new), s.job, last = s.job, None, s.n == len(chain)
            if name in DIGIT and s.keeps("marks written at resume") and (last or s.keeps("each call writes at resume")):
                if s.entry() != e[:2] or not s.mark(ver, marks, new):
                    return s.no("entry")
            if out is None and not last and (name in DIGIT or name in SESSION or s.at is None):
                return s.no("replay")  # a refusal in the session ends the run, and one on a block goes on, as in the first run
        return out


def enc(x):
    if isinstance(x, np.ndarray):
        return ("a", x.shape, [enc(y) for y in x.flat])
    if isinstance(x, dict):
        return ("d", [(k, enc(v)) for k, v in sorted(x.items())])
    if isinstance(x, (list, tuple)):
        return ("l" if isinstance(x, list) else "t", [enc(y) for y in x])
    if isinstance(x, bytes):
        return ("b", x.hex())
    return ("s", x) if isinstance(x, (str, bool)) else ("i", "%024x" % (int(x) + 2**90))


def dec(e):
    k, x = e[0], e[-1]
    if k in "adlt":
        return {"a": lambda: O(dec(y) for y in x).reshape(e[1]), "d": lambda: {a: dec(b) for a, b in x}, "l": lambda: [dec(y) for y in x], "t": lambda: tuple(dec(y) for y in x)}[k]()
    return bytes.fromhex(x) if k == "b" else x if k == "s" else int(x, 16) - 2**90


def read(raw):
    try:
        return dec(ast.literal_eval(raw.decode().strip())) if raw.startswith(b"('") else None
    except (ValueError, SyntaxError, UnicodeError):
        return None


def node(net, parent, r, name, common, root): return H("node", parent, r, H("common", name, common), root if uses(net, "root in the node") else 0)
def total(xs): return functools.reduce(xor, xs, bytes(32))
def stream(S, tau, i, K, size): return flow(size, "seal", KEY, S, tau, i, K)


def gate(net, st, tau, j, i):
    """The gate of j for i, from the store of either end."""
    k = st["k"][j] if j in st["k"] else st["k"][i]
    tau, ends = tau if uses(net, "gate names the node") else 0, (j, i) if uses(net, "gate names both ends") else (0, 0)
    return H("gate", H("link key", k, KEY, min(i, j), max(i, j)), tau, *ends)


SEALS = dict(check="seal at Check", score="seal at Score", toss1="seal at toss 1", toss2="seal at toss 2", program2="seal in the program", answer="seal at Answer")


class Sealed(Core):
    spent = frozenset()

    def draw(s, count=0):
        x = flow(64, "string", s.st["root"] if s.keeps("root key in the string") else b"", KEY, s.i, count, s.build if s.keeps("build in the string") else 0, s.net.supply())
        s.v, s.u = x[:32], x[32:]
        s.new()
        return s.u

    def new(s):
        """A process holds one string and one run, so a draw or a first request ends the open run."""
        s.r, s.tau, s.up, s.at, s.job, s.mute = 0, None, None, None, None, False
        if s.keeps("a string starts a new pool"):
            s.sid, s.base, s.blocks = None, b"", {}

    def round(s, **q): return s.finish() if s.begin(**q) else None

    @step("r", "K", "name", "common", "root", "part", "path")
    def begin(s, r, K, name, common, root, part, path):
        first = (r, name) == (0, "start")  # a first request opens a new run, so it meets no test on the rounds of another run
        first or s.need(calls_end_first=s.job is None, silent_for_good=not s.mute, one_request_for_a_round=r != s.r - 1)
        if not first and (r not in (s.r, s.r - 1) or name == "start" or r == 0) or not s.sound():
            raise Refused("round")
        if first:
            s.need(own_string=common["strings"].get(s.i) == s.u and sorted(common["strings"]) == common["S"], unspent_string=s.u not in s.spent)
            s.spent |= {s.u}
            s.new()
        up = s.tau if r == s.r else s.up  # a second request for a round hangs on the node before, and the state of the core stays
        if not first:
            s.need(test_of_gates=lambda: K == total(gate(s.net, s.st, up, j, s.i) for j in s.o), path_to_the_root=lambda: root == H("root", path) and path.get(s.i) == H("part", part))
        s.r, s.up, s.tau, ver, marks = r + 1, up, node(s.net, up, r, name, common, root), s.log.d["ver"], s.log.d["marks"]
        msg = {k: v for k, v in common.items() if k != "strings"} | part
        out = s.plain(name, msg, H("coins", s.v, s.tau) if s.keeps("coins from the node") else None)
        s.job = name, out, ver, marks, s.st["marks"] - marks
        return True

    def finish(s):
        (name, out, ver, marks, new), s.job, s.mute = s.job, None, True
        if name in DIGIT and s.keeps("marks at a run") and not s.mark(ver, marks, new):
            return None
        if out is None and (s.keeps("silence") or name != "score"):
            return None
        s.mute = False
        raw = bytes(len(repr(enc(0)))) if out is None else repr(enc(out)).encode()
        K = total(gate(s.net, s.st, s.tau, j, s.i) for j in s.o)
        return {h: gate(s.net, s.st, s.tau, s.i, h) for h in s.o}, xor(raw, stream(s.S, s.tau, s.i, K, len(raw))) if name not in SEALS or s.keeps(SEALS[name]) else raw


for name in STEPS + ["several"]:
    setattr(Logged, name, lambda s, name=name, **msg: s.call(name, msg))
