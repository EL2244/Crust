#!/usr/bin/env python3
"""Rime: a value from outside the process against snapshots (the rule on state reset), clause by clause.
Run: python3 randomness-rime-outside.py      (it imports code/rime/reference; about three minutes on six cores)

Party 1 is hit, and the coordinator and the other T - 1 signers are corrupt. The host of party 1 runs each step as a list of
acts, and the whole machine may be copied between any two acts. After a copy one line reads the old value g and the other a new
one, unless a line says otherwise. The source lies in memory, so both lines draw the same bytes, unless a line says "sound".
The application approves two messages. "Key": the adversary signed a message that nobody approved, for the verifier of the
package cryptography. "Named": it knew all challenges of a session before party 1 bound it."""
from _rime_hosts import *

RULE = {"commit": "request read draw run send", "reveal": "request take read test run keep send",
        "sign": "request take run keep send", "respond": "request take run send"}
STEP = {"reveal": sign.REVEAL, "sign": sign.SIGN, "respond": sign.RESPOND}


class Machine:
    def __init__(self, key, name, acts, x="g r", sound=False, r=None):
        self.s, self.seed, self.acts, self.x, self.r = Keeps(key.shares[1]), key.seeds[1], RULE | acts, x, r
        self.source, self.g = Source(name, generator=not sound), fresh(f"g/{name}", 16)

    def copy(self, tasks=(), g="new"):
        m = copy.copy(self)
        m.s, m.source = copy.copy(self.s), copy.copy(self.source)
        m.s.states, tasks = copy.deepcopy((self.s.states, tasks))
        m.g = self.g if g == "old" else fresh(self.g.hex() + g, 16)
        return m, tasks

    def offer(self): return self.s.offer(self.source(48))

    def task(self, step): return Record(step=step, at=0, out=None, g=None)

    def go(self, t, wire, upto=None):
        """Runs the acts of task t up to the given one. The request comes from the wire at the act request."""
        acts = self.acts[t.step].split()
        while t.at < (len(acts) if upto is None else upto):
            act, t.at = acts[t.at], t.at + 1
            if act == "request":
                t.request = wire
            elif act == "read":
                t.g = self.g
            elif act == "draw":
                t.x = {"g r": lambda: t.g + (self.r or self.source)(16), "g": lambda: t.g + bytes(16), "r": lambda: self.source(32)}[self.x]()
            elif act == "take":
                t.state = self.s.take(core.Reader(t.request), STEP[t.step])
            elif act == "test":
                if t.g != t.state.g:
                    self.s.states.pop(t.state.hd, None)
                    raise Abort("another value from outside")
            elif act == "run" and t.step == "commit":
                salt = core.HK(b"hedge", [self.seed, t.request[64:96], t.x], 32)
                t.reply = self.s.commit(t.request[:64] + salt + t.request[96:], self.source(48))
                self.s.states[t.request[:64]].g = t.g
            elif act == "again":  # a second read, under which the state is filed
                self.s.states[t.request[:64]].g = self.g
            elif act == "run":
                alone = copy.copy(self.s)
                alone.states = {t.state.hd: t.state}
                ask = (lambda *word: word[3] in (b"one", b"two"),) if t.step == "reveal" else ()
                t.reply, t.next = getattr(alone, t.step)(t.request, *ask), alone.states
            elif act == "keep":
                self.s.states |= t.next
            elif act == "send":
                t.out = t.reply
        return t.out

    def whole(self, step, request): return self.go(self.task(step), request)


def start(rule, seed):
    rule = dict(rule)
    key = born(rule.pop("byte", 1), rule.pop("T", 2), rule.pop("N", 3), seed)
    S, g = tuple(range(1, key.P.T + 1)), rule.pop("g", "new")
    m = Machine(key, seed, rule.pop("acts", {}), **rule)
    cheats = {i: Process(key.shares[i], Source(f"{seed}/{i}")) for i in S[1:]}
    co = sign.Session(key.g, {1: m.offer()} | {i: x.offer() for i, x in cheats.items()})
    co.first = co.commit_requests(dict.fromkeys(S, bytes(32)))
    co.theirs = {i: x.commit(co.first[i]) for i, x in cheats.items()}
    return key, S, g, m, cheats, co


def asks(co, cheats, reply, message):
    """The coordinator's record and the Reveal request to party 1. The corrupt signers reveal from a saved state."""
    co = copy.deepcopy(co)
    co.take_commitments({1: reply} | co.theirs)
    request, co.seeds = co.reveal_requests(b"", message), {}
    for i, x in cheats.items():
        saved = x.snapshot()
        co.seeds[i] = x.reveal(request[i])
        x.restore(saved)
    return co, request[1]


def answers(key, S, m, co, sd):
    co.asks = co.sign_requests({1: sd} | co.seeds)
    return bare(key, S[1:], co, 1, {k: (co.picks[k].c, z % q) for k, z in responses(co.P, m.whole("sign", co.asks[1])).items()})


def at_commit(rule, k, seed):
    """The copy comes after k acts of Commit (0: an idle process). Both lines get one request, then a message each."""
    key, S, g, a, cheats, co = start(rule, seed)
    t = a.task("commit")
    a.go(t, co.first[1], k)
    b, (u,) = a.copy([t], g)
    if g == "both":  # two restores that read one new value
        a, (t,) = a.copy([t], g)
    got = []
    for m, task, message in ((a, t, b"one"), (b, u, b"two")):
        c, request = asks(co, cheats, m.go(task, co.first[1]), message)
        got.append(answers(key, S, m, c, m.whole("reveal", request)))
    return forges(key, rest(key, S[1:], S), *got)


def at_reveal(rule, k, two, seed):
    """The copy comes after k acts of Reveal (0: a parked Commit). With two, a second request on the handle, for the other
    message, has run k acts as well, as far as it came. Each line goes on with another request where it can."""
    key, S, g, a, cheats, co = start(rule, seed)
    reply = a.whole("commit", co.first[1])
    (c1, r1), (c2, r2) = asks(co, cheats, reply, b"one"), asks(co, cheats, reply, b"two")
    t, t2 = a.task("reveal"), a.task("reveal")
    a.go(t, r1, k)
    if two and isinstance(outcome(a.go, t2, r2, k), str):
        two = False
    b, (u, u2) = a.copy([t, t2], g)
    one = answers(key, S, a, c1, a.go(t, r1))
    u = u2 if two else u
    sd = b.go(u, r2)
    if u.request == r1:
        same = answers(key, S, b, copy.deepcopy(c1), sd)
        equal = same.keys() == one.keys() and all((same[j][1] == one[j][1]).all() for j in one)
        return "one session, equal replies" if equal else "one session, OTHER replies"
    return forges(key, rest(key, S[1:], S), one, answers(key, S, b, c2, sd))


def early(rule, seed):
    """A parked Commit. The restored line runs Reveal up to its test. What has left or returned by then is used."""
    key, S, g, a, cheats, co = start(rule, seed)
    reply = a.whole("commit", co.first[1])
    (c1, r1), (c2, r2) = asks(co, cheats, reply, b"one"), asks(co, cheats, reply, b"two")
    b, _ = a.copy()
    u = b.task("reveal")
    b.go(u, r2, b.acts["reveal"].split().index("test"))
    if u.out:  # the seed has left, so the adversary forms the challenges of the other session before it is bound
        ahead = copy.deepcopy(c1)
        ahead.sign_requests({1: u.out} | ahead.seeds)
    sd = a.whole("reveal", r1)
    one = answers(key, S, a, c1, sd)
    if u.out:
        return "named" if [p and p.ctilde for p in ahead.picks] == [p and p.ctilde for p in c1.picks] else "not named"
    return forges(key, rest(key, S[1:], S), one, answers(key, S, b, c2, sd))


def second_start(rule, seed):
    """No copy. A second process of the party starts on the same bytes, beside the first or after it."""
    key, S, g, a, cheats, co = start(rule, seed)
    b = Machine(key, seed, {}, a.x, r=a.r)
    b.g = a.g if g == "old" else fresh("another machine", 16)
    assert b.offer() == co.m[1].hd
    got = []
    for m, message in ((a, b"one"), (b, b"two")):
        c, request = asks(co, cheats, m.whole("commit", co.first[1]), message)
        got.append(answers(key, S, m, c, m.whole("reveal", request)))
    return forges(key, rest(key, S[1:], S), *got)


def at_respond(rule, seed):
    """Suite 2 at 3 of 5. Copies after each number of acts of Respond ask for other attempts."""
    key, S, g, a, cheats, co = start(dict(rule, byte=2, T=3, N=5), seed)
    c, request = asks(co, cheats, a.whole("commit", co.first[1]), b"one")
    flags = np.flatnonzero(core.unpack(a.whole("sign", c.sign_requests({1: a.whole("reveal", request)} | c.seeds)[1]), 1))
    want = lambda part: c.m[1].hd + core.pack(np.isin(np.arange(key.P.K), part), 1)
    most = 0
    for k in range(len(a.acts["respond"].split())):
        line, _ = a.copy(g="old")
        t, sent = line.task("respond"), set()
        line.go(t, want(flags[:4]), k)
        for n, at in enumerate(range(0, len(flags), 4)):
            m, (u,) = line.copy([t], "old" if n == 0 else f"new/{n}")
            if not isinstance(out := outcome(m.go, u, want(flags[at:at + 4])), str):
                sent |= set(split(out, 3680))
        most = max(most, len(sent))
    return f"{len(flags)} flags, {most} responses"


def at_run(acts, k, step, seed):
    """Key generation at 2 of 2. The copy comes after k acts of the start (step 0) or of reply 1 or 3. From then on the corrupt
    party shows each line another entry. "Two views": both lines sent a message of one run string on different views."""
    seeds, acts = {i: fresh(f"{seed}/{i}") for i in (1, 2)}, {"start": "read draw run", "reply": "request take read test run"} | acts
    d = keygen.describe(suites.params(suites.suite_of(1), 2, 2), b"runs", [keygen.identity(s)[0] for s in seeds.values()])

    def go(m, t, wire, upto=None):
        todo = acts[t.step].split()
        while t.at < (len(todo) if upto is None else upto):
            act, t.at = todo[t.at], t.at + 1
            if act == "request":
                t.request = wire
            elif act == "read":
                t.g = m.g
            elif act == "draw":
                t.x = t.g + fresh("r", 16) if t.g else fresh("r")
            elif act == "take":
                t.run, m.run = m.run, None
            elif act == "test":
                core.require(t.g == t.run.g, "another value from outside")
            elif t.step == "start":
                m.run = keygen.Party(seeds[1], d, t.x)
                m.run.g, t.out = t.g, m.run.message()
            else:
                t.out, m.run = t.run.step(t.request), t.run
        return t.out

    task = lambda step: Record(step=step, at=0, g=None, out=None)
    a, t, cheat, co = Record(g=fresh("g", 16), run=None), task("start"), keygen.Party(seeds[2], d, fresh("cheat")), keygen.Coordinator(d)
    theirs, at = cheat.message(), max(step, 1)
    if step:
        mine = go(a, t, None)
        for _ in range(1, step):
            rs = co.replies({1: mine, 2: theirs})
            mine, theirs = go(a, task("reply"), rs[1]), cheat.step(rs[2])
        t = task("reply")
    size = keygen.entry_size(co.P, at, 1)
    other = lambda x: x[:size] + bytes([x[size] ^ 1]) + x[size + 1:]  # the first byte of the entry of party 2
    reply = step and co.replies({1: mine, 2: theirs})[1]
    go(a, t, reply, k)
    b, u = copy.deepcopy((a, t))
    b.g = fresh("new", 16)
    if not step:
        one, two = go(a, t, None), go(b, u, None)
        if one != two:
            return "two run strings"
        reply, t, u = co.replies({1: one, 2: theirs})[1], task("reply"), task("reply")
    go(a, t, reply), go(b, u, other(reply))
    return "equal" if a.run.views == b.run.views else "two views"


def run(jobs):
    with Pool(6) as pool:
        return pool.starmap(outcome, jobs, 1)


def short(r): return {True: "key", False: "no key"}.get(r, r).replace("refused (another value from outside)", "refused").replace("one session, equal replies", "equal")


if __name__ == "__main__":
    untested = "request take run keep send"
    rows = [("the hedge alone, sound source", {"x": "r", "sound": True, "acts": {"commit": "request draw run send", "reveal": untested}}),
            ("the hedge alone", {"x": "r", "acts": {"commit": "request draw run send", "reveal": untested}}),
            ("the rule", {}),
            ("the rule, bound sessions", {"byte": 129}),
            ("the rule, 3 of 5", {"T": 3, "N": 5}),
            ("dropped: g in the hedge", {"x": "r"}),
            ("dropped: one read for hedge and filing", {"acts": {"commit": "request read draw run again send"}}),
            ("dropped: the test at Reveal", {"acts": {"reveal": untested}}),
            ("dropped: the request whole before the read, at Reveal", {"acts": {"reveal": "read request take test run keep send"}}),
            ("dropped: the state taken before the read", {"acts": {"reveal": "request read take test run keep send"}}),
            ("dropped: the request whole before the read, at Commit", {"acts": {"commit": "read request draw run send"}}),
            ("dropped: the 16 drawn bytes", {"x": "g"}),
            ("premise dropped: the copy reads the old value", {"g": "old"})]
    seeds = "ab"
    print("Copies after 0, 1, ... acts of Commit | of Reveal | of two Reveals on one handle. 2 of 3 unless said, two keys an entry.")
    for words, rule in rows:
        acts = RULE | rule.get("acts", {})
        n, m = len(acts["commit"].split()), len(acts["reveal"].split())
        big = "T" in rule
        jobs = [(at_commit, rule, k) for k in range(n)] + [(at_reveal, rule, k, two) for two in (False, True) for k in range(m)]
        got = run([job + (s,) for job in jobs for s in seeds])
        cells = ["/".join(dict.fromkeys(short(r) for r in got[2 * i:2 * i + 2])) for i in range(len(jobs))]
        print(f"{words}: key in {sum(r is True for r in got)} of {len(got)}\n    " +
              " | ".join(", ".join(c) for c in (cells[:n], cells[n:n + m], cells[n + m:])), flush=True)
    three = lambda play, rule, *more: tally(run([(play, rule, *more, s) for s in "abc"]))
    print("\nA parked Commit, and the restored line stops before its test. Three keys a line.")
    print("dropped: no byte leaves before the test:", three(early, {"acts": {"reveal": "request take run send read test keep"}}))
    print("dropped: the state returns only after the test:", three(early, {"acts": {"reveal": "request take run keep read test send"}}))
    print("the same, if Sign tests g:", three(early, {"acts": {"reveal": "request take run keep read test send", "sign": "request take read test run keep send"}}))
    print("control, the rule:", three(early, {}))
    print("control, the reply is formed first, and state and reply wait for the test:", three(early, {"acts": {"reveal": "request take run read test keep send"}}))
    print("\nPremises. Three keys a line.")
    print("two restores of an idle process read one new value:", three(at_commit, {"g": "both"}, 0))
    print("a second process starts on the same bytes and reads the same value:", three(second_start, {"g": "old"}))
    print("control, it reads another value:", three(second_start, {}))
    print("the bytes of the Offer repeat under one value, and the 16 bytes are new:", three(second_start, {"g": "old", "r": Source("r")}))
    print("the same with the 16 bytes dropped:", three(second_start, {"g": "old", "x": "g"}))
    print("\nRuns. Copies after 0, 1, ... acts of the start | of reply 1 | of reply 3.")
    for words, acts in (("no value from outside", {"start": "draw run", "reply": "request take run"}), ("the rule", {}),
                        ("dropped: g in the 32 bytes", {"start": "draw read run"}), ("dropped: the test", {"reply": "request take run"}),
                        ("dropped: the reply whole before the read", {"reply": "read request take test run"})):
        n, m = len(acts.get("start", "1 2 3").split()), len(acts.get("reply", "1 2 3 4 5").split())
        print(f"{words}:", " | ".join(", ".join(map(short, run([(at_run, acts, k, step, "a") for k in range(m if step else n)]))) for step in (0, 1, 3)))
    print("\nSuite 2, the most responses that copies of one state send.")
    print("no test at Respond:", "; ".join(run([(at_respond, {}, s) for s in "abc"])))
    print("with the test:", "; ".join(run([(at_respond, {"acts": {"respond": "request take read test run send"}}, s) for s in "abc"])))
    print("with the read before the request:", "; ".join(run([(at_respond, {"acts": {"respond": "read request take test run send"}}, s) for s in "abc"])))
