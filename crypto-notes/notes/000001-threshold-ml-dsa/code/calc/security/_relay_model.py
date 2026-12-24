"""Simplex's views on links with a delay and an uplink rate, and rules for spreading lists. Used by attacks-relay-rules.py.

N = 3f + 1 validators, quorum T = N - f, time in microseconds. Blocks are empty, signatures have their true size and cost no time,
and nothing is lost. An uplink sends votes and short messages first and lists on what is left. Downlinks have no limit.
The voter keeps rules (a) to (c) of proofs/list-limits.md. It enters a view on a certificate of the view below, also by a jump,
votes for a proposal once it holds the parent's notarization and each nullification between, keeps early votes, finalizes late
notarizations too, and nullifies after 1 s with no proposal or 1.5 s in the view. No leader shows two blocks, so a subject is a kind and a view.
The cheaters are one adversary, which sees what reaches any of them and sends on their links.
"""
import heapq
import random
from collections import defaultdict, deque

MS, NOTARIZE, NULLIFY, FINALIZE = 1000, "notarize", "nullify", "finalize"
SHORT = 100  # bytes of an announcement or an ask


class Net:
    def __init__(n, size, rule, adversary, bad, delay, mbit=1000, sig=3309, jitter=0, turns=None, skip=False, seed=1):
        n.size, n.f, n.bad, n.delay, n.mbit, n.sig, n.jitter, n.turns, n.skip, n.seed = size, (size - 1) // 3, bad, delay, mbit, sig, jitter, turns, skip, seed
        n.T, n.rng, n.now, n.events, n.count = size - n.f, random.Random(seed), 0, [], 0
        n.good, n.busy, n.low, n.waking, n.last = [i for i in range(size) if i not in bad], [0] * size, [deque() for _ in range(size)], set(), {}
        n.list_bytes, n.longest, n.proposed, n.hold_back = defaultdict(int), 0, {}, None
        n.adversary = adversary(n)
        n.v = {i: rule(n, i) for i in n.good}

    def leader(n, view): return n.turns[view % len(n.turns)] if n.turns else random.Random(n.seed * 10**9 + view).randrange(n.size)
    def votes_size(n, count): return (n.size + 7) // 8 + (n.sig if n.sig < 100 else count * n.sig)  # BLS votes add up to one

    def at(n, time, act, *a):
        n.count += 1
        heapq.heappush(n.events, (time, n.count, act, a))

    def send(n, i, j, size, *m):
        """A short message or a vote leaves at once. Links keep their order, unless the network holds the message back."""
        n.busy[i] = max(n.now, n.busy[i]) + size * 8 // n.mbit
        if not (n.hold_back and n.hold_back(i, j, m)):
            n.last[i, j] = max(n.last.get((i, j), 0), n.busy[i] + n.delay(i, j) + n.rng.randint(-n.jitter, n.jitter))
            n.at(n.last[i, j], n.deliver, i, j, m, n.busy[i])

    def deliver(n, i, j, m, left):
        if i in n.v and j in n.v:
            n.longest = max(n.longest, n.now - left)
        n.v.get(j, n.adversary).take(i, j, *m)

    def queue(n, i, j, make):
        """Votes of a list wait for a free uplink. make() gives the message when its turn comes, or None if it is dropped."""
        n.low[i].append((j, make))
        if i not in n.waking:
            n.pump(i)

    def pump(n, i):
        n.waking.discard(i)
        while n.low[i] and n.busy[i] <= n.now:
            j, make = n.low[i].popleft()
            if m := make():
                n.list_bytes[i, n.now // (100 * MS)] += n.votes_size(len(m[-1]))
                n.send(i, j, n.votes_size(len(m[-1])), *m)
        if n.low[i]:
            n.waking.add(i)
            n.at(n.busy[i], n.pump, i)

    def run(n, seconds):
        for x in [*n.v.values(), n.adversary]:
            x.enter(1)
        while n.events and n.events[0][0] <= seconds * 10**6:
            n.now, _, act, a = heapq.heappop(n.events)
            act(*a)
        return n


class Voter:
    """The engine. Each subclass is a rule for the certificates that it sends."""

    def __init__(s, n, i):
        s.n, s.i, s.view, s.final = n, i, 0, 0
        s.votes, s.held, s.when, s.cast, s.parent = defaultdict(set), {(NOTARIZE, 0): ()}, {}, set(), {}
        s.peers, s.heard, s.heard_final = [j for j in range(n.size) if j != i], defaultdict(set), defaultdict(int)

    def lacks(s, kind, view): return (kind, view) not in s.held and s.final < view
    def announced(s, j, kind, view): return j in s.heard[kind, view] or s.heard_final[j] >= view

    def vote(s, kind, view, parent=None):
        s.cast.add((kind, view))
        for j in s.peers:
            s.n.send(s.i, j, s.n.sig, "vote", kind, view, parent)
        s.count(kind, view, {s.i})

    def count(s, kind, view, signers):
        got = s.votes[kind, view]
        got |= signers
        if len(got) >= s.n.T and (kind, view) not in s.held:
            s.hold(kind, view, frozenset(sorted(got)[:s.n.T]))

    def hold(s, kind, view, signers):
        s.held[kind, view], s.when[kind, view] = signers, s.n.now
        if kind == FINALIZE:
            s.final = max(s.final, view)
        s.spread(kind, view, signers)
        if kind == NOTARIZE and (NULLIFY, view) not in s.cast:
            s.vote(FINALIZE, view)
        s.enter(view + 1)
        s.consider()

    def enter(s, view):
        if view > s.view:
            s.view = view
            s.n.at(s.n.now + 1000 * MS, s.timer, view, True)
            s.n.at(s.n.now + 1500 * MS, s.timer, view, False)
            if s.n.skip and s.n.leader(view) in s.votes[NULLIFY, view]:
                s.timer(view, False)
            s.consider()

    def timer(s, view, for_leader):
        if view == s.view and (NULLIFY, view) not in s.cast and not (for_leader and view in s.parent):
            s.vote(NULLIFY, view)

    def best_parent(s, view):
        for p in range(view - 1, -1, -1):
            if (NOTARIZE, p) in s.held or p == s.final:
                return p
            if (NULLIFY, p) not in s.held:
                return None

    def consider(s):
        view = s.view
        if (NOTARIZE, view) in s.cast or (NULLIFY, view) in s.cast:
            return
        if s.n.leader(view) == s.i:
            if (p := s.best_parent(view)) is not None:
                s.parent[view], s.n.proposed[view] = p, s.n.now
                s.vote(NOTARIZE, view, p)
        elif (p := s.parent.get(view)) is not None and ((NOTARIZE, p) in s.held or p == s.final) and all((NULLIFY, u) in s.held for u in range(p + 1, view)):
            s.vote(NOTARIZE, view)

    def take(s, j, _, what, kind, view, body):
        if what == "vote":
            if body is not None and j == s.n.leader(view):
                s.parent[view] = body
            s.count(kind, view, {j})
            if s.n.skip and (kind, view, j) == (NULLIFY, s.view, s.n.leader(view)):
                s.timer(view, False)
            s.consider()
        elif what == "votes":
            s.count(kind, view, body)
            s.given(j, kind, view, body)
        elif what == "have":
            s.announcement(j, kind, view, body)
            s.heard[kind, view].add(j)
            if kind == FINALIZE:
                s.heard_final[j] = max(s.heard_final[j], view)
        elif what == "ask":
            s.ask(j, kind, view, body)

    def announce(s, kind, view, signers):
        for j in s.peers:
            s.n.send(s.i, j, SHORT, "have", kind, view, signers)

    def give(s, j, kind, view, signers, unless=lambda: False): s.n.queue(s.i, j, lambda: None if unless() else ("votes", kind, view, signers))
    def shuffled(s): return s.n.rng.sample(s.peers, len(s.peers))
    def announcement(s, j, kind, view, signers): pass
    def given(s, j, kind, view, signers): pass


class Whole(Voter):
    """Plain Simplex: each certificate goes whole to all peers."""

    def spread(s, kind, view, signers):
        for j in s.shuffled():
            s.give(j, kind, view, signers)


class Knowing(Voter):
    """The best case for lists: a holder knows which peers are near and what each lacks, and sends just that."""

    def spread(s, kind, view, signers):
        for j in (x for x in s.n.v.values() if x is not s and s.n.delay(x.i, s.i) < 1000 * MS):
            s.n.queue(s.i, j.i, lambda j=j: ("votes", kind, view, signers - j.votes[kind, view]) if j.lacks(kind, view) else None)


class Waiting(Voter):
    """Announce, hold each copy for 100 ms, and drop it if the peer announces the same list."""

    def wait(s, j): return 100 * MS

    def spread(s, kind, view, signers):
        s.announce(kind, view, signers)
        for j in s.shuffled():
            s.n.at(s.n.now + s.wait(j), s.give, j, kind, view, signers, lambda j=j: s.announced(j, kind, view))


class Learning(Waiting):
    """The wait is the longest of the peer's last 64 lags plus 30 ms, between 0.1 and 1 s. A lag runs from the own announcement to the peer's."""

    def __init__(s, n, i):
        super().__init__(n, i)
        s.lags = defaultdict(lambda: deque([0], 64))

    def wait(s, j): return min(1000 * MS, max(100 * MS, max(s.lags[j]) + 30 * MS))

    def spread(s, kind, view, signers):
        for j in s.heard[kind, view]:
            s.lags[j].append(0)
        super().spread(kind, view, signers)

    def announcement(s, j, kind, view, signers):
        if (kind, view) in s.when:
            s.lags[j].append(s.n.now - s.when[kind, view])


class Pulling(Voter):
    """Announce the signers. A peer that lacks the list asks one announcer for the missing votes, and the next after 200 ms. A holder answers up to "tries" asks of a peer."""
    tries = 1

    def __init__(s, n, i):
        super().__init__(n, i)
        s.offers, s.asking, s.served = defaultdict(deque), set(), defaultdict(int)

    def spread(s, kind, view, signers): s.announce(kind, view, signers)

    def announcement(s, j, kind, view, signers):
        s.offers[kind, view].append((j, signers))
        if (kind, view) not in s.asking:
            s.pull(kind, view)

    def pull(s, kind, view):
        s.asking.discard((kind, view))
        if s.lacks(kind, view) and s.offers[kind, view]:
            j, signers = s.offers[kind, view].popleft()
            s.asking.add((kind, view))
            s.n.send(s.i, j, SHORT, "ask", kind, view, frozenset(s.votes[kind, view]))
            s.n.at(s.n.now + 200 * MS, s.pull, kind, view)

    def ask(s, j, kind, view, has):
        if (kind, view) in s.held and s.served[j, kind, view] < s.tries:
            s.served[j, kind, view] += 1
            s.give(j, kind, view, s.held[kind, view] - has)


class Asking(Voter):
    """Announce, let the peer ask each announcer, and serve the whole list once, the highest view first. With limit, a list leaves toward a peer at most once in a round trip."""
    limit = False

    def __init__(s, n, i):
        super().__init__(n, i)
        s.open, s.served, s.rest = defaultdict(list), set(), defaultdict(int)

    def spread(s, kind, view, signers): s.announce(kind, view, signers)

    def announcement(s, j, kind, view, signers):
        if s.lacks(kind, view):
            s.n.send(s.i, j, SHORT, "ask", kind, view, None)

    def ask(s, j, kind, view, _):
        if (kind, view) in s.held and (j, kind, view) not in s.served:
            s.served.add((j, kind, view))
            heapq.heappush(s.open[j], (-view, kind, s.n.now - s.when[kind, view]))
            s.serve(j)

    def serve(s, j):
        while s.open[j] and s.rest[j] <= s.n.now:
            view, kind, trip = heapq.heappop(s.open[j])
            if not s.announced(j, kind, -view):
                s.give(j, kind, -view, s.held[kind, -view])
                if s.limit:
                    s.rest[j] = s.n.now + trip
                    s.n.at(s.rest[j], s.serve, j)


class Relaying(Voter):
    """Relay sets, with the three rules of proofs/list-limits.md and a grace of 25 ms."""

    def __init__(s, n, i):
        super().__init__(n, i)
        marks = [x for x in (0, 1, 3, 7, 12, 20, 30, 44) if 2 * x < n.size]
        s.set_of = lambda a: [(a + x) % n.size for x in marks]
        s.mine = {(i - x) % n.size for x in marks}
        s.b = max(c for c in range(len(marks) + 1) if sum(len(marks) - e for e in range(c)) <= n.f)
        s.askers, s.fed, s.due = defaultdict(dict), defaultdict(set), set()

    def spread(s, kind, view, signers):
        s.announce(kind, view, signers)
        for j in list(s.askers[kind, view]):
            s.answer(j, kind, view)

    def later(s, kind, view):
        if s.lacks(kind, view) and (kind, view) not in s.due:
            s.due.add((kind, view))
            s.n.at(s.n.now + 25 * MS, s.request, kind, view)

    def request(s, kind, view):
        s.due.discard((kind, view))
        for j in s.peers if s.lacks(kind, view) else ():
            s.n.send(s.i, j, SHORT, "ask", kind, view, frozenset(s.votes[kind, view]))

    def announcement(s, j, kind, view, signers):
        s.askers[kind, view].pop(j, None)
        if not s.heard[kind, view]:
            s.later(kind, view)

    def given(s, j, kind, view, signers):
        s.later(kind, view)
        for x in list(s.askers[kind, view]) if signers & s.mine else ():
            s.answer(x, kind, view)

    def ask(s, j, kind, view, has):
        s.askers[kind, view][j] = s.askers[kind, view].get(j, frozenset()) | has
        s.answer(j, kind, view)

    def answer(s, j, kind, view):
        has, held = s.askers[kind, view][j], s.held.get((kind, view))
        out = (s.votes[kind, view] & s.mine) - has
        if held:
            feed = defaultdict(set)
            for signer in held - has - s.fed[kind, view]:
                for x in s.set_of(signer):
                    feed[x].add(signer)
            s.fed[kind, view] |= held - has
            for x in feed.keys() - {s.i}:
                s.give(x, kind, view, feed[x])
            if s.n.T - len(has) <= s.b:
                out |= held - has
        if out:
            s.askers[kind, view][j] = has | out
            s.give(j, kind, view, out)


class Single(Voter):
    """Have, pull and give for single votes. A peer pulls what it lacks from each announcer. A holder gives one vote at a time at a rate for each peer, ends the pull that it began, and then takes the highest view."""
    rate = 40_000  # bytes a second

    def __init__(s, n, i):
        super().__init__(n, i)
        s.open, s.begun, s.active = defaultdict(list), defaultdict(list), set()

    def spread(s, kind, view, signers): s.announce(kind, view, signers)

    def announcement(s, j, kind, view, signers):
        if s.lacks(kind, view):
            s.n.send(s.i, j, SHORT, "ask", kind, view, signers - s.votes[kind, view])

    def ask(s, j, kind, view, wanted):
        heapq.heappush(s.open[j], (-view, kind, s.n.rng.sample(sorted(wanted), len(wanted))))
        if j not in s.active:
            s.next(j)

    def next(s, j):
        s.active.discard(j)
        while not s.begun[j] and s.open[j]:
            view, kind, wanted = heapq.heappop(s.open[j])
            s.begun[j] = [(kind, -view, x) for x in wanted]
            if s.announced(j, kind, -view):
                s.begun[j] = []
        if s.begun[j]:
            kind, view, x = s.begun[j].pop()
            s.give(j, kind, view, {x})
            if s.announced(j, kind, view):
                s.begun[j] = []
            s.active.add(j)
            s.n.at(s.n.now + s.n.sig * 10**6 // s.rate, s.next, j)


class Adversary(Voter):
    """All cheaters. They follow the views, send no certificate, and choose who gets each proposal and vote. Each method below is a choice that a play may change."""

    def __init__(s, n): super().__init__(n, None)
    def shown(s, view): return s.n.good
    def voted(s, kind, view): return s.n.good
    def ready(s, kind, view): return True
    def spread(s, kind, view, signers): pass
    def timer(s, view, for_leader): pass
    def ask(s, *a): pass

    def vote(s, kind, view, parent=None):
        s.cast.add((kind, view))
        for i in s.n.bad:
            first = parent is not None and i == s.n.leader(view)
            for j in s.shown(view) if first else s.voted(kind, view):
                s.n.send(i, j, s.n.sig, "vote", kind, view, parent if first else None)
        s.count(kind, view, set(s.n.bad))

    def hold(s, kind, view, signers):
        s.held[kind, view] = signers
        s.final = max(s.final, view) if kind == FINALIZE else s.final
        s.spread(kind, view, signers)
        s.enter(view + 1)

    def consider(s):
        for view in (s.view - 1, s.view):
            if (NOTARIZE, view) in s.held and (FINALIZE, view) not in s.cast and view and s.ready(FINALIZE, view):
                s.vote(FINALIZE, view)
            if s.votes[NULLIFY, view + 1] and (NULLIFY, view + 1) not in s.cast:
                s.vote(NULLIFY, view + 1)
        view = s.view
        if (NOTARIZE, view) not in s.cast and s.n.leader(view) in s.n.bad and (p := s.best_parent(view)) is not None:
            s.n.proposed[view] = s.n.now
            s.lead(view, p)
        for view in (s.view - 1, s.view):
            if (NOTARIZE, view) not in s.cast and view in s.parent and s.ready(NOTARIZE, view):
                s.vote(NOTARIZE, view)

    def lead(s, view, parent): s.vote(NOTARIZE, view, parent)

    def take(s, j, to, what, kind, view, body):
        if what == "have":
            return s.heard_have(j, to, kind, view)
        super().take(j, to, what, kind, view, body)

    def heard_have(s, j, to, kind, view): pass
