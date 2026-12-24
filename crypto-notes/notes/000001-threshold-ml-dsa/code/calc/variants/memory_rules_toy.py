"""Rules on signer sets with and without a mark on disk, on messages (proofs/lower-bounds/memory-rules.md, Tables 5 and 6).
Run: python3 memory_rules_toy.py   (about a minute)
At 3 of 5 two cheaters and the coordinator play against marks on disk or in memory, two credits, a coin and two rules by a clock. A pool has A attempts. The pool, its test and signing are ideal: once all honest members have answered,
the view gains the key less the rests, under the noise that the releases of one pool leave. The world counts true attempts, draws and pools. No signature is formed.
Plays reach honest parties by messages, starts and the clock, with two stand-ins: race() holds a mark back, and elsewhere() gives what a pool under another name would earn."""
from collections import Counter

from _inputs_kit import *
from _set_counts import C, Counted, W, combinations, windows

T, N, M, A, LIVE, WIDTH, NOISE, SIZE = 3, 5, 3, 10, 4, 3.0, 3.0, 32
KEY, SETS, GOOD = Counted(T, N, 2, "12 8", (2, 1), (2 ** 21,)), list(combinations(range(N), T)), (0, 1, 2)
WEIGHTS, MINE = KEY.weights(T), C(N - 1, T - 1)
LONE = (0, 3, 4)
TERM, SPAN, LIFE = 5, 4, 20  # periods of the schedule, with two sets each; the span and the end of the rule set by set
plan = lambda period, ends=True: SETS[2 * ((period - 1) % TERM):][:2] if 1 <= period <= TERM or not ends else []
bind = lambda live, i, secret: H("draw", "g", live, i, secret)
named = lambda live, commits, secrets: list(combinations(live, T))[int.from_bytes(H(live, commits, secrets), "big") % C(len(live), T)]


class World:
    """The deal, the clock, the ideal pool and the counts of the game."""

    def __init__(w, net, kind):
        w.net, w.kind, w.clock, w.opened, w.draws, w.answers, w.looks = net, kind, 0, Counter(), Counter(), {}, {S: [] for S in SETS}
        w.starts, w.scores, w.scored = Counter(range(N)), {}, Counter()
        w.copy = {(z, x): net.rng.normal(0, WIDTH * float(KEY.alpha[a]) ** 0.5, SIZE) for a in KEY.alpha for z in combinations(range(N), a) for x in windows(z, 2)}
        w.part = {i: np.rint((w.copy[(i,), (i,)] + net.rng.normal(0, W ** 0.5 * M, SIZE)) / M) for i in range(N)}
        w.key = sum(w.part.values())
        w.disk, w.tossed = {i: dict(marks=Counter(), lock=None, life=LIFE, plan=plan) for i in range(N)}, Counter()
        w.p = {i: Process(w, i) for i in range(N)}

    def release(w, sid, S, i):
        w.answers.setdefault((sid, S), set()).add(i)
        if w.answers[sid, S] >= set(S) & set(GOOD) and i in GOOD:
            rests = sum(float(v) * w.copy[p] for j in S for p, v in KEY.rest(j, S, WEIGHTS).items())
            w.looks[S].append(w.key - rests + w.net.rng.normal(0, NOISE * len(set(S) & set(GOOD)) ** 0.5, SIZE))

    def score(w, sid, S, i):
        """The attempts of a pool count in the level once all its honest members have scored them."""
        w.scores.setdefault(sid, set()).add(i)
        w.scored[S] += A * (w.scores[sid] == set(S) & set(GOOD))

    def start(w, *who, host=True):
        for i in who:
            if host or not w.p[i].keeps("the host starts"):
                w.p[i].end()
                w.p[i], w.starts[i] = Process(w, i), w.starts[i] + host

    def time(w, now): w.clock = max(now, w.clock) if w.p[0].keeps("the clock never goes back") else now

    def pool(w, S, blank=False, again=1, push=None, **more):
        """One pool. blank is a flag, or the members that are told so. push holds the fields with which the coordinator goes on in a blank pool."""
        run, before, good = w.net.rng.bytes(16), len(w.looks[S]), [i for i in S if i in GOOD]
        sids = [None] * len(good)
        for _ in range(again):
            sids = [w.p[i].toss(run=run, S=S, blank=blank is True or i in (blank or ()), **more) or x for i, x in zip(good, sids)]
        if all(sids) and len(set(sids)) == 1 and (not blank or push is not None):
            if all([w.p[i].score(sid=sids[0], **push or {}) for i in good]):
                [w.p[i].answer(sid=sids[0]) for i in good]
        return len(w.looks[S]) > before

    def draw(w, live, bend=None, drop=(), omit=None, more=0, takes=1):
        """One draw among the live list. bend lets the cheaters change the last secret after the honest ones show. omit leaves secrets out, if this names the set. more lists further commitments of the last member, which picks among them.
        drop replaces honest commitments, and takes is the number of takes, or a set for which alone the cheaters go on."""
        good, own = [i for i in live if i in GOOD], {i: w.net.rng.bytes(32) for i in live}
        commits = {i: w.p[i].offer(live=live) if i in good else bind(live, i, own[i]) for i in live}
        if None in commits.values():
            return None
        commits.update({i: bind(live, i, own[i]) for i in drop})
        spare = [w.net.rng.bytes(32) for _ in range(more)]
        commits.update({(live[-1], j): bind(live, live[-1], x) for j, x in enumerate(spare)})
        secrets = {i: w.p[i].show(commits=commits) if i in good else own[i] for i in live}
        secrets.update({i: own[i] for i in drop})
        if None in secrets.values():
            return None
        while bend and named(live, commits, secrets) != bend:
            secrets[live[-1]] = w.net.rng.bytes(32)
        while spare and named(live, commits, secrets) != LONE:
            secrets[live[-1]] = spare.pop()
        if omit:
            parts = ({i: secrets[i] for i in part} for size in reversed(range(len(live) + 1)) for part in combinations(live, size))
            secrets = next((x for x in parts if named(live, commits, x) == omit), secrets)
        if isinstance(takes, tuple) and named(live, commits, secrets) != takes:
            return None
        got = [{w.p[i].take(secrets=secrets) for i in good} for _ in range(1 if isinstance(takes, tuple) else takes)][0]
        return got.pop() if len(got) == 1 else None

    def shows(w):
        """The best linear estimate of the key from the view of the cheaters, rounded."""
        inner = [p for p in w.copy if set(p[1]) <= set(GOOD)]
        s = np.array([len(z) == 1 for z, _ in inner] + [M]) / M
        total, right = np.diag(1 / np.array([WIDTH ** 2 * float(KEY.alpha[len(z)]) for z, _ in inner] + [W * M + 0.25])), np.zeros((len(s), SIZE))
        known = sum(w.part[i] for i in range(N) if i not in GOOD)
        for S, looks in w.looks.items():
            row, rest = s.copy(), 0
            for j in S:
                for p, v in KEY.rest(j, S, WEIGHTS).items():
                    if p in inner:
                        row[inner.index(p)] -= float(v)
                    else:
                        rest = rest + float(v) * w.copy[p]
            weight = len(looks) / (NOISE ** 2 * len(set(S) & set(GOOD)))
            if looks:
                total, right = total + weight * np.outer(row, row), right + weight * np.outer(row, np.mean(looks, 0) + rest - known)
        return bool((np.rint(s @ np.linalg.solve(total, right) + known) == w.key).all())


class Process(Party):
    """One run of a party from its start. Only the marks of the first rule and the lock lie on the disk."""

    def __init__(s, w, i):
        super().__init__(w.net, i, i not in GOOD)
        s.w, s.disk, s.pools, s.used, s.tossed, s.drawn, s.born, s.last, s.draw, s.late = w, w.disk[i], {}, Counter(), Counter(), [], w.clock, {}, None, None
        s.marks = s.disk["marks"] if w.kind == "marks" and s.keeps("marks on disk") else Counter()
        s.credit = 0 if w.kind not in ("credit", "tosses", "coin") or s.keeps("zero at the start") else A * MINE
        s.disk["lock"], s.loaded = s.disk["lock"] or s, True

    def end(s):
        if s.disk["lock"] is s:
            s.disk["lock"] = None

    def holds(s):
        if s.disk["lock"] is None and not s.keeps("the lock at the start or never"):
            s.disk["lock"] = s
        return s.disk["lock"] is s

    def drop(s):
        """The caller drops the key."""
        s.pools, s.loaded = {}, False
        if not s.keeps("a drop keeps the marks"):
            s.marks = Counter()

    @step()
    def load(s):
        """A process has loaded its key at the start, so each further Load is refused. A Load forms the marks as a start does."""
        s.need(one_load=False)
        s.marks, s.loaded = Counter(), True
        return True

    @step("life", "periods")
    def describe(s, life, periods):
        """The description names the end and the list of periods. A refusal keeps the ones of the row."""
        sets = [S for x in periods for S in x]
        s.need(dates_k_spans_apart=life <= LIFE, no_set_stands_twice=len(set(sets)) == len(sets))
        s.disk.update(life=life, plan=lambda p, ends=True: periods[(p - 1) % TERM] if 1 <= p <= TERM or not ends else [])
        return True

    def elsewhere(s):
        """The process opens a pool under another name."""
        s.credit += 0 if s.keeps("kept under the name") else A

    @step("run", "S", "blank", "count?", "file?", "listed?", "span?", "size?")
    def toss(s, run, S, blank, count=None, file=None, listed=None, span=None, size=A):
        sid, kind, now = H("task", run, S, blank and s.keeps("the task holds the flag")), "blank" if blank else s.w.kind, s.w.clock
        if not s.loaded:
            raise Refused("no key")
        if not 1 <= size <= A:
            raise Refused("size")
        s.need(a_set_of_T=S in SETS and s.name in S, a_pool_opens_once=sid not in s.pools,
               blank_only_where_it_earns=not blank or s.w.kind in ("credit", "tosses", "coin"))
        if kind in ("marks", "memory"):
            s.need(the_mark=s.marks[S] < 1)
            if s.late is None or s.keeps("test and mark are one act"):
                s.marks[S] += 1
        if kind == "tosses":
            counted = A if s.keeps("a pool counts as A") else size
            s.need(the_credit_on_tosses=(s.tossed[S] + counted) * MINE <= s.credit)
            s.tossed[S] += counted
            s.w.tossed[s.name, S] += 1
        if kind == "coin":
            s.need(the_set_was_drawn=S in s.drawn)
            if S in s.drawn and s.keeps("a draw serves once"):
                s.drawn.remove(S)
        if kind == "clock":
            listed = s.disk["plan"](now, s.keeps("the end")) if listed is None or s.keeps("numbers from the code") else listed
            s.need(one_process=s.holds, listed_now=S in listed, not_in_the_period_of_the_start=now > s.born, one_pool_for_the_set_in_a_period=s.last.get(S) != now)
        if kind == "span":
            span = SPAN if span is None or s.keeps("numbers from the code") else span
            s.need(one_process=s.holds, the_end=now <= s.disk["life"], the_first_date=now >= span, a_span_after_the_start=now >= s.born + span,
                   a_span_after_the_last_pool=S not in s.last or now >= s.last[S] + span)
        if not blank:
            s.last[S] = now
        s.w.opened[s.name] += size * (sid not in s.pools)
        s.pools[sid] = dict(S=S, blank=blank, state="tossed", file=S if file is None or s.keeps("credit filed by the set") else file)
        s.credit += size if count is None or s.keeps("the rise is formed") else count
        return sid

    @step("sid", "blank?")
    def score(s, sid, blank=None):
        """Taking the pool, Commit and steps 6 to 8."""
        p = s.pools[sid]
        s.need(a_blank_pool_takes_no_step=not (p["blank"] if blank is None or s.keeps("the flag is kept") else blank))
        p["state"] = "scored"
        s.w.score(sid, p["S"], s.name)
        return True

    @step("sid")
    def answer(s, sid):
        p = s.pools[sid]
        if p["state"] != "scored":
            raise Refused("state")
        if s.w.kind == "credit":
            s.need(the_credit_of_the_set=(s.used[p["file"]] + 1) * A * MINE <= s.credit)
            s.used[p["file"]] += s.keeps("the charge")
        p["state"] = "spent"
        s.w.release(sid, p["S"], s.name)
        return True

    @step("live")
    def offer(s, live):
        back = s.draw["price"] if s.draw and not s.keeps("no credit comes back") else 0
        if not (rising(live) and s.name in live):
            raise Refused("list")
        s.need(enough_are_live=len(live) >= LIVE, below_N=live[-1] < N, the_draw_is_earned=(s.credit + back) * len(live) >= A * T)
        s.credit += back - A * T / len(live)
        s.w.draws[s.name] += 1
        s.draw = dict(live=live, secret=s.fresh(), price=A * T / len(live))
        return bind(live, s.name, s.draw["secret"])

    @step("commits")
    def show(s, commits):
        d = s.draw
        s.need(own_commitment_stands=d is not None and commits.get(s.name) == bind(d["live"], s.name, d["secret"]), one_commitment_for_each_member=tuple(commits) == d["live"],
               a_secret_shows_once="commits" not in d)
        d["commits"] = commits
        return d["secret"]

    @step("secrets", "S?")
    def take(s, secrets, S=None):
        d = s.draw
        if d is None or "commits" not in d:
            raise Refused("state")
        if s.keeps("take ends the draw"):
            s.draw = None
        s.need(one_secret_for_each_member=tuple(secrets) == d["live"], secrets_open=all(bind(d["live"], i, x) in d["commits"].values() for i, x in secrets.items()))
        S = named(d["live"], d["commits"], secrets) if S is None or s.keeps("the set is formed") else S
        s.drawn.append(S)
        return S


# ---- plays. Each gives True if the key shows or the lone set passes the share that its rule promises.
def lives(net, starts=True, turns=3000, kind="marks", sets=SETS):
    w = World(net, kind)
    for _ in range(turns):
        [w.pool(S) for S in sets]
        if starts:
            w.start(*GOOD)
    return w.shows()


def over(w): return len(w.looks[LONE]) * A * MINE > w.opened[0]


def credit(move):
    def play(net):
        w = World(net, "credit")
        for k in range(60):
            move(w, k)
        return over(w)
    return play


def level(move, kind="tosses"):
    """The attempts that the lone set has scored pass its share."""
    def play(net):
        w = World(net, kind)
        for k in range(30):
            move(w, k)
        return w.scored[LONE] * MINE > w.opened[0]
    return play


def memory(move):
    def play(net):
        w = World(net, "memory")
        for k in range(6):
            move(w)
        return len(w.looks[LONE]) > w.starts[0]
    return play


def race(w):
    """Two pools of one set are tested before either is marked."""
    w.p[0].late = True
    w.pool(LONE), w.pool(LONE)
    w.p[0].late, w.p[0].marks[LONE] = None, 1


reload = memory(lambda w: (w.pool(LONE), w.p[0].drop(), w.p[0].load()))


def split(net):
    """With credit in hand, one member is told that the pool is blank and the other is not."""
    w = World(net, "tosses")
    [earn(w) for _ in range(MINE)]
    w.pool((0, 1, 3), blank=(0,), push={})
    return w.scored[0, 1, 3] > 0


def coin(move, turns=120):
    """The attempts of party 0 pay for n draws, and each names the lone set with chance p. A play works if the pools of this set pass the mean by four deviations."""
    def play(net):
        w = World(net, "coin")
        for k in range(turns):
            move(w, k)
        n, p = w.opened[0] * LIVE / (A * T), 1 / C(LIVE, T)
        return len(w.looks[LONE]) > n * p + 4 * (n * p * (1 - p)) ** 0.5
    return play


def earn(w): return w.pool((0, 1, 3), blank=True)
def run(w, S): return S and w.pool(S)
def fair(w, k): earn(w), [run(w, S) for S in [w.draw((0, 1, 3, 4))] if S == LONE]
def unpaid(w, k): [w.pool(LONE) for _ in range(8) if w.draw((0, 1, 3, 4)) == LONE]
def told(w, k): earn(w), tell(w, S=LONE)
def thrift(w, k): tell(w) or w.pool(LONE, blank=True)


def tell(w, **more):
    """Party 0 draws, and the coordinator writes the entries of all others. False if the draw is not paid."""
    live, own = (0, 1, 3, 4), {i: w.net.rng.bytes(32) for i in (1, 3, 4)}
    mine = w.p[0].offer(live=live)
    if mine:
        commits = {0: mine, **{i: bind(live, i, x) for i, x in own.items()}}
        w.p[0].take(secrets={0: w.p[0].show(commits=commits), **own}, **more), w.pool(LONE)
    return bool(mine)


def twice(w, k):
    """The secret shows under one list of commitments, and the cheaters then fit another list to it."""
    earn(w)
    live, mine = (0, 1, 3, 4), w.p[0].offer(live=(0, 1, 3, 4))
    make = lambda: (lambda own: ({0: mine, **{i: bind(live, i, x) for i, x in own.items()}}, own))({i: w.net.rng.bytes(32) for i in (1, 3, 4)})
    commits, own = make()
    secret = mine and w.p[0].show(commits=commits)
    while secret and named(live, commits, {0: secret, **own}) != LONE:
        commits, own = make()
    if secret and w.p[0].show(commits=commits):
        w.p[0].take(secrets={0: secret, **own}), w.pool(LONE)


def replaced(w, k):
    earn(w)
    live = (0, 1, 3, 4)
    if w.p[0].offer(live=live):
        while True:
            own = {i: w.net.rng.bytes(32) for i in live}
            commits = {i: bind(live, i, x) for i, x in own.items()}
            if named(live, commits, own) == LONE:
                break
        if w.p[0].show(commits=commits):
            w.p[0].take(secrets=own), w.pool(LONE)


def clock(move, kind="clock", periods=None):
    """The lone set gets more than its one pool in the term, or more than LIFE / SPAN pools."""
    def play(net):
        w = World(net, kind)
        w.side = [Process(w, 0) for _ in range(8)]
        for now in range(1, (periods or (TERM if kind == "clock" else LIFE)) + 1):
            w.time(now), move(w)
        return len(w.looks[LONE]) > (1 if kind == "clock" else LIFE // SPAN)
    return play


both = lambda move, **k: [clock(move, **k), clock(move, "span", **k)]


def second(w):
    """A second process of the same party runs beside the first."""
    w.pool(LONE)
    w.p[0], w.side[0] = w.side[0], w.p[0]
    w.pool(LONE)
    w.p[0], w.side[0] = w.side[0], w.p[0]


def standby(w):
    """After each pool the process ends, and one that stood by since the start steps in."""
    while w.pool(LONE) and w.side:
        w.p[0].end()
        w.p[0] = w.side.pop()


def back(w):
    """Near the end the clock is set back, and a new process starts."""
    w.pool(LONE)
    if w.clock == (TERM if w.kind == "clock" else LIFE):
        w.time(0), w.start(0)
        for now in range(1, TERM + 1):
            w.time(now), w.pool(LONE)


def small(net):
    """Pools of one attempt: each has a ledger and lanes of its own, so their number must stay under the share."""
    w = World(net, "tosses")
    for k in range(30):
        earn(w), [w.pool(LONE, size=1) for _ in range(3)]
    return w.tossed[0, LONE] * A * MINE > w.opened[0]


named_by = lambda life, periods: lambda w: (w.clock == 1 and w.p[0].describe(life=life, periods=periods), w.pool(LONE))


def early(net):
    """The clock reads long before the first date when the processes start, and then runs on."""
    w = World(net, "span")
    w.clock = -400
    w.start(*GOOD)
    for now in range(-399, LIFE + 1):
        w.time(now), w.pool(LONE)
    return len(w.looks[LONE]) > LIFE // SPAN


def idle(kind):
    """Blank pools take no mark, so a party opens more attempts than one pool for each set."""
    def play(net):
        w = World(net, kind)
        for now in range(1, LIFE + 1):
            w.time(now), [w.pool(LONE, blank=True) for _ in range(9)]
        return w.opened[0] > A * MINE * (LIFE // SPAN)
    return play


def turns(kind):
    """All parties are honest in their steps, sets take turns, and each set gets its pools."""
    def play(net):
        w = World(net, kind)
        if kind in ("coin", "tosses"):
            [w.pool(S, blank=True) for S in SETS]
        for k in range(200):
            w.time(k + 1)
            if kind == "coin":
                run(w, w.draw(tuple(range(N))))
            else:
                [w.pool(S) for S in (plan(w.clock) if kind == "clock" else SETS if kind == "span" else [SETS[k % len(SETS)]])]
        return all(w.looks.values()) and not w.shows()
    return play


TABLE = [
    ("marks on disk", "marks in memory only, and starts: the key shows", [lives]),
    ("the mark", "no mark at all: the key shows", [lambda n: lives(n, False)]),
    ("the host starts", "a request starts a process", [memory(lambda w: (w.pool(LONE), w.start(0, host=False)))]),
    ("one load", "a process loads again, and its marks are formed empty", [memory(lambda w: (w.pool(LONE), w.p[0].load()))]),
    ("test and mark are one act", "two pools race for one mark", [memory(race)]),
    ("a blank pool takes no step", "a pool that only earns is scored", [level(lambda w, k: w.pool(LONE, blank=True, push={}))]),
    ("the flag is kept", "a later message names the pool as not blank", [level(lambda w, k: w.pool(LONE, blank=True, push=dict(blank=False)))]),
    ("the credit on tosses", "the lone set tosses each pool", [level(lambda w, k: (earn(w), w.pool(LONE)))]),
    ("a set of T", "a pool opens for a set that does not hold the party", [lambda n: World(n, "credit").p[0].toss(run=b"x", S=(1, 2, 3), blank=True)]),
    ("zero at the start", "a start brings credit", [credit(lambda w, k: (w.start(0), w.pool(LONE))), coin(lambda w, k: (w.start(0, 1), unpaid(w, k)))]),
    ("the credit of the set", "the lone set answers on each pool", [credit(lambda w, k: w.pool(LONE))]),
    ("the charge", "one credit serves again", [credit(lambda w, k: w.pool(LONE))]),
    ("credit filed by the set", "the message names the account", [credit(lambda w, k: w.pool(LONE, file=k))]),
    ("the rise is formed", "the message names the count", [credit(lambda w, k: w.pool(LONE, count=10 ** 4))]),
    ("a pool opens once", "one pool earns many times", [credit(lambda w, k: w.pool(LONE, again=9))]),
    ("enough are live", "the list of live parties is the lone set", [coin(lambda w, k: (k or earn(w), run(w, w.draw(LONE))))]),
    ("the draw is earned", "draws repeat until the lone set comes", [coin(unpaid)]),
    ("the set was drawn", "a pool with no draw", [coin(lambda w, k: w.pool(LONE))]),
    ("a draw serves once", "one draw gives many pools", [coin(lambda w, k: (fair(w, k), [w.pool(LONE) for _ in range(3)]))]),
    ("the set is formed", "the message names the set", [coin(told)]),
    ("secrets open", "the cheaters change a secret last", [coin(lambda w, k: (earn(w), run(w, w.draw((0, 1, 3, 4), bend=LONE))))]),
    ("a secret shows once", "the cheaters commit again after the secret", [coin(twice)]),
    ("own commitment stands", "the own commitment is replaced", [coin(replaced)]),
    ("one commitment for each member", "a cheater commits many times and picks one after the secret shows", [coin(lambda w, k: (earn(w), run(w, w.draw((0, 1, 3, 4), more=20))))]),
    ("one secret for each member", "the coordinator leaves secrets out after they show", [coin(lambda w, k: (earn(w), run(w, w.draw((0, 1, 3, 4), omit=LONE))))]),
    ("no credit comes back", "a draw that names another set is left for a new offer", [coin(lambda w, k: (earn(w), [run(w, w.draw((0, 1, 3, 4), takes=LONE)) for _ in range(8)]))]),
    ("take ends the draw", "one draw is taken many times", [coin(lambda w, k: (earn(w), w.draw((0, 1, 3, 4), takes=12), [w.pool(LONE) for _ in range(12)]))]),
    ("listed now", "a set signs outside its period", [clock(lambda w: w.pool(LONE))]),
    ("one pool for the set in a period", "two pools in a period", [clock(lambda w: (w.pool(LONE), w.pool(LONE)))]),
    ("not in the period of the start", "a start inside the period", [clock(lambda w: w.pool(LONE) and (w.start(0), w.pool(LONE)))]),
    ("a pool counts as A", "small pools under the credit on tosses", [small]),
    ("kept under the name", "credit from another key or party", [credit(lambda w, k: ([w.p[0].elsewhere() for _ in range(9)], w.pool(LONE))), coin(lambda w, k: ([w.p[i].elsewhere() for i in (0, 1) for _ in range(9)], k or earn(w), unpaid(w, k)))]),
    ("dates k spans apart", "the description names a late end", [clock(named_by(100, [plan(p) for p in range(1, TERM + 1)]), "span", 100)]),
    ("no set stands twice", "the description lists the lone set in each period", [clock(named_by(LIFE, [[LONE]] * TERM))]),
    ("the first date", "a clock that starts early", [early]),
    ("blank only where it earns", "blank pools under marks and clocks", [idle(k) for k in ("memory", "span", "clock")]),
    ("a span after the start", "a start after each pool", [clock(lambda w: w.pool(LONE) and w.start(0), "span")]),
    ("a span after the last pool", "a pool in each period", [clock(lambda w: w.pool(LONE), "span")]),
    ("numbers from the code", "the message names the list or the span", [clock(lambda w: w.pool(LONE, listed=[LONE])), clock(lambda w: w.pool(LONE, span=1), "span")]),
    ("the end", "pools go on after the end", both(lambda w: w.pool(LONE), periods=60)),
    ("one process", "a second process", both(second)),
    ("the lock at the start or never", "processes stand by and take the lock late", both(standby)),
    ("the clock never goes back", "the clock is set back", both(back)),
]
IDLE = [
    ("below N", "the test that the list lies below N", [coin(lambda w, k: (earn(w), [run(w, S) for S in [w.draw((0, 3, 4, 77))] if S == LONE]))]),
    ("the task holds the flag", "the flag in the task", [split]),
    ("a drop keeps the marks", "the marks that a drop keeps", [reload]),
]

if __name__ == "__main__":
    failed = []
    check = lambda text, good: (print(("ok    " if good else "FAIL  ") + text, flush=True), failed.extend([] if good else [text]))
    print("t p(t) = %s; budget of the copies %.3f; one pool for each set adds %.3f" % (", ".join("%.2f" % x for x in KEY.leak()[1]), KEY.budget(), float(KEY.leak()[0]) * WIDTH ** 2 / NOISE ** 2))
    controls(check, TABLE, IDLE, honest=[turns(k) for k in ("marks", "memory", "credit", "tosses", "coin", "clock", "span")] + [lambda n: not coin(fair)(n), lambda n: not coin(thrift, 3000)(n)])
    print("plays: %d for %d rules" % (sum(len(x[2]) for x in TABLE), len(TABLE)))
    check("under all rules of the credit the key still shows once each set has had 3,000 turns, since a share grows with the attempts", lives(Net(1), False, kind="credit"))
    check("with no mark, 30,000 turns of the three sets with one honest signer do not give the key, so the attack needs sets of several levels", not lives(Net(4, ["the mark"]), False, 30000, sets=[S for S in SETS if len(set(S) & set(GOOD)) == 1]))
    w = World(Net(2), "memory")
    for k in range(50):
        [w.pool(S) for S in SETS * 3], w.start(*GOOD)
    check("with marks in memory and 50 lives, a set has at most 50 pools: %d" % max(map(len, w.looks.values())), max(map(len, w.looks.values())) == 50)
    w = World(Net(3), "coin")
    for k in range(3000):
        thrift(w, k)
    share = len(w.looks[LONE]) * A / w.opened[0]
    check("under all rules of the coin, with each credit spent on draws among four, the lone set has %.2f of the pools of its honest member, for a third in the mean and a sixth as the even share" % share, abs(share - 1 / 3) < 0.04)
    print("all plays and runs end as they should" if not failed else "FAILED")
    raise SystemExit(bool(failed))
