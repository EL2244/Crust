"""Stalls of Nilas's schedule, with controls (proofs/nilas-progress.md, Table 2). A key needs three rounds.

First play, against R4: honest replies take one tick. In each key one cheater keeps its first reply back until the key is
dropped, then sends it and is free again. Second play, against R3: a round trip takes ten ticks, and an offer leaves the
stock a fixed time after its request. One cheater sends one offer and then nothing, and the first key starts just before the
offers of the last N - T parties arrive, so that these and the other honest parties renew their offers in turn. Last, random
adversaries under R3.
Run: python3 progress_drop.py
"""
import random
from math import comb


def play(n, t, f, life, seed):
    rng, owed, jobs, mail = random.Random(seed), [set() for _ in range(n)], [], []

    def send(j, now):
        job = jobs[j]
        job["wait"] = set(job["set"])
        for i in job["set"]:
            owed[i].add(j)
            mail.append((job["end"] if i == job["mute"] else now + 1, i, j))

    def start(now):
        while len(free := [i for i in range(n) if not owed[i]]) >= t:
            chosen = rng.sample(free, t)
            jobs.append(dict(set=chosen, round=1, end=now + life, mute=next((i for i in chosen if i < f), None)))
            send(len(jobs) - 1, now)

    start(0)
    for now in range(1, 3001):
        due = sorted((m for m in mail if m[0] <= now), key=lambda m: m[1] >= f)  # the replies of cheaters come first
        mail[:] = [m for m in mail if m[0] > now]
        for _, i, j in due:
            job = jobs[j]
            owed[i].discard(j)
            job["wait"].discard(i)
            if now < job["end"] and not job["wait"]:
                if job["round"] == 3:
                    return f"{len(jobs)} keys, one completes at tick {now}"
                job["round"] += 1
                send(j, now)
            start(now)
    return f"{len(jobs)} keys, none completes"


def timed(n, t, keep, mode, adv, wait=0, deadline=None, ticks=20000, trip=10, whole=False):
    """Modes of renewal: at the drop; a round trip ahead but counted as owed; timed on offers in stock only; R3.
    wait is the window of the rate plus twice the delay. With a deadline keys run in turn and silent parties are set aside."""
    owed, stock, way, last = [set() for _ in range(n)], [[] for _ in range(n)], [[] for _ in range(n)], [-10**9] * n
    mail, jobs, events, due_by, aside, renewed, most = [], [], [], {}, set(), set(), 0

    def post(i, what, now, offer):
        if offer:
            way[i].append(now)
            last[i] = now
        if what != "offer" or mode == "counted":
            owed[i].add((what, now))
        if deadline:
            due_by[i, what, now] = now + deadline
        if (d := adv.delay(i, now)) is not None:
            mail.append((now + d, i, what, now, offer))

    def send(j, now):
        jobs[j]["wait"] = set(jobs[j]["set"])
        events.append(now)
        for i in jobs[j]["set"]:
            post(i, j, now, jobs[j]["round"] == 1 and now >= last[i] + wait)  # an offer rides on the reply to Open

    def start(now):
        nonlocal most
        while not (deadline and any(j["open"] for j in jobs)) and len(free := [p for p in range(n) if stock[p] and not owed[p] and p not in aside]) >= t:
            jobs.append(dict(set=adv.pick(free, t), round=1, open=True))
            for p in jobs[-1]["set"]:
                stock[p].remove(adv.pick(stock[p], 1)[0])
            send(len(jobs) - 1, now)
            most = max(most, sum(j["open"] for j in jobs))

    for i in range(n):
        post(i, "offer", 0, True)
    for now in range(1, ticks):
        for i in range(n):
            stock[i], way[i] = ([s for s in x if now < s + keep] for x in (stock[i], way[i]))
            old = [s for s in stock[i] if (i, s) not in renewed and s + keep - trip <= now]
            ahead = 0 if mode == "drop" else trip
            if i not in aside and now >= last[i] + wait and (old if mode == "stock" else all(s + keep - ahead <= now for s in stock[i] + way[i])):
                renewed.update((i, s) for s in old)
                post(i, "offer", now, True)
        due = adv.order([m for m in mail if m[0] <= now])
        mail[:] = [m for m in mail if m[0] > now]
        for _, i, j, sent, offer in due:
            owed[i].discard((j, sent))
            due_by.pop((i, j, sent), None)
            if offer:
                last[i] = now
                if sent in way[i]:
                    way[i].remove(sent)
                    stock[i].append(sent)
            if j != "offer" and jobs[j]["open"]:
                jobs[j]["wait"].discard(i)
                if not jobs[j]["wait"] and jobs[j]["round"] < 3:
                    jobs[j]["round"] += 1
                    send(j, now)
                elif not jobs[j]["wait"]:
                    jobs[j]["open"] = False
                    if not whole:
                        return f"{len(jobs)} keys, one completes at tick {now}"
            start(now)
        for i, j, sent in [k for k, end in due_by.items() if end <= now]:
            del due_by[i, j, sent]
            aside.add(i)
            if j != "offer":
                jobs[j]["open"] = False
        start(now)
    if whole:
        return max(b - a for a, b in zip(events, events[1:] + [ticks])), most
    return f"{len(jobs)} key, none completes in {ticks // trip} round trips, {len(aside)} set aside"


class Stagger:
    def __init__(self, t, first):
        self.t, self.first = t, first

    def delay(self, i, now):
        if i == 0:
            return self.first if now == 0 else None
        return self.first if now == 0 and i < self.t else 10

    pick = staticmethod(lambda items, k: items[:k])
    order = staticmethod(lambda due: sorted(due, key=lambda m: m[1]))


class Chance:
    def __init__(self, n, t, seed):
        self.f, self.rng = n - t, random.Random(seed)
        self.mute, self.slow, self.pick = self.rng.choice([0.02, 0.1, 0.3]), self.rng.random(), self.rng.sample

    def delay(self, i, now):
        if i < self.f:
            return None if self.rng.random() < self.mute else self.rng.choice([1, 1, self.rng.randint(1, 60)])
        return 10 if self.rng.random() < self.slow else self.rng.randint(1, 10)

    def order(self, due):
        return self.rng.sample(due, len(due))


print("T of N, cheaters, life of a key in ticks, bound on starts with no drop: three plays")
for n, t, f, life in ((25, 17, 8, 6), (100, 67, 33, 20), (25, 17, 8, 496), (100, 67, 33, 21421)):
    print(f"{t} of {n}, {f}, {life}, {comb(n - t + 3, 3)}:", "; ".join(play(n, t, f, life, s) for s in range(3)))

print("\nT of N, ticks in stock, renewal, deadline: the play; the last two lines of each group keep R3")
for n, t in ((3, 2), (25, 17)):
    for keep, mode, deadline, first in ((18, "drop", None, 9), (18, "drop", 30, 9), (28, "counted", None, 9), (14, "stock", None, 5), (14, "R3", None, 5), (18, "R3", 30, 9)):
        print(f"{t} of {n}, {keep}, {mode}, {deadline}:", timed(n, t, keep, mode, Stagger(t, first), deadline=deadline))

print("\nUnder R3, 100 random adversaries each. T of N, wait, ticks in stock: longest time between requests of jobs and its bound, most open jobs and J")
for n, t in ((3, 2), (4, 3), (5, 3)):
    for wait, keep in ((0, 11), (0, 25), (10, 31), (30, 51)):
        runs = [timed(n, t, keep, "R3", Chance(n, t, s), wait, ticks=800, whole=True) for s in range(100)]
        print(f"{t} of {n}, {wait}, {keep}: {max(r[0] for r in runs)}, {wait + 10}; {max(r[1] for r in runs)}, {comb(n - t + 3, 3)}")
