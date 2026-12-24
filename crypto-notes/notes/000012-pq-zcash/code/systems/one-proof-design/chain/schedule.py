"""Random attackers against the miner's schedule of Appendix F. Lemma F1, and Lemma F3 from time 0, are tested in each run."""
import random

MINERS, CHUNKS, DELAY = 4, 6, 2      # a miner checks one chunk a tick, so x = 6 and D = 8
D = CHUNKS + DELAY


class Block:
    def __init__(self, parent, time, honest, valid=True):
        self.parent, self.time, self.honest, self.valid = parent, time, honest, valid
        self.height = parent.height + 1 if parent else 0


class Miner:
    def __init__(self, root):
        self.known, self.offer, self.done, self.finished = [root], {}, {}, {root}
        self.tip, self.current, self.refused = root, None, set()

    def learn(self, b):
        if b not in self.known:
            self.learn(b.parent)
            self.known.append(b)

    def ready(self, b):
        return b.parent in self.finished and self.done.get(b, 0) < self.offer.get(b, 0)

    def choose(self, dropped):
        if dropped == 2 and self.current:                   # no preemption: a block that was begun keeps the server
            return self.current if self.ready(self.current) else None
        top = {}
        for b in reversed(self.known):                      # children come after their parents
            if b not in self.refused:
                top[b] = max(top.get(b, 0), b.height)
                top[b.parent] = max(top.get(b.parent, 0), top[b])
        ready = [b for b in self.known if b in top and self.ready(b)]
        if dropped == 1:                                    # first come, first served
            return ready[0] if ready else None
        return max(ready, key=top.get, default=None)

    def work(self, dropped):
        b = self.choose(dropped)
        if b is None:
            return
        if dropped == 3 and self.current not in (b, None):  # partial work is thrown away
            self.done[self.current] = 0
        self.current, self.done[b] = b, self.done.get(b, 0) + 1
        if self.done[b] == CHUNKS:
            self.current = None
            if b.valid:
                self.finished.add(b)
                self.tip = max(self.tip, b, key=lambda z: z.height)
            else:
                self.refused |= {z for z in self.known if below(b, z)}


def below(a, b):
    while b.height > a.height:
        b = b.parent
    return a is b


def run(dropped, rng, ticks=160):
    root = Block(None, 0, True)
    miners = [Miner(root) for _ in range(MINERS)]
    mail, own, honest, goods, loners = {}, [], [root], [], {}
    a, b, push, size = rng.uniform(0.01, 0.08), rng.uniform(0.01, 0.08), rng.random(), rng.choice((1, 1, 2, CHUNKS - 1, CHUNKS))
    timed, later = rng.random() < 0.5 and rng.randint(1, 2 * D), {}   # half of the attackers answer each honest block
    mined = covered = 0

    def give(m, block, n, t):
        """Miner m now holds the header and the first n chunks, and passes on what the rules make it pass on."""
        new = block not in m.known or n > m.offer.get(block, 0)
        m.learn(block)
        m.offer[block] = max(m.offer.get(block, 0), n)
        if new and dropped != 4:
            mail.setdefault(t + DELAY, []).append((block, n))

    for t in range(ticks):
        for block, n in mail.pop(t, []):
            for m in miners:
                m.learn(block)
                m.offer[block] = max(m.offer.get(block, 0), n)
        for y, seen in list(loners.items()):
            if t == y.time + D:
                del loners[y]
                spoiled = any(not z.honest and z.height == y.height for m in miners for z in m.known)
                if honest[-1] is y and not spoiled and any(m.tip.height < y.height for m in miners):
                    return "Lemma F1"
        lit = all(m.tip in n.finished and m.tip.height >= max(z.height for z in honest) for m in miners for n in miners)
        if rng.random() < a:
            m = rng.choice(miners)
            y = Block(m.tip, t, True)
            if lit and not (goods and t < goods[-1] + D):
                goods.append(t)
                loners[y] = True
            honest.append(y)
            m.learn(y)
            m.finished.add(y)
            m.tip, m.offer[y], m.done[y] = y, CHUNKS, CHUNKS
            mail.setdefault(t + DELAY, []).append((y, CHUNKS))
            mined, lit = mined + 1, False
            if timed:                                       # a rival: its header at once to one miner, its chunks later
                z, m = Block(y.parent, t, False), rng.choice(miners)
                give(m, z, 0, t)
                later.setdefault(t + timed, []).append((m, z))
                mined += 1
        for m, z in later.pop(t, []):
            give(m, z, CHUNKS, t)
        if not timed and (rng.random() < b or t < 2):
            own.append(Block(rng.choice(own[-2:] + honest[-3:]), t, False, rng.random() < 0.7))
            mined += 1
        if own and rng.random() < push:
            m, z = rng.choice(miners), rng.choice(own[-4:])
            give(m, z, min(CHUNKS - (rng.random() < 0.5), m.offer.get(z, 0) + size), t)
        covered += not lit or bool(goods and t < goods[-1] + D)
        if covered > D * (mined + 1):
            return "Lemma F3"
        for m in miners:
            before = set(m.finished)
            m.work(dropped)
            for z in m.finished - before:
                mail.setdefault(t + 1 + DELAY, []).append((z, CHUNKS))
    return None


runs = 4000
for dropped, name in ((0, "all rules"), (1, "without rule 1"), (2, "without rule 2"), (3, "without rule 3"), (4, "without rule 4")):
    rng = random.Random(1)
    out = [run(dropped, rng) for _ in range(runs)]
    print(f"{name}: of {runs} runs, {out.count('Lemma F1')} break Lemma F1 and {out.count('Lemma F3')} break Lemma F3")
