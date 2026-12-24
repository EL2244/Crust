"""The interpreter of Appendix E on small words, run as a simulator against an attacker who checks it.

Words have 32 bits in place of 256 and blocks have 64. Terms are declared unequal at 16 unvalued bits. Programs hash
short slices of keys, so that inner calls often tie. After each command the attacker calls the cipher on every prefix
that it can complete by guessing up to four bits. A run fails if a planted entry contradicts the table or an answer
that the attacker has seen, or if a digest that was sent is not what the hash gives once all is revealed."""
import random
import sys
from itertools import product
from multiprocessing import Pool

WORD, BLOCK, APART, GUESS = 32, 64, 16, 4


class Broken(Exception):
    pass


class Call:
    def __init__(self, before, block, last):
        self.before, self.block, self.last = before, block, last
        self.prefix = (before.prefix if before else ()) + block
        self.named, self.planted, self.group, self.digest = False, False, {self}, None


class Simulator:
    """A bit is 0, 1 or an atom (word, index). source maps a digest's word to its last call."""

    def __init__(self, rng, mode):
        self.rng, self.mode = rng, mode
        self.value, self.source, self.calls, self.words, self.table, self.sent = {}, {}, {}, 0, {}, {}
        self.ties, self.busy = 0, set()

    def bit(self, b): return self.value.get(b, b)
    def free(self, bits): return {b for b in bits if isinstance(b, tuple) and b not in self.value}

    def cipher(self, state, block, last):
        return self.table.setdefault((state, block, last), self.rng.getrandbits(64))

    def word(self):
        self.words += 1
        return tuple((self.words, i) for i in range(WORD))

    def difference(self, x, y):
        """None if values tell the strings apart, and otherwise the positions where the terms differ."""
        d = [(self.bit(a), self.bit(b)) for a, b in zip(x, y) if self.bit(a) != self.bit(b)]
        return None if any(a in (0, 1) and b in (0, 1) for a, b in d) else d

    def spread(self, d):
        """Differences on distinct atoms: each position must bring an atom that no earlier one holds."""
        seen, n = set(), 0
        for pair in d:
            n += bool(self.free(pair) - seen)
            seen |= self.free(pair)
        return n

    def test(self, x, y):
        d = self.difference(x, y)
        if d is None or self.spread(d) >= APART or (self.mode == "no read" and d):
            return False
        self.read([b for pair in d for b in pair])
        return self.difference(x, y) == []

    def hash(self, bits):
        bits = tuple(bits) + (1,) + (0,) * (-(len(bits) + 1) % BLOCK)
        blocks, c = [bits[i:i + BLOCK] for i in range(0, len(bits), BLOCK)], None
        for i, block in enumerate(blocks):
            last, key = i == len(blocks) - 1, (c, block, i == len(blocks) - 1)
            if key not in self.calls:
                rivals = [o for o in self.calls.values() if o.last == last and len(o.prefix) == BLOCK * (i + 1)]
                new = Call(c, block, last)
                for o in rivals:
                    if last and self.mode == "last block only":
                        same = self.test(o.block, block) and o.before is c
                    elif last or self.mode == "block by block":
                        same = self.test(o.prefix, new.prefix)
                    else:
                        same = self.difference(o.prefix, new.prefix) == []
                    if same:
                        new = o
                        break
                self.calls[key] = new
                if new.last and not new.digest:
                    new.digest = self.word()
                    self.source[new.digest[0][0]] = new
            c = self.calls[key]
        self.settle()
        return c.digest

    def join(self):
        inner, closed = [c for c in dict.fromkeys(self.calls.values()) if not c.last], self.closed()
        for a in inner:
            for b in inner:
                if a.group is not b.group and len(a.prefix) == len(b.prefix) and (a.before is b.before or a.before.group is b.before.group):
                    d = self.difference(a.prefix, b.prefix)
                    if d is not None and self.spread(d) < WORD:
                        a.group |= b.group
                        for m in a.group:
                            m.group = a.group
        for c in inner:                                     # a call that is already open keeps the cipher's value
            c.named |= any(m.named for m in c.group) and (c in closed or self.mode == "name open calls")

    def closed(self):
        closed = set(self.calls.values())
        need = 3 if self.mode == "closed at 3 bits" else WORD
        while True:
            def holds(c):
                common = [b for i, b in enumerate(c.block) if self.mode == "no rule 4" or all(m.block[i] == b for m in c.group)]
                good = {b for b in self.free(common) if self.source.get(b[0], c) in closed and self.source.get(b[0]) is not c}
                return c.before in closed or len(good) >= need
            drop = {c for c in closed if not holds(c)}
            if not drop:
                return closed
            closed -= drop

    def name(self, c, closed):
        while c in closed and not c.named:
            c.named = True
            for w in {b[0] for b in self.free(c.block)} & set(self.source):
                self.name(self.source[w], closed)
            c = c.before

    def read(self, bits):
        for b in sorted(self.free(bits)):
            if b in self.value:
                continue
            c = self.source.get(b[0])
            closed = self.closed() if c else ()
            if c is None or c in closed or c.named:
                self.value[b] = self.rng.getrandbits(1)
                if c:
                    self.name(c, closed)
            else:                                           # an open call is evaluated, after what its input opens
                self.read(c.prefix)
                self.settle()
                y = self.state(c)
                self.value.update((a, y >> a[1] & 1) for a in c.digest)

    def run(self, c):
        return self.cipher(self.run(c.before) if c.before else 0, tuple(map(self.bit, c.block)), c.last)

    def state(self, c):
        """As run, but named calls on the way are planted first."""
        if c is None:
            return 0
        if c.named:
            self.plant(c)
        return self.cipher(self.state(c.before), tuple(map(self.bit, c.block)), c.last)

    def plant(self, c):
        if c.planted:
            return
        point = (self.state(c.before), tuple(map(self.bit, c.block)), c.last)
        c.planted = True
        y = self.rng.getrandbits(64)
        if c.last:
            self.read(c.digest)
            y = y >> WORD << WORD | sum(self.value[a] << a[1] for a in c.digest)
        elif point in self.table and any(m.planted and m is not c for m in c.group) and self.mode != "fresh on a tie":
            self.ties += 1
            return
        if point in self.table:
            raise Broken
        self.table[point] = y

    def settle(self):
        while True:
            if self.mode not in ("no classes", "block by block"):
                self.join()
            closed = self.closed()
            due = [c for c in set(self.calls.values()) if c.named and not c.planted and c not in closed | self.busy]
            if not due:
                return
            order = list(self.calls.values()).index     # creation time extends the relation "below"
            group = sorted(min(due, key=order).group, key=order)
            self.busy |= set(group)
            for m in group:
                self.read(m.prefix)
            for m in group:
                if m.named:
                    self.plant(m)

    def send(self, bits):
        self.read(bits)
        self.settle()

    def attack(self):
        for c in dict.fromkeys(self.calls.values()):
            free = sorted(self.free(c.prefix))
            if len(free) <= GUESS:
                for guess in product((0, 1), repeat=len(free)):
                    self.value.update(zip(free, guess))
                    self.run(c)
                for b in free:
                    del self.value[b]


def program(rng, mode):
    s = Simulator(rng, mode)
    keys = [s.word() for _ in range(rng.randint(3, 5))]
    digests, stems = [], []
    for _ in range(rng.randint(6, 14)):
        r = rng.random()
        if r < 0.55:                                        # a stem shared with earlier hashes, a short slice, then the rest
            if not stems or rng.random() < 0.3:
                cut = rng.choice((0, 0, 1, 2, 16))
                stems.append(rng.choice(keys + digests[-2:])[cut:] + (0,) * (cut + WORD - rng.randint(1, 3)))
            stem, k = rng.choice(stems), rng.choice(keys + digests[-2:])
            body = k if rng.random() < 0.6 else k[:BLOCK - len(stem)]
            digests.append(s.hash(stem + body + (0,) * rng.choice((0, 40, 70)) + rng.choice(((), rng.choice(keys)))))
        elif r < 0.85 and digests:
            s.send(rng.choice(digests))
        else:
            w = rng.choice(keys + digests)
            s.send(w if rng.random() < 0.6 else w[rng.randrange(WORD):])
        s.attack()
    unread = sum(len(s.free(k)) == WORD for k in keys) / len(keys)
    for k in rng.sample(keys, len(keys)):
        s.send(k)
        s.attack()
    for d in digests:
        s.send(d)
    for c in s.source.values():
        if s.run(c) % 2**WORD != sum(s.value[a] << a[1] for a in c.digest):
            raise Broken
    return s.ties, unread


def one(job):
    try:
        return program(random.Random(job[0]), job[1])
    except Broken:
        return None


def trial(pool, mode, runs):
    out = [r for r in pool.imap(one, ((seed, mode) for seed in range(runs)), 50) if r]
    print(f"{mode}: {runs - len(out)} of {runs} programs fail; {sum(t > 0 for t, _ in out)} plant a tie; "
          f"{sum(u for _, u in out) / len(out):.0%} of the keys are unread before the last reveals", flush=True)


if __name__ == "__main__":
    runs = int(sys.argv[1]) if sys.argv[1:] else 100_000
    with Pool() as pool:
        trial(pool, "whole inputs", runs)
        for mode in ("block by block", "no classes", "name open calls", "no rule 4", "fresh on a tie", "no read",
                     "last block only", "closed at 3 bits"):
            trial(pool, mode, runs // 20)
