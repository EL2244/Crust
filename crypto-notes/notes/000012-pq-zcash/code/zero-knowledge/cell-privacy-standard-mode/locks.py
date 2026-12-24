"""A model of the lock rules K1 to K3 and T0, run through random histories.

An attacker grows a tree of blocks, mines any approved transaction that rule C2, the window
and the single use of prevouts allow, and feeds any tip to any host. Hosts are cloned, wiped,
shown mempool versions and handed plans that the attacker laid out. After every run of K3 the model decides exactly whether some valid
chain could execute both the new range and an earlier one, and tests the page's lemmas.
Each mutant changes one rule, and must be caught.
"""
from collections import Counter
from copy import deepcopy
from itertools import combinations
from random import Random

FEE = 1


def newest(tip):
    return 8 * ((tip - 10) // 8)


class Block:
    """filed: item -> [(height, txid)]; made: item -> (place, value); mined: txid -> height."""

    def __init__(self, parent, txs=(), gifts=()):
        self.parent, self.height = parent, parent.height + 1 if parent else 0
        self.filed, self.made, self.mined, self.anchors = (
            (parent.filed, parent.made, parent.mined, parent.anchors) if parent else ({}, {}, {}, {}))
        if txs or gifts:
            self.filed, self.made, self.mined = dict(self.filed), dict(self.made), dict(self.mined)
        for tx in txs:
            self.mined[tx.id] = self.height
            for y in tx.S:
                self.filed[y] = self.filed.get(y, []) + [(self.height, tx.id)]
        for rank, (y, v) in enumerate([(("n", tx.id), tx.change) for tx in txs] + list(gifts)):
            self.made[y] = ((y[0] == "p", self.height, rank), v)
        if self.height % 8 == 0:
            self.anchors = {**self.anchors, self.height: self}

    def __deepcopy__(self, memo):
        return self


class Tx:
    def __init__(self, id, block, S, change, payee, record):
        self.id, self.block, self.h, self.S, self.change = id, block, block.height, S, change
        self.payee, self.record, self.cancel = payee, record, payee is None
        self.runs = []          # (tip, ids of the live locks named) for each run of K3 that passed

    def __deepcopy__(self, memo):
        return self


class Lock:
    def __init__(self, tx, pivot, group, written):
        self.tx, self.S, self.pivot, self.x, self.group = tx, tx.S, pivot, tx.h + 64, group
        self.label, self.written = tx.payee, written        # written serves only the tests of M4 and of waits end


class World:
    def __init__(self, seed, off=(), payees=lambda i: i % 3):
        self.rng, self.off, self.payees = Random(seed), off, payees
        self.window = 32 if "window" in off else 128
        b = Block(None, gifts=[(("n", "g", i), 3 + i % 4) for i in range(7)] + [(("p", i), 4) for i in range(3)])
        for _ in range(24):
            b = Block(b)
        self.tips, self.txs, self.plans, self.count = [b], {}, [], 0
        self.hosts = [dict(locks=[], seen=[], T0=None) for _ in range(2)]
        self.top, self.trace, self.bad, self.seen_cases = b.height, [], Counter(), Counter()

    def on(self, rule):
        return rule not in self.off

    # ---- consensus

    def free(self, C, S, t):
        """May the items S be filed at height t, above the chain C?"""
        return all(y[0] == "n" and t >= C.filed[y][-1][0] + self.window for y in S if y in C.filed)

    def anchored(self, C, tx):
        return C.anchors.get(tx.h) is tx.block or not self.on("sa.hash")

    def mine(self):
        rng, C = self.rng, self.rng.choice(self.tips)
        if rng.random() < 0.25:
            for _ in range(rng.choice((3, 12, 30, 70, 140))):
                C = C.parent if C.height > 24 else C
        else:
            self.tips.remove(C)
        eager = rng.choice((0, 0.02, 0.3))
        for _ in range(rng.choice((1, 3, 8, 20, 45))):
            t, txs, used = C.height + 1, [], set()
            for tx in self.txs.values():
                if (tx.h + 11 <= t <= tx.h + 64 and rng.random() < eager and self.anchored(C, tx)
                        and tx.id not in C.mined and self.free(C, tx.S, t) and not used & tx.S):
                    txs.append(tx)
                    used |= tx.S
            self.count += 1
            C = Block(C, txs, [(("n", "g", -self.count), rng.randint(2, 6))] if rng.random() < 0.08 else ())
        self.tips = self.tips[-3:] + [C]

    def both(self, A, B):
        """Can a valid chain execute both? It must hold both anchor blocks, and is free above them."""
        if not self.on("sa.hash"):
            return not A.S & B.S
        lo, hi = sorted((A, B), key=lambda tx: tx.h)
        P = hi.block
        if P.anchors.get(lo.h) is not lo.block or not self.free(P, hi.S, hi.h + 64):
            return False
        if lo.id in P.mined:
            return True
        if lo.h + 64 <= hi.h or not self.free(P, lo.S, lo.h + 64):
            return False
        first = max(hi.h + 1, lo.h + 11)
        return not lo.S & hi.S or (all(y[0] == "n" for y in lo.S & hi.S) and hi.h + 64 - first >= self.window
                                   and self.free(P, lo.S, first))

    # ---- the host

    def admits(self, C, h):
        return h + 11 <= C.height + 1 <= h + 64 and newest(C.height) - 24 <= h <= newest(C.height)

    def prune(self, H, C):
        last = Counter()
        for k in H["locks"]:
            last[k.group] = max(last[k.group], k.x)
        H["locks"] = [k for k in H["locks"] if C.height < last[k.group] + 128]

    def order(self, C, items):
        return sorted(items, key=lambda y: C.made[y][0])

    def as_lock(self, C, tx):
        own = self.order(C, [y for y in tx.S if y in C.made])
        return Lock(tx, own[0] if own else min(tx.S), tx.id, C.height)

    def close(self, H, h, named, met, payee, grow=None):
        """The least set Named. grow(lock) tells whether a live named lock's pivot is forced into met."""
        named, met = list(named), set(met)
        if not self.on("no.payee"):
            named += [k for k in H["locks"] if k.label == payee and k not in named]
        while True:
            groups = {k.group for k in named} if self.on("name.group") else ()
            met |= {k.pivot for k in named if k.x > h and grow and grow(k)}
            new = [k for k in H["locks"] if k not in named and (k.group in groups or k.x > h and k.S & met)]
            if not new:
                return named
            named += new

    def k2(self, H, C, h, S, named, cancel, passes):
        for k in named:
            credited, filed = k.pivot in C.made, C.filed.get(k.pivot, [])
            if cancel and (filed or not credited):
                continue
            if passes and k.x <= h and credited and filed:
                spender = self.txs[filed[-1][1]]
                if ((all(t > k.x for t, _ in filed) or not self.on("pass.below"))
                        and (any(j.tx is spender for j in H["locks"]) or spender.record)):
                    continue
            if not credited or filed and self.on("k2.unspent"):
                return False
            if k.x > h and k.pivot not in S and self.on("k2.live"):
                return False
        return True

    def waits(self, H, h):
        return H["T0"] is not None and h < H["T0"] + (54 if self.on("t0") else 30)

    def names(self, H, C, h, picks):
        locks = [k for k in H["locks"] if k.tx.id in picks]
        return locks + [self.as_lock(C, tx) for tx in H["seen"] if tx.id in picks and tx.h > h - 64
                        and all(k.tx is not tx for k in locks)]

    def build(self, H, C, rq):
        """Sel for Build: the set S, or None."""
        h = newest(C.height)
        usable = lambda y: y in C.made and y not in C.filed
        in_tree = lambda y: y[0] == "p" or C.made[y][0][1] <= h
        if self.waits(H, h) or not all(map(usable, rq["typed"])):
            return None
        named = self.close(H, h, self.names(H, C, h, rq["picks"]), rq["typed"], rq["payee"],
                           lambda k: usable(k.pivot))
        held = set().union(*(k.S for k in named))
        skip = set().union(*(k.S for k in H["locks"] if k.x > h and k not in named),
                           *(tx.S - held for tx in H["seen"] if tx.h > h - 64))
        S = set(rq["typed"]) | {k.pivot for k in named if k.x > h and usable(k.pivot)}
        if not rq["decline"]:
            S |= {k.pivot for k in named if k.x <= h and usable(k.pivot) and k.pivot not in skip
                  and in_tree(k.pivot)}
        if not self.k2(H, C, h, S, named, rq["payee"] is None, rq["passes"]):
            return None
        need = rq["value"] + FEE - sum(C.made[y][1] for y in S)
        notes = self.order(C, [y for y in C.made if y[0] == "n" and usable(y) and in_tree(y)
                               and C.made[y][1] > FEE and y not in skip and y not in S])
        for size in range(5 - min(len(S), 4)):
            for extra in combinations(notes, size):
                if sum(C.made[y][1] for y in extra) >= need:
                    return frozenset(S | set(extra))
        return None

    def k3(self, H, C, tx, picks, passes):
        """Returns the named locks and writes the new lock, or returns None."""
        h = tx.h
        if self.waits(H, h) or self.on("k3.hash") and C.anchors.get(h) is not tx.block:
            return None
        if self.on("k3.relay") and not self.admits(C, h) or h > C.height - 10:
            return None
        if not all(y in C.made and (y[0] == "p" or C.made[y][0][1] <= h) for y in tx.S):
            return None
        if self.on("k3.unspent") and any(y in C.filed for y in tx.S):
            return None
        named = self.close(H, h, self.names(H, C, h, picks), tx.S, tx.payee)
        if not self.k2(H, C, h, tx.S, named, tx.cancel, passes):
            return None
        fresh = [k for k in named if k not in H["locks"]]
        for k in fresh if self.on("k3.seen") else ():
            if (C.anchors.get(k.tx.h) is not k.tx.block or k.tx.h > C.height - 10
                    or not all(y in C.made and y not in C.filed for y in k.S)):
                return None
        if not tx.S:
            return named
        pivots = self.order(C, [k.pivot for k in named if k.pivot in tx.S]) or self.order(C, tx.S)
        H["locks"] += fresh + [Lock(tx, pivots[0], tx.id, C.height)]
        for k in named + H["locks"][-1:]:
            k.group = tx.id
        group = [k for k in H["locks"] if k.group == tx.id]
        for k in group:
            k.written = max(C.height, *(j.written for j in group))
        return named

    # ---- the tests

    def claim(self, name, holds):
        self.seen_cases[name] += 1
        if not holds:
            self.bad[name] += 1

    def paying_once(self, H, C, B, named, disk, groups):
        early = lambda A: C.mined.get(A.id, B.h + 1) <= B.h
        for k in disk + [k for k in named if k not in disk]:
            A = k.tx
            if A is B:
                continue
            two = self.both(A, B)
            group = k in named or groups[k] in {groups.get(j, j.tx.id) for j in named}
            if group and not B.cancel:
                self.claim("paying once (a)", not two)
            if not group:
                self.claim("paying once (b)", not two or k.x > B.h and not k.S & B.S or early(A))
            if A.id not in C.mined and (k.x <= B.h or any(t <= B.h for y in k.S for t, _ in C.filed.get(y, []))):
                self.claim("paying once (c)", not two)
        live = {k.tx.id: k.pivot for k in named if k.x > B.h}
        for A in self.txs.values():
            if A is B or any(k.tx is A for k in disk + named):
                continue
            for tip, theirs in A.runs:
                if not A.cancel and not B.cancel and live.items() & theirs.items():
                    self.claim("paying once (d), clones", not self.both(A, B))
                if H["T0"] is not None and H["T0"] >= tip:
                    self.claim("paying once (d), T0", not self.both(A, B) or early(A))
        B.runs.append((C.height, live))

    def without_old_groups(self, H, C, picks, call):
        """M4: the call's result with the groups last written 88 blocks ago removed."""
        old = {k.group for k in H["locks"] if C.height >= k.written + 88}
        if not old or any(k.group in old and k.tx.id in picks for k in H["locks"]):
            return None
        G = deepcopy(H)
        G["locks"] = [k for k in G["locks"] if k.group not in old]
        return call(G), self.state(G), old

    def state(self, H, skip=()):
        return sorted((k.tx.id, k.pivot, k.group) for k in H["locks"] if k.group not in skip)

    def step(self):
        rng, act = self.rng, self.rng.random()
        if act < 0.34:
            return self.mine()
        H, C = rng.choice(self.hosts), rng.choice(self.tips)
        self.top = max(self.top, C.height)
        self.prune(H, C)
        self.claim("M4, gone", all(C.height < k.written + 182 for k in H["locks"]))
        known = [k.tx.id for k in H["locks"]] + [tx.id for tx in H["seen"]]
        picks = set(rng.sample(known, min(len(known), rng.choice((0, 1, 1, 2)))))
        passes = rng.random() < 0.3
        if act < 0.37:
            H.update(locks=[], seen=[], T0=self.top if rng.random() < 0.7 else None)
        elif act < 0.43:
            rng.choice(self.hosts).update(deepcopy(H))
        elif act < 0.45:
            lost = rng.choice([None] + [k.group for k in H["locks"]])
            H["locks"] = [k for k in H["locks"] if k.group != lost]
        elif act < 0.55:
            H["seen"] = H["seen"][-2:] + [
                tx for tx in self.txs.values() if tx.S and tx not in H["seen"] and rng.random() < 0.3
                and tx.h + 11 <= C.height + 1 <= tx.h + 64 and self.anchored(C, tx)]
        elif act < 0.85:
            self.count += 1
            cancel = bool(picks) and rng.random() < 0.15
            rq = dict(picks=picks, passes=passes, decline=rng.random() < 0.4, value=0 if cancel else rng.randint(1, 6),
                      payee=None if cancel else self.payees(self.count),
                      typed={("p", rng.randrange(3))} if rng.random() < 0.15 else set())
            other = None if passes else self.without_old_groups(H, C, picks, lambda G: self.build(G, C, rq))
            S = self.build(H, C, rq)
            self.trace.append(S)
            if other:
                self.claim("M4, Build", other[0] == S)
            h = newest(C.height)
            quiet = (all(C.height >= k.written + 182 for k in H["locks"]) and not self.waits(H, h)
                     and all(h >= tx.h + 64 for tx in self.txs.values()))
            empty = not H["locks"] and not H["seen"] and H["T0"] is None
            plain = self.build(dict(locks=[], seen=[], T0=None), C, dict(rq, picks=set()))
            tx = S is not None and Tx(self.count, C.anchors[h], S, sum(C.made[y][1] for y in S) - rq["value"] - FEE,
                                      rq["payee"], cancel or rng.random() < 0.7)
            if (empty or quiet) and not picks and plain is not None:
                self.claim("M3" if empty else "waits end",
                           S == plain and self.k3(deepcopy(H), C, tx, set(), False) is not None)
            if tx and tx.change >= 0:
                self.plans = self.plans[-3:] + [(tx, picks)]
                if rng.random() < 0.6:
                    self.approve(H, C, tx, picks, passes)
        elif act < 0.90:                # a loaded plan, laid out by the attacker
            self.count += 1
            h = newest(C.height) - rng.choice((0, 0, 8, 24, 32))
            S = frozenset(rng.sample(self.order(C, C.made), rng.randint(1, 3)))
            if h in C.anchors:
                self.approve(H, C, Tx(self.count, C.anchors[h], S, 1, self.payees(self.count), False), picks, passes)
        elif self.plans:
            tx, built = rng.choice(self.plans)
            self.approve(H, C, tx, (built if rng.random() < 0.5 else picks) - {tx.id}, passes)

    def approve(self, H, C, tx, picks, passes):
        call = lambda G: self.k3(G, C, tx, picks, passes) is None
        other = None if passes else self.without_old_groups(H, C, picks, call)
        disk, groups = list(H["locks"]), {k: k.group for k in H["locks"]}
        named = self.k3(H, C, tx, picks, passes)
        self.trace.append((named is None, self.state(H)))
        if other:
            self.claim("M4, K3", other[0] == (named is None) and other[1] == self.state(H, other[2]))
        if named is not None:
            self.txs[tx.id] = tx
            self.paying_once(H, C, tx, named, disk, groups)


def run(off, histories, steps=250):
    cases, bad = Counter(), Counter()
    for seed in range(histories):
        a, b = World(seed, off), World(seed, off, payees=lambda i: i)
        for _ in range(steps):
            a.step()
        for _ in range(steps):
            b.step()
        a.claim("NI, payees", a.trace == b.trace)
        cases += a.seen_cases
        bad += a.bad
        if off and bad:
            return seed + 1, min(bad)
    return cases, bad


if __name__ == "__main__":
    cases, bad = run((), 1000)
    print("The rules as written, 1,000 histories of 250 steps: cases tested, and violations")
    for name in sorted(cases):
        print(f"  {name:28}{cases[name]:9}{bad[name]:6}")
    print("\nMutants: the history in which each is first caught, and a claim that fails")
    for rule, text in [
            ("k2.live", "K2 lets a range leave out a live pivot"), ("k2.unspent", "K2 lets a pivot be filed"),
            ("pass.below", "a pass allows filings at or below x"), ("name.group", "naming skips the group"),
            ("k3.unspent", "K3 lets S be filed"), ("k3.hash", "K3 skips the hash of block h"),
            ("k3.relay", "K3 skips relay's test"), ("k3.seen", "K3 skips step 5 for seen versions"),
            ("t0", "T0 waits 24 blocks less"), ("sa.hash", "only the anchor's height is signed"),
            ("window", "the window has 32 blocks"), ("no.payee", "locks on the same payee are named")]:
        first, claim = run((rule,), 1000)
        print(f"  {text:40}", f"{first:6}  {claim}" if claim else "not caught")
