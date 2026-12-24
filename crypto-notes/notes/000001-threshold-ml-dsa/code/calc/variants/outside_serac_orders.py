"""All orders of events at two honest signers of proofs/outside-serac.md under its rules on items, with each mark and the lock kept and dropped (Lemma 3).

Run:  python3 outside_serac_orders.py   (about six minutes on four cores)

Three batches have one attempt each. One block and one nonce may be shared: a batch names the block or a new one of its own, and the nonce or another one. The block is free at the start,
or new in one of the batches. Two kits are free at the start. The search takes all such requests, and all orders of vouches, Takes, voids, timeouts, steps 1 to 4, closes, drops and restarts.
Names and MACs are ideal: a signer vouches once for a batch, a Take needs both vouches, and the reply to Top needs both calls. A signer keeps its newest salt only, so a vouch or a restart
ends each other request for which only its peer has vouched. Helpers test nothing else, which only frees the adversary.
Views split by the kit alone, since other splits set the same marks and show less. Answer is a close. An item that one batch alone names has no state, since its drop acts as a close.
A kit is never dropped, since that only removes moves. States count up to a swap of the signers, of the kits and of like batches.
The lock is dropped in two ways: a vouch sets none and Take binds free items, or a vouch sets it and accepts a locked item.
"""
import sys
from functools import cache
from itertools import combinations_with_replacement
from multiprocessing import Pool

STALE, IDLE, LIVE, READY, TOPPED, GOING, SHUT = range(7)
THREE, bad = range(3), []
put = lambda t, i, v: t[:i] + (v,) + t[i + 1:]
mask = lambda f: sum(1 << b for b in THREE if f(b))


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def moves(s, plan, drop):
    """s: states of block and nonce, free kits, and for each attempt its phase, Top called, bits sent, kit and Open taken. Gives (move, batch, void, next state)."""
    items, kits, att = s
    named = lambda b: [i for i in (0, 1) if plan[b][i]]
    carried = lambda b: [i for i in (0, 1) if plan[b][i] == "carried"]

    def close(s, b):
        return tuple("free" if x == ("bound", b) else x for x in s[0]), s[1], put(s[2], b, (SHUT,) + s[2][b][1:])

    def lose(s, i):
        t = close(s, s[0][i][1]) if s[0][i][0] == "bound" else s
        return (put(t[0], i, "gone"),) + t[1:]

    def mark(it, i, b, rule):
        return it if rule == drop else put(it, i, ("spent", b))

    for i in (0, 1):
        if items[i] not in ("none", "gone"):
            yield "drop", 0, 0, lose(s, i)
    yield "restart", 0, 0, (tuple(x if x == "none" else "gone" for x in items), kits, tuple(a if a[0] <= IDLE else (SHUT,) + a[1:] for a in att))
    for b, (phase, top, bits, kit, opened) in enumerate(att):
        to = lambda *a: put(att, b, a)
        serves = lambda i: items[i] == ("bound", b) or i == 0 and items[0] == ("spent", b)
        if phase == IDLE and all(items[i] == "free" or items[i][0] == "bound" or drop == "test of the lock" and items[i][0] == "locked" for i in carried(b)):
            t = s
            for i in carried(b):
                t = close(t, t[0][i][1]) if t[0][i][0] == "bound" else t
            yield "vouch", b, 0, (tuple(("locked", b) if i in carried(b) and drop != "lock" else x for i, x in enumerate(t[0])), kits, put(t[2], b, (LIVE,) + att[b][1:]))
        if phase == LIVE:
            t = (items, kits, to(SHUT, *att[b][1:]))
            for i in carried(b):
                t = lose(t, i)
            yield "timeout", b, 0, t
            kept = "free" if drop == "lock" else ("locked", b)
            it = tuple(("bound", b) if plan[b][i] == "new" or plan[b][i] and x == kept else x for i, x in enumerate(items))
            t = (it, kits, to(READY, *att[b][1:]))
            yield "Take", b, 0, t if all(it[i] == ("bound", b) for i in named(b)) else close(t, b)
            if plan[b][0]:
                yield "Take", b, 1, close(lose(t, 0), b)
        if READY <= phase <= GOING:
            yield "close", b, 0, close(s, b)
        if phase == READY:
            yield "Top", b, 0, (items, kits, to(TOPPED, True, bits, kit, opened))
        if phase == TOPPED:
            yield "reply", b, 0, (items, kits, to(GOING, top, bits, kit, opened))
        if phase == GOING and plan[b][0] and serves(0):
            yield "bits", b, 0, (mark(items, 0, b, "block at step 2"), kits, to(GOING, top, True, kit, opened))
        if phase == GOING and kit is None:
            for k in (0, 1):
                if kits[k]:
                    yield "Mask with kit %d" % k, b, 0, (items, kits if drop == "kit at step 3" else put(kits, k, False), to(GOING, top, bits, k, opened))
        if phase == GOING and kit is not None and not opened and all(serves(i) for i in named(b)):
            it = items
            for i in named(b):
                it = mark(it, i, b, ("blocks at step 4", "nonce at step 4")[i])
            yield "Open", b, 0, (it, kits, to(GOING, top, bits, kit, True))


def search(job):
    """All states of one plan of requests, up to a swap of the signers. Gives their number, the faults, and a shortest run to the fault 'until', at which it stops."""
    plan, drop, until = job
    ids, states, facts, steps = {}, [], [], []
    block, nonce = mask(lambda b: plan[b][0]), mask(lambda b: plan[b][1])
    twin = mask(lambda b: b and plan[b] == plan[b - 1])
    share = [(block if block >> b & 1 else 0) & ~(1 << b) | (nonce if nonce >> b & 1 else 0) & ~(1 << b) for b in THREE]

    def name(s):
        if s not in ids:
            a = s[2]
            ids[s] = len(states)
            states.append(s)
            steps.append(None)
            facts.append((mask(lambda b: a[b][0] > IDLE), mask(lambda b: a[b][1]), mask(lambda b: a[b][2]), mask(lambda b: READY <= a[b][0] <= GOING),
                          *(mask(lambda b: a[b][3] == k) for k in (0, 1)), *(mask(lambda b: a[b][3] == k and a[b][4]) for k in (0, 1))))
        return ids[s]

    @cache
    def stale(t, gone):
        s = states[t]
        return name(s[:2] + (tuple((STALE,) + a[1:] if a[0] == IDLE and gone >> b & 1 else a for b, a in enumerate(s[2])),))

    first = "none" if any(p[0] == "new" for p in plan) else "free" if block else "gone"
    start = name(((first, "free" if nonce else "gone"), (True, True), ((IDLE, False, False, None, False),) * 3))
    root = (start << 20 | start) << 6
    seen, level, found, twice = {root: None}, [root], set(), lambda m: m & (m - 1)
    while level:
        ahead = []
        for x in level:
            pair, earlier, voids = (x >> 26, x >> 6 & 0xFFFFF), x >> 3 & 7, x & 7      # earlier: attempts that share an item with a batch that went on later
            f, g = facts[pair[0]], facts[pair[1]]
            on, opened = f[0] & g[0], f[6] & g[6] | f[7] & g[7]
            reads = (f[2] & g[2] | opened) & block
            faults = {"two attempts read the block": twice(reads), "two views open the nonce": twice(opened & nonce), "two Masks on one kit are complete": twice(f[4] & g[4]) or twice(f[5] & g[5]),
                      "an earlier attempt is open": (f[3] | g[3]) & earlier, "an attempt reads the block of a void one": reads and voids}
            found.update(k for k, v in faults.items() if v)
            if until in found:
                return len(seen), found, story(seen, x)
            for who in (0, 1):
                me, peer = pair[who], pair[1 - who]
                if steps[me] is None:
                    steps[me] = [(m, 1 << b, v, name(t)) for m, b, v, t in moves(states[me], plan, drop)]
                for m, bit, v, t in steps[me]:
                    extra = [earlier << 3 | voids]
                    if m == "Take" and (not on & bit or bool(voids & bit) != v) or m == "reply" and not facts[peer][1] & bit:
                        continue
                    if m == "vouch" and bit & twin and not (f[0] | g[0]) & bit >> 1 or m == "Mask with kit 1" and not f[4] | g[4]:      # of two like batches or kits, the first comes first
                        continue
                    if m in ("vouch", "restart"):
                        t = stale(t, facts[peer][0])
                    if m == "vouch" and facts[peer][0] & bit:      # the batch goes on, and its attempt may be void
                        near = share[bit.bit_length() - 1]
                        found.update(k for k, v in {"a batch goes on after a read or an opened view": block & bit and reads or nonce & bit and opened & nonce,
                                                    "a batch goes on after a step 4": (f[6] | f[7] | g[6] | g[7]) & near}.items() if v)
                        extra = [(earlier | on & near) << 3 | voids | y for y in (0, bit)[:1 + bool(block & bit)]]
                        if until in found:
                            return len(seen), found, story(seen, x, (me, t, peer, m, bit, 0))
                    for e in extra:
                        y = (min(t, peer) << 20 | max(t, peer)) << 6 | e
                        if y not in seen:
                            seen[y] = until and (x, (me, t, peer, m, bit, e & ~voids & 7))
                            ahead.append(y)
        level = ahead
    return len(seen), found, None


def story(seen, x, *last):
    """The run that leads to x, as moves of the signers A and B."""
    run, at, out = list(last), [0, 0], []
    while seen[x]:
        x, move = seen[x]
        run.insert(0, move)
    for me, t, peer, m, bit, void in run:
        j = int(at != [me, peer])
        at[j] = t
        out.append("AB"[j] + " " + m + " %d" % bit.bit_length() * (m not in ("drop", "restart")) + " (void)" * bool(void))
    return out


KINDS = [(x, y) for x in ("carried", None) for y in ("carried", None)]
PLANS = [p for c in combinations_with_replacement(KINDS, 3) if all(sum(bool(x[i]) for x in c) != 1 for i in (0, 1))
         for p in [c] + [put(c, b, ("new", c[b][1])) for b in THREE if c[b][0] and c[b] not in c[:b]]]
show = lambda plan: "; ".join(" and ".join(x for x in ({"carried": "block", "new": "new block"}.get(p[0]), p[1] and "nonce") if x) or "neither" for p in plan)
BLOCK, NONCE, KIT, VOID = "two attempts read the block", "two views open the nonce", "two Masks on one kit are complete", "an attempt reads the block of a void one"


def shortest(pool, drop, fault):
    runs = [(len(r[2]), show(p), r[2]) for p, r in zip(PLANS, pool.map(search, [(p, drop, fault) for p in PLANS], 1)) if r[2]]
    check("control, %s: %s under %d plans" % (drop, fault, len(runs)), runs)
    print("      on %s: %s" % (min(runs)[1], ", ".join(min(runs)[2])) if runs else "", flush=True)
    return {r[1] for r in runs}


if __name__ == "__main__":
    with Pool(4) as pool:
        print("1. The whole search, over %d plans of requests" % len(PLANS))
        for drop in (None, "lock", "test of the lock"):
            res = pool.map(search, [(p, drop, None) for p in PLANS], 1)
            found = set().union(*(r[1] for r in res))
            check("%s: %s states; %s" % ("no " + drop if drop else "all rules", format(sum(r[0] for r in res), ","), "; ".join(sorted(found)) or "no fault"), not found & {BLOCK, NONCE, KIT} if drop else not found)
        print("2. One rule dropped: the plans with a fault, and a shortest run. The number after a move is its batch")
        hit = [shortest(pool, drop, fault) for drop, fault in (("block at step 2", BLOCK), ("kit at step 3", KIT), ("nonce at step 4", NONCE), ("blocks at step 4", BLOCK))]
        both = {show(p) for p in PLANS if p[0][0] and all(bool(x[0]) == bool(x[1]) for x in p)}
        check("in the %d plans whose batches name block and nonce together or neither, each mark of step 4 covers the other" % len(both), both <= hit[0] and not both & (hit[2] | hit[3]))
        for drop, fault in (("lock", "a batch goes on after a step 4"), ("lock", VOID), ("test of the lock", VOID)):
            shortest(pool, drop, fault)
    sys.exit(1 if bad else 0)
