"""A search over the schedules of the rules on items of robust Serac (proofs/serac-robust.md, Lemma 2, Tables B to D and section 6).

Run:  python3 names_serac_schedules.py        (about three minutes on four cores; it needs a C compiler)

Four holders, of which holder 0 is corrupt. The search follows one stage item, which batch 0 makes, and one nonce, which all hold free. Each
batch has one attempt, three or four preparers and three signers among them, and names the item, the nonce or both. The coordinator picks each
Join, tally, lock, ready, fail, Open, drop, Top, stage, Release, audit and close, at any honest holder and in any order.
The model has states and no values. It has no kits, voids or held attempts. A batch goes on when all its honest preparers have joined, which is
their commit. A reveal is no move: a root is free, so a holder can be made to reveal before it fails, and a pass of Join waits for the commits
alone. This pass and the commit in the last tally are one move. All other replies are true and equal, since this completes the most calls.
A block opens when its honest openers have sent, among two signers in a cycle. An audit reads its items when all honest signers have joined it,
and one Open shows the stage item. A batch that does not name the stage item has no Open, no token and no wait for its last tally, which only
adds schedules. A fail after ready moves no item, and is a move only where its rule is left out. Each control also compares short and full forms.
"""
import sys
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from itertools import combinations, permutations, product

from _item_search import AFTER, BEFORE, Party, search

ITEM, NONCE, FREE, GONE, bad = 0, 1, ("free",), ("gone",), []      # gone: spent, dropped or never held
CALLS = "joins", "commits", "locks", "fails", "opens", "token", "stage", "releases", "audits"
bit = lambda call, k: 1 << (4 * CALLS.index(call) + k)
SETS = [(P, S) for n in (3, 4) for P in combinations(range(4), n) for S in combinations(P, 3)]
TWICE = {("block", "block"): "a block opens twice", ("release", "release"): "two Releases on the nonce", ("block", "spoil"): "a block opens on an item of a spoiled batch",
         ("audit", "block"): "a block opens on an item that an audit shows", ("audit", "release"): "a Release on a nonce that an audit shows",
         ("audit", "top"): "an audit shows an attempt on which Top was sent"}


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


@lru_cache(None)
def holder(roles, names, inside, drop):
    """roles[k]: signer, helper or None. names[k]: what batch k names. inside[j][k]: the signers of batch j prepare batch k."""
    on = lambda rule: rule not in drop

    def close(items, phase, mark, k):      # it frees the items that are still bound to this attempt, and leaves the mark
        phase[k] = "closed" if roles[k] == "signer" else phase[k]
        for x in (ITEM, NONCE):
            items[x] = FREE if items[x] == ("bound", k) or x in names[k] and not on("a close frees bound items only") else items[x]
        return mark if on("the mark outlasts a close") or mark[0] != k else (k, False)

    def fail(items, k):      # it acts only on items that are locked to this batch
        for x in (ITEM, NONCE):
            if items[x] == ("locked", k) or x in names[k] and not on("fail on locked items only"):
                items[x] = FREE if x == NONCE or not on("fail drops a stage item") else GONE

    def moves(state):
        items0, batch0, phase0, mark0, calls = state      # mark: the batch of the last attempt that bound the item, and whether the token has shown there
        new = lambda: (list(items0), list(batch0), list(phase0))
        done = lambda items, batch, phase, mark=mark0, more=0: (tuple(items), tuple(batch), tuple(phase), mark, calls | more)
        for k, role in enumerate(roles):
            if role is None:
                continue
            at, carried, keeps = batch0[k], [x for x in names[k] if (x, k) != (ITEM, 0)], role == "signer" or on("a helper keeps states")
            if at == "none" and all(items0[x][0] in ("free", "bound") for x in carried) and not (ITEM in carried and mark0[1] and not inside[mark0[0]][k] and on("the rule on S")):
                (items, batch, phase), mark = new(), mark0
                for x in carried:
                    if items[x][0] == "bound" and on("the close at Join"):
                        mark = close(items, phase, mark, items[x][1])
                for x in carried:
                    items[x] = ("locked", k) if keeps else items[x]
                batch[k] = "joined"
                yield f"joins {k}", done(items, batch, phase, mark, bit("joins", k)), None
            step = lambda to, call: done(items0, batch0[:k] + (to,) + batch0[k + 1:], phase0, mark0, bit(call, k))
            if at == "joined" and ITEM in names[k]:
                yield f"passes Join {k} and commits", step("committed", "commits"), ("joins", k, "preparers")
            if at == ("committed" if ITEM in names[k] else "joined"):
                yield f"locks {k}", step("locked", "locks"), ("commits" if ITEM in names[k] else "joins", k, "preparers")
            if at in ("joined", "committed", "locked") or at == "ready" and not on("fail on locked items only"):
                items, batch, phase = new()
                fail(items, k)
                batch[k] = "may open" if at == "committed" else "ended"
                yield f"fails {k}", done(items, batch, phase, mark0, bit("fails", k)), None
            if at in ("committed", "may open") or at == "locked" and ITEM in names[k] and not on("Open before the lock"):
                items, batch, phase = new()
                fail(items, k) if at != "may open" else None
                batch[k] = "ended"
                yield f"opens {k}", done(items, batch, phase, mark0, bit("opens", k) | bit("fails", k)), None
            if at == "locked":
                (items, batch, phase), mark = new(), mark0
                for x in names[k]:
                    if x not in carried or keeps and items[x] == ("locked", k):
                        items[x], mark = ("bound", k), (k, False) if x == ITEM else mark
                batch[k] = "ready"
                if role == "signer":
                    phase[k] = "ready"
                    if any(items[x] != ("bound", k) for x in names[k]):
                        mark = close(items, phase, mark, k)
                yield f"is ready in {k}", done(items, batch, phase, mark), ("locks", k, "preparers") if on("preimages") else None
            at, bound = phase0[k], lambda x: x not in names[k] or items0[x] == ("bound", k)
            if at in ("ready", "top", "staged"):
                items, batch, phase = new()
                mark = close(items, phase, mark0, k)
                yield f"closes {k}", done(items, batch, phase, mark), None
            if at == "ready":
                items, batch, phase = new()
                phase[k] = "top" if ITEM in names[k] else "staged"
                yield f"sends Top {k}", done(items, batch, phase, (k, on("the mark at Top")) if mark0[0] == k else mark0, bit("token", k) * (ITEM in names[k])), None
            if (at == "ready" or at == "top" and not on("no audit after Top")) and bound(ITEM) and bound(NONCE):
                items, batch, phase = new()
                for x in names[k]:
                    items[x] = GONE if on(("(A1) drops the stage item", "(A1) drops the nonce")[x]) else items[x]
                mark = close(items, phase, mark0, k)
                yield f"joins the audit of {k}", done(items, batch, phase, mark, bit("audits", k)), None
            if at == "top" and (bound(ITEM) or not on("a bound stage item")):
                items, batch, phase = new()
                items[ITEM] = GONE if ITEM in names[k] and on("the mark on a stage item") else items[ITEM]
                phase[k] = "staged"
                yield f"sends the stage of {k}", done(items, batch, phase, mark0, bit("stage", k)), ("token", k, "signers") if on("tokens of all signers") else None
            if at == "staged" and (bound(NONCE) or not on("a bound nonce")):
                items, batch, phase = new()
                items[NONCE] = GONE if NONCE in names[k] and on("the mark on a nonce") else items[NONCE]
                mark = close(items, phase, mark0, k)
                yield f"sends Release {k}", done(items, batch, phase, mark, bit("releases", k)), None
        for x in (ITEM, NONCE):
            if items0[x] != GONE:
                (items, batch, phase), mark = new(), mark0
                items[x] = GONE
                if items0[x][0] == "bound" and phase0[items0[x][1]] in ("ready", "top", "staged", "none"):
                    mark = close(items, phase, mark, items0[x][1])
                yield f"drops the {('stage item', 'nonce')[x]}", done(items, batch, phase, mark), None
    return Party(((GONE, FREE if any(NONCE in n for n in names) else GONE), ("none",) * len(roles), ("none",) * len(roles), (None, False), 0), moves)


def run(sets, names, drop=(), stop=(), spared=1 << NONCE, short=True):
    K, honest = range(len(sets)), (1, 2, 3)
    inside = tuple(tuple(set(sets[j][1]) <= set(sets[k][0]) for k in K) for j in K)
    parties = [holder(tuple("signer" if h in S else "helper" if h in P else None for P, S in sets), names, inside, drop) for h in honest]
    parties = [p.short if short else p for p in parties]
    of = lambda call, k, who: [bit(call, k) * (h in who) for h in honest]
    events = []
    for k, (P, S) in enumerate(sets):
        both = sum(1 << x for x in names[k])
        events += [(of("joins", k, P), k, both, True, None), (of("audits", k, S), k, both, False, ("audit", k, both))]
        if ITEM in names[k]:
            events += [(of("stage", k, (S[b], S[(b + 1) % 3])), k, 1 << ITEM, False, ("block", k, 1 << ITEM, b)) for b in range(3)]
            events += [(of("opens", k, (h,)), k, 1 << ITEM, False, ("spoil", k, 1 << ITEM)) for h in honest if h in P]
            events += [(of("token", k, (h,)), k, 0, False, ("top", k, 0)) for h in honest if h in S]
        if NONCE in names[k]:
            events += [(of("releases", k, S), k, 1 << NONCE, False, ("release", k, 1 << NONCE))]

    def clash(a, b):
        if {a[0], b[0]} == {"audit", "top"} and a[1] == b[1]:
            return TWICE["audit", "top"]
        if not a[2] & b[2] or a[:2] == b[:2]:
            return None
        if a[0] == b[0] == "block" and a[3] != b[3]:
            return "two blocks of the item open for two attempts"
        return TWICE.get(tuple(sorted((a[0], b[0]))), "an item shows twice, by audits or spoils")
    return search(parties, lambda w: of(w[0], w[1], sets[w[1]][w[2] == "signers"]), events, clash, stop, spared, lambda k: of("fails", k, sets[k][1]))


def classes(names):
    """One setting from each class under a renaming of the honest holders and of batches that name the same items (batch 0 makes the stage item)."""
    K = range(len(names))
    turns = [t for t in permutations(K) if all(names[t[k]] == names[k] for k in K) and (t[0] == 0 or ITEM not in names[0])]
    maps = [(0,) + p for p in permutations((1, 2, 3))]
    form = lambda sets: min(tuple(tuple(tuple(sorted(m[h] for h in x)) for x in sets[k]) for k in t) for m in maps for t in turns)
    return sorted({form(s) for s in product(SETS, repeat=len(names))})


I, N, B = (ITEM,), (NONCE,), (ITEM, NONCE)
show = lambda names: ", ".join({I: "item", N: "nonce", B: "both"}[n] for n in names)
pool, met = ThreadPoolExecutor(4), lambda out: set().union(*(x[0] for x in out))
every = lambda names, drop=(), short=True: list(pool.map(lambda s: run(s, names, drop, short=short), classes(names)))
told = lambda sets, path: "preparers and signers " + "; ".join("".join(map(str, P)) + ", " + "".join(map(str, S)) for P, S in sets) + ": " + ", ".join(f"{h + 1} {s}" for h, s in path)
TWO, THREE = [(B, B), (B, I), (B, N), (I, B), (I, I), (N, N)], [(B, B, B), (B, B, I), (B, B, N), (B, I, I), (B, I, N), (B, N, N), (I, B, B), (I, B, I), (I, B, N), (I, I, I), (N, N, N)]
print("1. All rules. A mix in which no batch names both items follows from the mixes on one item")
for names, short in [(n, False) for n in TWO] + [(n, True) for n in THREE + [(I, I, I, I)]]:
    out = every(names, (), short)
    check(f"{show(names)}: {len(out)} classes of {8 ** len(names):,} settings, {sum(x[1] for x in out):,} states{' of short forms' * short}; faults: {', '.join(sorted(met(out))) or 'none'}", not met(out))
print("   Fail frees a nonce. So the two faults on order skip, for the nonce, a batch that one of its honest signers has failed. With such batches both occur, and the last to join may then pass Join and enter:")
for fault in (AFTER, BEFORE):
    n, sets, path = min((len(x[2]), s, x[2]) for s in classes((N, N)) for x in [run(s, (N, N), (), (fault,), 0, False)] if x[2])
    print(f"   {fault}, in {n} moves; {told(sets, path)}")

print("2. Controls: a rule is left out, or two that a plus joins")
for rule, want in (("the rule on S", 1), ("the mark outlasts a close", 1), ("fail drops a stage item", 1), ("a helper keeps states", 1), ("(A1) drops the nonce", 1),
                   ("tokens of all signers", 1), ("the mark at Top", 1), ("the close at Join", 1), ("preimages", 1), ("Open before the lock", 1), ("the mark on a stage item", 1), ("the mark on a nonce", 1),
                   ("(A1) drops the stage item", 1), ("fail on locked items only", 1), ("a close frees bound items only", 1), ("no audit after Top", 1), ("a bound stage item", 0), ("a bound nonce", 0), ("the close at Join + a bound nonce", 1)):
    drop, other = tuple(rule.split(" + ")), set()
    same = all(met(every(n, drop)) == met(every(n, drop, False)) for n in ((B, B), (N, N)))
    for names in ([] if len(drop) > 1 else [(I, I)]) + [(N, N), (B, B), (B, I), (B, N), (I, B), (I, I, I), (N, N, N), (B, B, B)]:
        out = every(names, drop)
        fault, other = next((x for x in TWICE.values() if x in met(out)), None), other | met(out)
        if fault:
            break
    if fault:
        hits = [s for s, x in zip(classes(names), out) if fault in x[0]]
        n, sets, path = min((len(x[2]), s, x[2]) for s, x in zip(hits, pool.map(lambda s: run(s, names, drop, (fault,), short=False), hits)))
        check(f"control, {rule}: {fault}, on batches that name {show(names)}, in {n} moves; {told(sets, path)}", want and same)
    else:
        check(f"control, {rule}: no fault on two batches, or on three that name the same items", not want and same and not other)
    holder.cache_clear()
sys.exit(1 if bad else 0)
