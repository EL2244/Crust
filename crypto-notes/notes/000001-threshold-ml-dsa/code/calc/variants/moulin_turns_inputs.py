"""Majority Moulin on a chain (proofs/adaptive-moulin-majority-ahead.md, section 10): places and coordinators that take messages, and plays for the rows of Table D.

Run:  python3 moulin_turns_inputs.py   (about two minutes)

The plays are the moves of Table 5 in section 12 of that file. Each runs under all rules, where it must fail, and with the rules of its row dropped, where a line counts the plays that work.
Real: jobs, ranks, bars, tickets, queues and rates as Table D gives them, with a view for each place and one clock step for each block.
Ideal: key generation, the rounds inside a run, signing, cells, hashes and signatures. A run takes no time, all blocks are final, clocks agree, and operators enter the first key that is established.
Small: a place gives no answer above eight rows and binds four tickets. A play has lists of four with at most one fallen place each, of seven with two, or of ten with three.
Fallen places coordinate, fall silent or send what the play names, and keep the tests that have no name. The network drops or delays the messages that the play names, and delivers all others at once.
The lines that begin with "under all rules" play moves that no rule stops, since the rules claim no progress, no single sharing and no single signature for a height.
Left out: fillers, lists that return or do not count, drift of clocks, the length of a phase, the KEM, tags and forms in bytes.
"""
import sys

from _moulin_turns_plays import *

P = lambda f, *a: lambda net: f(net, *a)
RUNS, UNSIGNED, STUCK, LATE, STRAY, ROWS, KEPT, FAILS, MORE = ("a run over the pace or outside the ranks", "no further signature", "the key does not move", "the key has not moved by the end of the epoch", "a further sharing is stored",
                                                               "rows pass the cap", "more is kept in memory than the bound", "an honest run fails", "failed batches pass j + 1")
NOROW = "a place has no row after three rounds or more"
TABLE = (
    ("time from the clock", RUNS, [P(burst, "time")]),
    ("height from the view", STRAY + " while all are timely", [P(stray, "top")]),
    ("the signature comes first", FAILS, [unheard]),
    ("the key gives tr", UNSIGNED, [P(far, "key")]),
    ("the verifier accepts", UNSIGNED, [P(far, "junk")]),
    ("the string is formed", UNSIGNED, [P(far, "string")]),
    ("the highest is held", RUNS, [older]),
    ("the signature goes beside answers", "a place lacks a signature after two gaps", [P(withheld, "late")]),
    ("the base follows the view", UNSIGNED, [P(withheld, "")]),
    ("the key job is open", STRAY + " while all are timely", [P(stray, "")]),
    ("a channel holds fresh bytes of the place", "a recorded invitation is admitted after a restart", [replay]),
    ("the name of a channel lapses", "an invitation is admitted two gaps late", [overdue]),
    ("at least four attempts", RUNS, [P(burst, "zero")]),
    ("base 0 for a list named before", STUCK, [P(late_rank, "named")]),
    ("base 0 while the voters lack the key", STUCK, [P(late_rank, "voters")]),
    ("the rank is formed", RUNS, [P(outside, "copy")]),
    ("the rank is in range", RUNS, [P(outside, "")]),
    ("the rank has opened", STRAY + " while all are timely", [P(stray, "")]),
    ("the batch size", KEPT, [P(large, "size")]),
    ("four at other ranks", KEPT, [P(large, "rank")]),
    ("the bar has passed", RUNS, [P(burst, "")]),
    ("the bar counts attempts", RUNS, [P(burst, "size")]),
    ("a bar names nothing else", RUNS, [P(burst, "name"), P(burst, "height"), other_old]),
    ("a bar names its coordinator", STUCK, [crowd]),
    ("a second side passes", UNSIGNED, [launch]),
    ("a second side has the same invitation", RUNS, [P(sides, "other")]),
    ("a second side comes once", RUNS, [P(sides, "half"), P(sides, "alone")]),
    ("a second side comes once, a second side is missing", RUNS, [P(sides, "again")]),
    ("a second side comes once, a second side needs a live run", RUNS, [P(sides, "stored")]),
    ("a ticket names the sender", STUCK, [burn]),
    ("a ticket is recent", STUCK, [use_up]),
    ("the cap on tickets", STUCK, [buried]),
    ("the cap on tickets", "the key neither signs nor moves", [buried_two]),
    ("the echo binds a ticket", STUCK, [outage]),
    ("marks of tickets are on disk", ROWS, [P(pile, "restarts")]),
    ("a spent ticket is refused, one confirmation for a ticket", ROWS, [P(pile, "")]),
    ("a ticket serves one old committee", "more sharings are stored than there are tickets", [two_olds]),
    ("one run for each coordinator", KEPT, [P(large, "many")]),
    ("named shares stay", UNSIGNED, [launch]),
    ("other shares go", KEPT, [heap]),
    ("drop after an epoch", KEPT, [leftover]),
    ("shares outlast the bar", UNSIGNED, [P(launch, 8)]),
    ("it asks often while the key job is open", STRAY + " while all are timely", [P(stray, "")]),
    ("no request after a newer one", NOROW, [held_back]),
    ("an answer names its asker", NOROW, [turned]),
    ("the number rises over a start", NOROW, [recount]),
    ("each opening once", UNSIGNED, [P(reopen, "again")]),
    ("no opening after a newer one", "no signature in the three epochs after the hold", [P(reopen, "held")]),
    ("one answer in half a gap", "more answers than the rate", [P(flood, "answers")]),
    ("cells and sheets are paced", "more cells or sheets than the rate", [P(flood, "cells"), P(flood, "sheets")]),
    ("it starts late", FAILS, [P(lagging, "move"), P(lagging, "")]),
    ("it rests", STRAY, [restless]),
    ("it keeps the pace", UNSIGNED, [P(cycle, "")]),
    ("an allowance for delay", "no signature in five epochs", [P(cycle, "delay")]),
    ("the size reads both views", FAILS, [jump]),
    ("it waits after a start", FAILS, [restart]),
    ("the highest old committee", STUCK, [stale]),
    ("it keeps to the first sharing", MORE, [switch]),
    ("a new pick takes another ticket", LATE, [repick]),
    ("a queue names no height", MORE, [heights]),
    ("no sharing in the queues of a launch", UNSIGNED, [silent_launch]),
    ("round 9 spends the ticket", LATE, [P(spoiled, 46)]),
    ("its notes on tickets are on disk", LATE, [crash]),
    ("it clears the queues", STUCK, [P(spoiled, 95)]),
    ("it retires a batch", FAILS, [aged]),
    ("signers get time to see the block", FAILS, [P(lagging, "")]),
    ("it sends each signature", "a height is signed twice", [twice]),
)
IDLE = [(r, r, [P(pile, ""), P(pile, "count")]) for r in ("a spent ticket is refused", "one confirmation for a ticket")]
IDLE += [(r, r, [P(sides, x) for x in ("again", "stored", "half", "alone")]) for r in ("a second side is missing", "a second side needs a live run")]


def honest(plan, bad=(), cut=(), lag="", restarts=False, **more):
    """The key reaches the last list, each last block but the newest is signed or else a due block of the epoch after it, and old places erase."""
    def run(net):
        w = World(net, plan, bad, **more)
        w.cut, w.lag, E = mute(*cut), lambda p: p.name in lag, w.st["E"]
        for h in range(len(w.blocks)):
            w.to(h)
            if restarts and h % E == 3:
                [(w.p[x].start(), w.leads[x].start()) for x in list(w.leads)[h // E::5]]
        ends = [h for h in range(E * w.st["launch"] + E - 1, len(w.blocks) - E, E)]
        ok = all(any(h <= x < h + E for x, _ in w.signed) for h in ends) and w.moved(plan[-1]) and all(p.gone for k in set(plan) - {plan[-1]} for p in w.honest(k))
        print("%s, fallen %d: %d signatures, %d runs failed, at most %d rows at a place of the last list" % (" ".join(plan), len(bad), len(w.signed), w.failed(), w.rows(plan[-1])), flush=True)
        return ok
    return run


def walk(seed, drop=()):
    """Random resharings by the fallen first line of the last list, from two old committees, on random sets and with two tasks on one invitation. It has rank 0 up to block 14, and from block 15 honest places refuse it on its rank. It gives the sharings that honest places stored under each ticket."""
    net = Net(seed, drop)
    A, B, C = ("abcdefg%d" % e for e in range(3))
    w = World(net, [A, B, C], [(k, x) for k in (A, B, C) for x in "ab"], leads=False, pi=1)
    name, ticket, rng = {A: w.name, B: w.plant(B)}, {}, net.rng
    w.cut = lambda a, b, act, m: act == "answer" and (a.desc == w.desc(A) or b.desc == w.desc(C))
    some = lambda xs: sorted(int(x) for x in rng.permutation(xs)[:int(rng.integers(5, 8))])

    def hook():
        L, old = w.driver(C, "a"), (A, B)[int(rng.integers(2))]
        inv = dict(kind="move", old=w.desc(old), new=w.desc(C), name=name[old], ticket=("a", int(rng.choice(L.p.lasts(w.height)[-2:]))), salt=L.fresh())
        chans = L.invite(inv, [(d, j) for d in ("new", "old") for j in {1, 2, *some(range(1, 8))}], w.desc(C))
        for _ in range(2):
            S, S2 = (some([j for d, j in chans if d == x]) for x in ("old", "new"))
            task, _ = L.run(inv, chans, S, S2, w.pk)
            ticket[H(task)] = inv["ticket"]
            L.hand(task, chans, L.confirm(task, chans))
    w.to(7).hook = hook
    stored = {x["rid"] for p in w.to(30).honest(C) for x in p.disk.values()}
    return [sum(ticket[r] == t for r in stored) for t in set(ticket.values())]


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    S1, S2, S3 = "abcdefg", "abcdehi", "abcdehj"
    runs = [honest([K1, K1, K2, K3], begun=False, launch=1), honest([K1, K2, K3], ((K1, "a"), (K2, "a"), (K3, "b")), ("task",), E=12), honest([K1, K2, K3], ((K1, "b"), (K2, "e")), ("confirm", "approve"), E=16),
            honest([S1, S2, S3], lag="bd", E=12, step=3), honest([S1, S2, S3], ((S1, "a"), (S1, "b"), (S2, "a"), (S2, "c"), (S3, "b"), (S3, "c")), ("task", "answer"), E=24, step=8), honest([K1, K2, K3], restarts=True, E=16),
            honest([S1, K1, S2], begun=False, E=16), honest([K1, K1, K2], ((K1, "d"), (K2, "a")), ("task",), begun=False, E=24)]
    controls(check, [(r, "%s: %s" % (r, x), p) for r, x, p in TABLE], IDLE, runs)
    check("under all rules the fallen rank 1 has a further sharing stored if the network drops one round of requests", stray(Net(), "dropped"))
    capped = [P(used_up, "fallen"), P(used_up, "honest"), used_up_launch]
    check("under all rules four bound tickets keep the key on the first list until a third is named, by a fallen rank or by honest runs, and leave a launch with no signature", all(p(Net()) for p in capped))
    check("control: none of these three works with the cap on tickets dropped", not any(p(Net(0, ["the cap on tickets"])) for p in capped))
    blocks = lambda need, start: next(k for k in range(99) if 33 * (k + start) >= need)      # each rank has start tickets at first, and one more with each last block
    print("33 ranks among 100 pass 1,024 rows after %d last blocks and bind 512 tickets after %d; after %d and %d if they open only at the first of these blocks" % (blocks(1025, 2), blocks(512, 2), blocks(1025, 1), blocks(512, 1)))
    walks = [walk(i) for i in range(20)]
    check("walks in which no ticket gives two sharings: %d of 20, with %d sharings" % (sum(max(x) <= 1 for x in walks), sum(map(sum, walks))), all(max(x) <= 1 for x in walks) and sum(map(sum, walks)) > 20)
    check("control: some walk fails without the rules on spent tickets, and some without the rule on old committees",
          all(any(max(walk(i, d)) > 1 for i in range(20)) for d in (("a spent ticket is refused", "one confirmation for a ticket"), ("a ticket serves one old committee",))))
    check("under all rules: a restart frees one more run inside the bar, and there is none without the restart", freed(Net()) and not freed(Net(), False))
    check("under all rules: a fallen rank that shows each signature to one place only spoils more than 2j + 1 batches, and not if it shows none", shown(Net()) and not shown(Net(), False))
    check("under all rules: a delay of two steps, above the allowance of one, leaves five epochs with no signature", cycle(Net(), "delay", 2))
    check("under all rules: a height is signed twice if the network drops the signatures too", twice(Net(), ("answer", "signature")))
    print("%d plays in %d rows that work, and %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), len(IDLE)))
    sys.exit(0 if all(good) else 1)
