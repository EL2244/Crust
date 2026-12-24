"""Collector sums at 67 of 100: f cheaters spoil four views of each honest leader in a row, a stall of about 4N views.

Run: python3 attacks-collector-sums-stall.py

The rules (ideas/chain/obstacles.md#summed-votes).
Leaders take turns. The collectors of a view are its leader and the next leader.
Each collector keeps its own list of misses, and a miss expires after W views. Its base set is the T validators with
the fewest misses, and ties go to those who answer first. A certificate may swap up to three members that do not
answer for validators that did. If more than three members of the leader's base set are silent, the round fails
and the leader charges each of them a miss. The next leader cannot charge silence, since a corrupt leader may have
kept the proposal from honest validators. After a failed round the leader retries once, on spare commitments, with a
base set drawn in the same way from those who answered, and it charges in the same way.

The move. Cheaters answer first, so they sit in each base set until they are charged. They never answer the next
leader, which costs them nothing. At an honest leader, four cheaters that it has not charged stay silent in the first
round and four more in the retry. Misses are local, so the same eight serve at each leader of one turn, and 33
cheaters last for four turns. Corrupt leaders propose nothing. The judge counts views with no certificate.
Controls: three silent cheaters in a round; seven cheaters in all; and misses that all collectors share, as an ideal
board would give them.

Ideal: all cryptography, and timely links. A round is a count of answers. W = 4,096 is a choice, and it sets only
how often the stall returns. Finalize votes are left out, since no view of the stall reaches them.
"""
import random

N, SWAPS = 100, 3
T = N - (N - 1) // 3


class Collector:
    def __init__(self, misses, life, late):
        self.misses, self.life, self.late = misses, life, late

    def count(self, seat, view):
        return sum(view < made + self.life for made in self.misses.get(seat, ()))

    def round(self, seats, silent, view, charges):
        """True if a certificate forms."""
        base = sorted(seats, key=lambda s: (self.count(s, view), self.late(s)))[:T]
        missing = [s for s in base if s in silent]
        if len(missing) > SWAPS and charges:
            for s in missing:
                self.misses.setdefault(s, []).append(view)
        return len(missing) <= SWAPS


def run(seed, cheaters=33, strike=4, shared=False, life=4096, views=2 * 4096 + 600):
    """The views that end with no certificate, and those of them that have an honest leader."""
    corrupt, board = set(random.Random(seed).sample(range(N), cheaters)), {}
    collectors = {s: Collector(board if shared else {}, life, lambda s: s not in corrupt) for s in range(N)}
    struck = {s: board if shared else {} for s in range(N)}  # the cheaters' own record of where each was silent
    lost = []
    for view in range(views):
        leader, after = view % N, (view + 1) % N
        if leader in corrupt:
            lost.append(view)
            continue
        fresh = [s for s in sorted(corrupt) if not any(view < made + life for made in struck[leader].get(s, ()))]
        one, two = (set(fresh[:strike]), set(fresh[strike:2 * strike])) if len(fresh) >= 2 * strike else (set(), set())
        beside = after not in corrupt and collectors[after].round(range(N), corrupt if strike > SWAPS else one, view, False)
        done = collectors[leader].round(range(N), one, view, True)
        if not done:
            done = collectors[leader].round([s for s in range(N) if s not in one], two, view, True)
            if not shared:
                for s in one | two:
                    struck[leader].setdefault(s, []).append(view)
        if not (done or beside):
            lost.append(view)
    return lost, [v for v in lost if v % N not in corrupt]


def stalls(lost, least=50):
    runs, start = [], None
    for a, b in zip([None, *lost], [*lost, None]):
        if a is None or b != a + 1:
            if a is not None and a - start + 1 >= least:
                runs.append((start, a - start + 1))
            start = b
    return runs


def line(kind, text, **given):
    lost, honest = run(**given)
    runs = stalls(lost)
    print(f"{kind:7} | {text} | views of honest leaders lost: {len(honest)}; runs of 50 views or more: "
          + (", ".join(f"{length} from view {start} ({sum(start <= v < start + length for v in honest)} with honest leaders)" for start, length in runs) or "none"))
    assert bool(runs) == (kind == "event"), "unexpected result"


print("misses last 4,096 views, and each run has 8,792 views")
for seed in range(3):
    line("event", f"33 cheaters, four silent in each round, seed {seed}", seed=seed)
line("control", "33 cheaters, three silent in each round", seed=0, strike=3)
line("control", "7 cheaters", seed=0, cheaters=7)
line("control", "33 cheaters, misses shared by all collectors", seed=0, shared=True)
