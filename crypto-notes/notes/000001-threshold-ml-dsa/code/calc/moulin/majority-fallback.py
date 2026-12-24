"""When a coordinator leaves the three-round online phase of majority Moulin for the six rounds. For one period of 32 attempts,
spent one at a time on one request after another, with the counts at 0 at its start, it prints the mean rounds of a
signature when nobody cheats, and the fewest signatures that one cheater can force by spoiling three-round attempts
unseen while it behaves in six rounds. Then it follows Algorithm 3 of specs/moulin-majority-three-rounds.md over many periods,
against a cheater that answers each three-round attempt truly, spoils it or sends zeros. All means are exact. The model is ideal:
an unspoiled attempt signs with chance 0.58 and takes 3 rounds, or 6 if it signs and 5 if not.

Run: python3 majority-fallback.py
"""
import sys
from functools import lru_cache

PASS, BATCH = 0.58, 32


def play(streak, slack, cheat, carried=0):
    """streak: misses on one request after which it gets six rounds until it signs (None: no such rule).
    slack: the period stays on six rounds once misses reach half of the three-round attempts plus slack (None: no such rule).
    carried: misses that the open request brings from the period before."""

    @lru_cache(None)
    def value(used, short, missed, row, stay):
        if used == BATCH:
            return 0.0, 0.0
        if stay or (streak is not None and row >= streak):
            hit, miss = value(used + 1, short, missed, 0, stay), value(used + 1, short, missed, row, stay)
            return PASS * (1 + hit[0]) + (1 - PASS) * miss[0], PASS * (6 + hit[1]) + (1 - PASS) * (5 + miss[1])
        over = slack is not None and missed + 1 >= (short + 1) / 2 + slack
        hit, miss = value(used + 1, short + 1, missed, 0, False), value(used + 1, short + 1, missed + 1, row + 1, over)
        honest = PASS * (1 + hit[0]) + (1 - PASS) * miss[0], 3 + PASS * hit[1] + (1 - PASS) * miss[1]
        return min(honest, (miss[0], 3 + miss[1])) if cheat else honest

    return value(0, 0, 0, carried, False)


print(f"three rounds alone: {3 / PASS:.2f} rounds; six rounds alone: {6 + 5 * (1 - PASS) / PASS:.2f}")
for name, streak, slack in (("no fallback (control)", None, None), ("3 misses on a request", 3, None),
                            ("5 misses on a request", 5, None), ("half plus 3 in the period", None, 3),
                            ("both 5 on a request and half plus 3", 5, 3)):
    calm, attacked = play(streak, slack, False), play(streak, slack, True)
    each = f"{attacked[1] / attacked[0]:.1f} rounds each" if attacked[0] > 0 else "never signs"
    print(f"{name}: calm {calm[0]:.1f} signatures at {calm[1] / calm[0]:.2f} rounds;"
          f" one cheater leaves {attacked[0]:.1f} signatures, {each}")
least = min(play(5, 3, True, carried)[0] for carried in range(6))
print(f"both rules, with 0 to 5 misses carried into the period: one cheater leaves at least {least:.2f} signatures")
six = 6 + 5 * (1 - PASS) / PASS
print(f"zeros on the first attempt of each period: {(3 + 31 * (5 + PASS)) / (31 * PASS):.1f} rounds a signature;"
      f" one request that a cheater aims at: {5 * 3 + six:.1f} rounds")
print(f"six spoiled attempts and then six rounds: {(6 * 3 + 26 * (5 + PASS)) / (26 * PASS):.1f} rounds a signature;"
      f" the rule on requests alone, in the long run: {BATCH / (5 + 1 / PASS):.1f} signatures a period")


def follow(moves, score, periods, streak=5, slack=3, reset=True, start=0, once=False):
    """Score, signatures and rounds that one more period adds to a long run. On each three-round attempt the cheater picks the move with the best score to come.
    lead is the misses less the signatures of three-round attempts, so m_3 >= n_3 / 2 + slack is lead >= 2 slack. count is the count of the open request.
    start: calm periods that go first and are not counted. once: the run ends at the first signature. reset: the counts of a period start at 0."""

    @lru_cache(None)
    def value(used, lead, count, stay, left):
        if used == left * BATCH:
            return 0.0, 0.0, 0.0
        if used % BATCH == 0:
            lead, stay = lead * (not reset), False
        stay = stay or slack is not None and lead >= 2 * slack
        counts = used >= start * BATCH

        def then(signs, rounds, *state):
            rest = (0.0, 0.0, 0.0) if once and signs else value(used + 1, *state, left)
            return rest[0] + counts * score(signs, rounds), rest[1] + counts * signs, rest[2] + counts * rounds

        mix = lambda hit, miss: tuple(PASS * a + (1 - PASS) * b for a, b in zip(hit, miss))
        if stay or streak is not None and count >= streak:
            return mix(then(1, 6, lead, 0, stay), then(0, 5, lead, count, stay))
        does = dict(true=lambda: mix(then(1, 3, lead - 1, 0, False), then(0, 3, lead + 1, count + 1, False)),
                    spoil=lambda: then(0, 3, lead + 1, count + 1, False), zeros=lambda: then(0, 3, lead + 1, count + 1, True))
        return max(does[m]() for m in (moves if counts else ("true",)))

    whole = value(0, 0, 0, False, periods)
    return whole if once or start else tuple(a - b for a, b in zip(whole, value(0, 0, 0, False, periods - 1)))


sys.setrecursionlimit(10000)
ALL, fewest = ("true", "spoil", "zeros"), lambda signs, rounds: -signs
each = lambda got: f"{got[1]:.1f} signatures a period at {got[2] / got[1]:.1f} rounds"
print("Algorithm 3 over many periods, one request after another:")
print(f"  nobody cheats: {each(follow(('true',), fewest, 8))}")
print(f"  the cheater seeks the fewest signatures: {each(follow(ALL, fewest, 8))}")
print(f"  the same where no request reaches five, as if many took turns: {each(follow(ALL, fewest, 8, None))}")
print(f"  the same under the rule on requests alone: {each(follow(ALL[:2], fewest, 8, 5, None))}")
print(f"  zeros on each three-round attempt: {each(follow(('zeros',), fewest, 8))}")
print(f"  each three-round attempt spoiled: {each(follow(('spoil',), fewest, 8))}")
most = 10.0
for _ in range(6):
    got = follow(ALL, lambda signs, rounds: rounds - most * signs, 8)
    most = got[2] / got[1]
print(f"  the cheater seeks the most rounds for a signature: {most:.1f}")
aimed = follow(ALL, lambda signs, rounds: rounds, 4, once=True)[2]
print(f"  one request, from the start of a period: the cheater's best mean is {aimed:.1f} rounds, and {follow(('true',), fewest, 4, once=True)[2]:.1f} is the mean if nobody cheats")
print("  the fewest signatures in a period after 1, 3 and 7 calm ones: " + ", ".join(f"{follow(ALL, fewest, k + 1, start=k)[1]:.1f}" for k in (1, 3, 7))
      + "; if the counts carry on, where a run that reaches the bound stays on six rounds: " + ", ".join(f"{follow(ALL, fewest, k + 1, reset=False, start=k)[1]:.1f}" for k in (1, 3, 7)))
zeros, spoil, alone = follow(("zeros",), fewest, 8), follow(("spoil",), fewest, 8), follow(ALL[:2], fewest, 8, 5, None)
pairs = ((zeros[2] / zeros[1], (3 + 31 * (5 + PASS)) / (31 * PASS)), (spoil[2] / spoil[1], (18 + 26 * (5 + PASS)) / (26 * PASS)), (most, spoil[2] / spoil[1]),
         (aimed, 15 + six), (alone[1], BATCH / (5 + 1 / PASS)), (follow(ALL, fewest, 8, None)[1], play(None, 3, True)[0]))
agree = all(abs(a - b) < 0.01 for a, b in pairs)
print(f"{'pass' if agree else 'FAIL'}: these runs meet the counts above within 0.01")
sys.exit(not agree)
