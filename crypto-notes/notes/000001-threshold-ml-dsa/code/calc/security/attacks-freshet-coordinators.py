"""Freshet: the share of epochs whose session a cheater coordinates, when false key openings end honest attempts.

Run: python3 attacks-freshet-coordinators.py
Models: the draws of a preparation alone. Attempt k for epoch E has party (E + k) mod N as its coordinator. Each cheater
deals a false opening in one of its 16 lots of a key. The coordinator draws which lot is kept, names a dealer whose
false lot is a spare, and draws f + 1 makers among the others. The attempt ends if a maker's kept lot is false, and one
such maker is named. A cheater that coordinates finishes its attempt.
The first row of each case is the first meeting of each coordinator with the cheaters. In two further rows names last
through a term, at the coordinator that gave them (as in commonware/locked) or on the chain. There all cheaters lie in
each attempt, which is one strategy and need not be the best.
Control: no false lot.
"""
from fractions import Fraction
from math import comb
from random import Random

LOTS = 16


def ends(n):
    """The chance that an honest attempt ends, if no cheater is barred."""
    f = (n - 1) // 3
    passing = lambda j: comb(f, j) * Fraction(1, LOTS) ** j * Fraction(LOTS - 1, LOTS) ** (f - j)
    return 1 - sum(passing(j) * Fraction(comb(n - f, f + 1), comb(n - f + j, f + 1)) for j in range(f + 1))


def exact(n, bad):
    f, p, total = (n - 1) // 3, float(ends(n)), 0
    for epoch in range(n):
        gap = next((k for k in range(f + 1) if (epoch + k) % n in bad), None)
        total += 0 if gap is None else p**gap
    return total / n


def attempt(rng, n, bad, barred, lie):
    """One honest attempt. It gives whether a card forms, and the named dealers."""
    false = {i: rng.randrange(LOTS) for i in bad - barred} if lie else {}
    kept = {i: rng.randrange(LOTS) for i in false}
    named = {i for i in false if false[i] != kept[i]}
    makers = rng.sample(sorted(set(range(n)) - barred - named), (n - 1) // 3 + 1)
    spoilers = [i for i in makers if i in false]
    return not spoilers, named | set(spoilers[:1])


def played(rng, n, places, lie, memory, epochs, terms):
    """memory says who keeps names through a term: nobody, each coordinator, or the chain."""
    led = 0
    for _ in range(terms):
        bad, names = places(), {}
        for epoch in range(epochs):
            for k in range((n - 1) // 3 + 1):
                lead = (epoch + k) % n
                if lead in bad:
                    led += 1
                    break
                barred = names.setdefault({"nobody": (epoch, k), "coordinator": lead, "chain": 0}[memory], set())
                card, named = attempt(rng, n, bad, barred, lie)
                barred |= named
                if card:
                    break
    return led / (epochs * terms)


for n in (10, 25, 100):
    f, rng = (n - 1) // 3, Random(n)
    drawn = lambda: set(rng.sample(range(n), f))
    spread = lambda: {i * n // f for i in range(f)}
    terms = 20000 // n
    print(f"N = {n}: an honest attempt ends with chance {float(ends(n)):.3f}; cheaters hold {f / n:.0%} of the places")
    mean = sum(exact(n, drawn()) for _ in range(4000)) / 4000
    for name, places, value in (("random places", drawn, mean), ("evenly spread", spread, exact(n, spread()))):
        run = played(rng, n, places, True, "nobody", n, terms)
        assert abs(run - value) < 0.015
        print(f"  {name}, no names kept: {value:.0%} of epochs by formula, {run:.0%} in play; control with no false lot {played(rng, n, places, False, 'nobody', n, terms):.0%}")
        for memory in ("coordinator", "chain"):
            shares = [played(rng, n, places, True, memory, turns * n, terms // turns) for turns in (1, 4)]
            print(f"    names kept by the {memory}: {shares[0]:.0%} in terms of N epochs, {shares[1]:.0%} in terms of 4N")
