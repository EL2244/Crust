"""Theorems 3 and 3', with ideal mints and spends.

Literal 2*i + b says that variable i has the value b. A cheater picks the values
of the two notes of each mint and of all change, within (V). We try every
choice in whole units, and ask whether all forks can make their payments.
"""

import itertools
import random


def splits(deposit, change_notes):
    """Every (value, change) for two literals whose spends each pay 1."""

    def literal(value):
        return [
            (value, c)
            for c in itertools.combinations_with_replacement(range(value), change_notes)
            if 1 + sum(c) <= value
        ]

    return [
        (x, y) for a in range(1, deposit) for b in range(1, deposit - a + 1) for x in literal(a) for y in literal(b)
    ]


def unspent(notes, clause):
    """Values of the unspent notes on a clause's fork. The empty clause is the fork of all g_l."""
    out = []
    for l, (value, change) in enumerate(notes):
        out += [value] if l in clause else change
    return sorted(out)


def accepted(n, clauses, deposit, change_notes, price, rule):
    """rule: 'single' (one input), 'pooled' (any number of inputs) or 'drained'."""
    choices = splits(deposit, change_notes)
    if rule == "drained":  # every change note pays 1 on the fork of all g_l
        choices = [s for s in choices if min(unspent(s, ())) >= 1]

    def pays(values):
        if rule == "single":
            return values[-1] >= price
        if rule == "pooled":
            return sum(values) >= price
        return values[0] >= 1 and values[-1] >= price  # as many spends as notes: one input each

    return any(
        all(pays(unspent(sum(choice, ()), c)) for c in clauses) for choice in itertools.product(choices, repeat=n)
    )


def satisfiable(n, clauses):
    return any(all(any(a[l // 2] == l % 2 for l in c) for c in clauses) for a in itertools.product((0, 1), repeat=n))


def random_formula(rng):
    n = rng.choice((2, 3))
    return n, [
        {2 * i + rng.randrange(2) for i in rng.sample(range(n), rng.randint(1, 2))} for _ in range(rng.randint(2, 7))
    ]


def copies(n, clauses):
    """One copy of a variable per use, positive uses first, linked by v_1 => v_2 => ..."""
    new, links, count = [set() for _ in clauses], [], 0
    for v in range(n):
        uses = [(j, b) for b in (1, 0) for j, c in enumerate(clauses) if 2 * v + b in c]
        for t, (j, b) in enumerate(uses):
            new[j].add(2 * (count + t) + b)
        links += [{2 * (count + t), 2 * (count + t + 1) + 1} for t in range(len(uses) - 1)]
        count += len(uses)
    return count, new, links


def sweep(k, value):
    """Flip k linked copies to value. Link t is (not v_t or v_(t+1)). Returns (flips, re-points)."""
    copy = [1 - value] * k
    points = [(t + 1, 1) if copy[0] else (t, 0) for t in range(k - 1)]
    flips = repoints = 0
    for t in (reversed(range(k)) if value else range(k)):
        assert all(v != t for v, _ in points), "a link points at the copy"
        copy[t] = value
        flips += 1
        link = t - 1 if value else t
        if 0 <= link < k - 1:
            v, b = points[link]
            assert copy[v] == b
            points[link] = (t, value)
            repoints += 1
    assert all(copy[v] == b for v, b in points)
    return flips, repoints


def main():
    rng = random.Random(7)
    formulas = [random_formula(rng) for _ in range(80)]
    false = [(n, c) for n, c in formulas if not satisfiable(n, c)]
    small = [(n, c) for n, c in false if n == 2]
    print(f"{len(formulas)} formulas, {len(false)} unsatisfiable, {len(small)} of these in 2 variables")
    for name, args in (("Theorem 3", (3, 1, 2, "single")), ("Theorem 3'", (7, 2, 4, "drained"))):
        agree = sum(accepted(n, c, *args) == satisfiable(n, c) for n, c in formulas)
        print(f"{name}: accepted exactly when satisfiable on {agree}")
    for name, args in (
        ("values 2 and 1, pooled inputs", (3, 1, 2, "pooled")),
        ("values 4 and 3, one input, no drain", (7, 2, 4, "single")),
    ):
        print(f"control, {name}: accepts {sum(accepted(n, c, *args) for n, c in small)} of {len(small)}")

    for n, clauses in formulas:
        count, new, links = copies(n, clauses)
        assert satisfiable(count, new + links) == satisfiable(n, clauses)
        for slot in (new, links):
            assert all(not a & b for a, b in itertools.combinations(slot, 2))
    print("two slots: satisfiability is kept, and no literal is shared within a slot")
    assert all(sweep(k, value) == (k, k - 1) for k in range(1, 9) for value in (0, 1))
    print("sweeps over 1 to 8 copies are legal in both directions")


if __name__ == "__main__":
    main()
