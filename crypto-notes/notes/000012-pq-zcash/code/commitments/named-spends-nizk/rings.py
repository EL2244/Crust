"""Theorem 4, with ideal transactions.

A variable is a path of gadgets X_1 W_1 ... X_r W_r, each a split (a; b, c) of 2.
Part 1 tries every split that a cheater can make. Part 2 tests the sweep that
flips a variable.
"""

import itertools

# What a split can pay: (a pays 2, b pays 1, c pays 1).
SPLITS = sorted({(a >= 2, b >= 1, c >= 1) for a, b, c in itertools.product(range(3), repeat=3) if a + b + c <= 2})
A, B, C = range(3)
HIGH, LOW = (2, 0, 0), (0, 1, 1)


def offers(p, q, links="ac"):
    """Every (positive uses on, negative uses on) that a path with these links paid can have."""
    r, out = p + q, set()

    def extend(x, w):
        if len(x) == r:
            out.add((tuple(g[B] for g in x[:p]), tuple(g[B] for g in w[p:])))
            return
        for xi, wi in itertools.product(SPLITS, repeat=2):
            if (xi[A] or wi[A] or "a" not in links) and (not w or w[-1][C] or xi[C] or "c" not in links):
                extend(x + [xi], w + [wi])

    extend([], [])
    return out


def sweep(r, value):
    """Flip a path of r pairs to value, and return the number of moves."""
    honest = lambda v: (
        {("X", i): LOW if v else HIGH for i in range(r)} | {("W", i): HIGH if v else LOW for i in range(r)},
        {("a", i): ("W" if v else "X", i) for i in range(r)}
        | {("c", i): ("X", i + 1) if v else ("W", i) for i in range(r - 1)},
    )
    split, source = honest(not value)
    pays = lambda link, gadget: split[gadget][A] == 2 if link[0] == "a" else split[gadget][C] == 1

    steps = []  # from false to true; each step names what changes
    for i in reversed(range(r)):
        steps += [("W", i), ("a", i), ("X", i)] + ([("c", i - 1)] if i else [])
    goal_split, goal_source = honest(value)
    for step in steps if value else reversed(steps):
        if step in split:
            assert step not in source.values(), "a note of the gadget is a source"
            split[step] = goal_split[step]
        else:
            assert pays(step, source[step]) and pays(step, goal_source[step])
            source[step] = goal_source[step]
        assert all(pays(link, gadget) for link, gadget in source.items())
    assert (split, source) == (goal_split, goal_source)
    return len(steps)


def main():
    for p, q in ((1, 0), (0, 1), (1, 1), (2, 1), (1, 2), (2, 2), (3, 2), (2, 3)):
        o = offers(p, q)
        both = sum(any(pos) and any(neg) for pos, neg in o)
        print(
            f"{p} positive and {q} negative uses: both signs on in {both} of {len(o)} outcomes;",
            "all positive on:",
            ((True,) * p, (False,) * q) in o,
            "all negative on:",
            ((False,) * p, (True,) * q) in o,
        )
    for kept, dropped in "ac", "ca":
        o = offers(1, 1, kept)
        print(f"control, no {dropped}-links: both signs on in {sum(p[0] and n[0] for p, n in o)} of {len(o)} outcomes")
    assert all(sweep(r, value) == 4 * r - 1 for r in range(1, 9) for value in (True, False))
    print("sweeps over 1 to 8 pairs are legal in both directions, one move per transaction")


if __name__ == "__main__":
    main()
