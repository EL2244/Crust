#!/usr/bin/env python3
"""Prints the other scripts' formulas at a few points, to twelve digits or, for fractions, with a hash.

Most terms of a bound are too small to move a printed figure. The points are chosen so that each term shows at one of them.
"""
from contextlib import redirect_stdout
from hashlib import sha256
from itertools import product

import classical_bounds as classical
import quantum_bounds as quantum
from common import SETS, blocks, check_row, marked_keys

POINTS = [(0.0, 2), (1.0, 2**10), (2.0**10, 2), (2.0**30, 2**64), (2.0**100, 2**120), (0.0, 2**120)]
SOME = [s for s in SETS if s.name in ("128s", "192f", "EM-128f", "EM-256s")]


def show(name, values):
    print(f"{name}:", *(f"{x:.12g}" for x in values))


def exact(name, values):
    values = list(values)
    show(f"{name} ({sha256(str(values).encode()).hexdigest()[:16]})", map(float, values))


def main():
    show("blocks", map(blocks, (0, 1, 127, 128, 129)))
    try:
        check_row("tab-rom.tex", "128", "a row that the paper does not have", ["1"])
    except SystemExit as stop:
        print(stop)
    for s in SETS:
        show(s.name, [x for x in vars(s).values() if isinstance(x, int)] + s.depths + [*marked_keys(s)])
        show(f"{s.name} bits", [classical.log_signer_calls(s), *classical.bits_of_security(s)])
        exact(f"{s.name} side conditions", [*classical.check_side_conditions(s), classical.single_key_coefficient(s, 3)])
        exact(f"{s.name} hidden work", classical.hidden_work(s, s.leaves // 4))
    exact("end to end", classical.end_to_end().values())
    show("reach", [quantum.reach(lambda q: q / limit) for limit in (1, 2, 3, 4, 5)])
    models = {"tables": quantum.CostModel(), **quantum.OTHER_MODELS}
    for (name, model), s, deterministic in product(models.items(), SOME, (False, True)):
        values = [x for q, n in POINTS for x in quantum.advantages(s, model, q, n, deterministic)]
        show(f"advantages, {name}, {s.name}, {deterministic}", values)
    bounds = {bound for _, _, bound in quantum.ROWS_QROM + quantum.ROWS_TIGHT} | {quantum.epsilon_pre}
    for bound, s in product(sorted(bounds, key=lambda f: f.__name__), SOME):
        show(f"{bound.__name__}, {s.name}", [bound(s, models["tables"], q, n) for q, n in POINTS])
    for s in SETS:
        show(f"specification, no signatures, {s.name}", [quantum.specification(s, models["tables"], q, 0) for q in (0.0, 2.0**20)])
    # The bounds behind the figures in the text, at two points each.
    values, reach = [], quantum.reach
    quantum.reach = lambda bound: values.extend((bound(1.0), bound(2.0**30))) or reach(bound)
    with redirect_stdout(None):
        quantum.print_protocol_terms()
        quantum.print_remarks()
    print(len(values), "values:", sha256(str([f"{x:.12g}" for x in values]).encode()).hexdigest()[:16])


if __name__ == "__main__":
    main()
