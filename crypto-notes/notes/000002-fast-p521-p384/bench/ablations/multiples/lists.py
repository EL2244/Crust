#!/usr/bin/env python3
"""lists.py > lists.h: programs for the odd multiples P .. 63P as lists of instructions, one for each product, sum and
difference, in the order of the formula. Elements 0 to 63 get the X and then the N, 64 gets Z, 65 to 67 hold x, y and a."""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/../../../formulas/tools")
import formula as F
ZERO, HEAVY = 999, 7  # the element zero; the most terms of a sum that has not carried


def co_z(n):
    """The program of table-16-coz for n entries, with N = 2Y in the results."""
    z = n - 1
    lines = ["yy = y^2", "M = 3 x^2 + a", "t0 = 4 (x yy)", "u0 = 8 yy^2", "dx0 = M^2 - 2 t0", "dy0 = M (t0 - dx0) - u0"]
    for i in range(1, n):
        lines += [f"c{i} = dx{i-1} - t{i-1}", f"e{i} = dy{i-1} - u{i-1}", f"C{i} = c{i}^2", f"dx{i} = dx{i-1} C{i}", f"w{i} = t{i-1} C{i}",
                  f"t{i} = e{i}^2 - dx{i} - w{i}", f"dy{i} = dy{i-1} (dx{i} - w{i})", f"u{i} = e{i} (dx{i} - t{i}) - dy{i}"]
    lines += [f"N{z} = 2 u{z}", f"N{z-1} = 2 u{z-1} (dx{z} - w{z})"]
    for i in reversed(range(z - 1)):
        lines += [f"l{i} = {f'l{i+1}' if i < z - 2 else f'c{z}'} c{i+1}", f"k{i} = l{i}^2", f"X{i} = t{i} k{i}", f"N{i} = 2 u{i} (l{i} k{i})"]
    outs = " ".join(f"X{i} N{i}" for i in range(z - 1))
    return f"program x y a -> {outs} w{z} N{z-1} t{z} N{z} Z\n" + "\n".join(lines + ["Z = 2 (y l0)", "end"])


def steps(text):
    """[code, result, operand, operand] on numbered values, and the values of the results"""
    outs, body = re.search(r"^program x y a -> (.*?)\n(.*?)^end", text, re.S | re.M).groups()
    ops, weight, names = [], {ZERO: 1, 0: 1, 1: 1, 2: 1}, dict(x=0, y=1, a=2)

    def emit(code, a, b):
        if code == "ADD" and weight[a] + weight[b] > HEAVY:
            a, b = (emit("SUB", a, ZERO),) * 2 if a == b else (emit("SUB", a, ZERO), emit("SUB", b, ZERO))
        d = len(weight) - 1 + 1000
        weight[d] = weight[a] + weight[b] if code == "ADD" else 1
        ops.append([code, d, a, b])
        return d

    def times(k, a):
        if k == 1:
            return a
        half = times(k // 2, a)
        return emit("ADD", emit("ADD", half, half), a) if k % 2 else emit("ADD", half, half)

    def value(e):
        if e[0] == "v":
            return names[e[1]]
        if e[0] == "neg":
            return emit("SUB", ZERO, value(e[1]))
        if e[0] in "+-":
            if e[1][0] == "neg":  # −a ± b
                return emit("SUB", value(e[2]), value(e[1][1])) if e[0] == "+" else value(("neg", ("+", e[1][1], e[2])))
            return emit("ADD" if e[0] == "+" else "SUB", value(e[1]), value(e[2]))
        if e[0] == "^":
            assert e[2] == 2
            a = value(e[1])
            return emit("SQR", a, a)
        assert e[0] == "*", e
        k, factors = (e[1][0][1], e[1][1:]) if e[1][0][0] == "n" else (1, e[1])
        a = times(k, value(factors[0]))
        for f in factors[1:]:
            a = emit("MUL", a, value(f))
        return a

    for line in body.split("\n"):
        line = line.split("#")[0].strip()
        if line and not line.startswith("ghost"):
            name, e = line.split("=")
            names[name.strip()] = value(F.parse_expr(e))
    return ops, [names[o] for o in outs.split()]


def placed(ops, outs):
    """The same on elements: a value gives its element back after its last use."""
    place = {ZERO: ZERO, 0: 65, 1: 66, 2: 67, outs[64]: 64, **{v: i // 2 + i % 2 * 32 for i, v in enumerate(outs[:64])}}
    last, free, top = {v: i for i, o in enumerate(ops) for v in o[2:]}, [], 68
    for i, (code, d, a, b) in enumerate(ops):
        free += [place[v] for v in {a, b} if last[v] == i and ZERO > place[v] > 67]
        if d not in place:
            place[d], top = (free.pop(), top) if free else (top, top + 1)
    return [(code, place[d], place[a], place[b]) for code, d, a, b in ops], top


forms = {"coz": (co_z(32), 344)}
for n in 215, 212, 211:
    forms[str(n)] = open(F.find_formula(f"table-32-chain-{n}")).read(), n
print(f"enum {{ NOUGHT = {ZERO} }};\nstatic const struct {{ const char *name; int room, length; uint16_t steps[1200][4]; }} lists[] = {{")
for name, (text, products) in forms.items():
    ops, room = placed(*steps(text))
    assert sum(o[0] in ("MUL", "SQR") for o in ops) == products
    print(f'  {{"{name}", {room}, {len(ops)}, {{' + ", ".join("{%s, %d, %d, %d}" % o for o in ops) + "}},")
print("};")
