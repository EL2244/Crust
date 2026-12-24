#!/usr/bin/env python3
"""counts.py [AWS] > results/counts.csv: the operation counts behind the steps, after make.  AWS: as built by bench/baselines/build-c.sh.

AWS-LC: read from its source.  The C implementation (mulx): the word multiplications that one scalar multiplication executes (waterfall count),
checked against the formulas in the generator; columns and tables from the generator or from the curve structure."""
import csv, os, re, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
top = here + "/../../../.."
aws = (sys.argv[1] if len(sys.argv) > 1 else top + "/bench/build/aws-lc") + "/src"
s2n = aws + "/third_party/s2n-bignum/s2n-bignum-imported/x86_att"
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow("library curve quantity first second source".split())


def aws_lc(c, words, stem):
    text = open(f"{s2n}/p{c}/{stem}scalarmul.S").read()
    before, loop = re.search(r"_standard:(.*?)_mainloop:(.*?)jne +\w+_mainloop", text, re.S).groups()
    turns = int(re.findall(r"\$(\d+), %ebp", before)[-1]) // int(re.search(r"subq +\$(\d+), %rbp", loop)[1])
    calls = lambda what: sum(n * len(re.findall(rf"CFI_CALL\(\w+j{what}\)", t)) for n, t in ((1, before), (turns, loop)))
    out.writerow(["AWS-LC", c, "[k]P: doublings, additions", calls("double"), calls("add"), f"s2n-bignum x86_att/p{c}/{stem}scalarmul.S"])
    for name in ("double", "add", "mixadd"):
        uses = re.findall(rf"(?m)^ +\w*(mul|sqr)_p{c}\(", open(f"{s2n}/p{c}/{stem}{name}.S").read())
        out.writerow(["AWS-LC", c, f"{name}: multiplications, squarings", uses.count("mul"), uses.count("sqr"), f"s2n-bignum x86_att/p{c}/{stem}{name}.S"])
    text = open(aws + "/crypto/fipsmodule/ec/ec_nistp.c").read()
    width = int(re.search(r"define SCALAR_MUL_WINDOW_SIZE \((\d+)\)", text)[1])
    body = re.search(r"void ec_nistp_scalar_mul_base\(.*?\n}\n", text, re.S)[0]
    groups = int(re.search(r"for \(int i = (\d+); i >= 0", body)[1]) + 1
    assert body.count("point_add(") == 2 and body.count("point_dbl(") == 1      # one addition a digit and one for an even scalar
    digits = -(-c // width)
    out.writerow(["AWS-LC", c, "[k]G: additions, doublings", digits + 1, width * (groups - 1), "crypto/fipsmodule/ec/ec_nistp.c"])
    tables, points = map(int, re.search(r"g_pre_comp\[(\d+)\]\[(\d+)\]\[2\]", open(f"{aws}/crypto/fipsmodule/ec/p{c}_table.h").read()).groups())
    assert tables == -(-digits // groups)
    out.writerow(["AWS-LC", c, "[k]G: digits, bytes of tables", digits, tables * points * 2 * 8 * words, f"crypto/fipsmodule/ec/p{c}_table.h"])


seen = {l.split(",")[0]: list(map(int, l.split(",")[1:])) for l in subprocess.check_output([here + "/waterfall", "count"], text=True).split("\n")[1:-1]}


def executed(c, words, squares):
    """Multiplications and squarings from the executed mulx instructions and those among them that square a word."""
    (m, none), (s, d) = (seen[f"our{c}_{x}"][:2] for x in ("mul", "sqr"))      # of 400 calls
    S, left = divmod(400 * squares, d)
    M, rest = divmod(400 * words - s * S, m)
    assert none == left == rest == 0, (c, words, squares)
    return M, S


def written(file, **times):
    """The same from formulas in the generator: name=times."""
    text, m, s = open(f"{top}/code/small/gen/{file}").read(), 0, 0
    for names, values in re.findall(r'(?ms)^const ([\w, ]+) = ((?:"[^\n]*|`.*?`))', text):
        for name, value in zip(names.split(", "), re.findall(r'"[^"]*"|`[^`]*`', values)):
            for a, b in re.findall(r"\b([A-Za-z]\w*)\*([A-Za-z]\w*)", value):
                m, s = m + times.get(name, 0) * (a != b), s + times.get(name, 0) * (a == b)
    return m, s


def ours(c, file, window, columns, entries, size, source):
    row = lambda what, pair, source: out.writerow(["mulx", c, what, *pair, source])
    windows, n = -(-c // 6) - 1, seen[f"mulx{c}_core_mul"]
    whole, chain = executed(c, *n[:2]), executed(c, *n[2:])
    assert chain == tuple(windows * x for x in written(file, **window)), chain
    row("[k]P: windows, bits of a window", (windows, 6), "code/small/gen/" + file)
    row("[k]P outside the windows: multiplications, squarings", [a - b for a, b in zip(whole, chain)], "waterfall count")
    row("[k]P: multiplications, squarings", whole, "waterfall count")
    row("[k]G: additions, doublings", (entries - 1, columns - 1), source)
    row("[k]G: entries read, bytes of tables", (entries, size), source)
    row("[k]G: multiplications, squarings", executed(c, *seen[f"mulx{c}_core_base"][:2]), "waterfall count")


aws_lc(384, 6, "p384_montj")
aws_lc(521, 9, "p521_j")
tables = [tuple(map(int, t)) for t in re.findall(r"\{(\d+), (\d+), (\d+), \d+\}", re.search(r"var combs384 = .*", open(top + "/code/small/gen/base384x.go").read())[0])]
ours(384, "times384x.go", dict(double384x=6, tangent384=5, add384x=1), max(t[2] for t in tables), sum(t[2] for t in tables),
     sum(96 << t[1] - 1 for t in tables), "code/small/gen/base384x.go")
columns, count, size = seen["comb521"]
ours(521, "times521x.go", dict(double521x=5, add521x=1, slope521x=1), columns, columns * count, size, "code/small/c/layouts.c")
