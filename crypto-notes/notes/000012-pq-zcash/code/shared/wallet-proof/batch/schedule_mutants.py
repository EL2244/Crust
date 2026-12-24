#!/usr/bin/env python3
"""schedule_mutants.py FILES WORK : changes the schedule in one place at a time, and shows what the compiler says."""
import array
import os
import shutil
import subprocess as sp
import sys

COMPILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bin/compile")
EXPAND, FACTOR, FIRST, OTHER, SUM = range(5)


def read(path):
    w = array.array("I", open(path, "rb").read())
    lists, at = [], 3
    while at < len(w):
        lists.append(list(w[at + 1:at + 1 + w[at]]))
        at += 1 + w[at]
    return list(w[:3]), lists[0], [lists[i:i + 5] for i in range(1, len(lists), 5)]


def write(path, head, wires, stages):
    w = list(head)
    for x in [wires] + [x for s in stages for x in s]:
        w += [len(x)] + x
    open(path, "wb").write(array.array("I", w).tobytes())


def drop_product(w, s):
    s[3][OTHER].pop(), s[3][SUM].pop()
    s[3][FIRST][-1] -= 1


def repeat_product(w, s):
    s[3][OTHER].append(s[3][OTHER][-1]), s[3][SUM].append(s[3][SUM][-1])
    s[3][FIRST][-1] += 1


def open_early(w, s):
    for part in FACTOR, OTHER, SUM:
        s[4][part].append(s[1][part].pop())
    s[1][FIRST].pop()
    s[4][FIRST].append(s[4][FIRST][-1] + 1)


def open_at_stage_0(w, s):
    s[0][FACTOR:] = [[s[1][FACTOR][0]], [0, 0], [], []]


MUTANTS = [
    ("unchanged", lambda w, s: None),
    ("a sum is not expanded", lambda w, s: s[2][EXPAND].pop(5)),
    ("a sum is expanded twice", lambda w, s: s[2][EXPAND].append(s[2][EXPAND][5])),
    ("a stage expands its sums in the opposite order", lambda w, s: s[0][EXPAND].reverse()),
    ("the sums of a stage are expanded one stage early", lambda w, s: (s[2][EXPAND].extend(s[1][EXPAND]), s[1][EXPAND].clear())),
    ("a product is not opened", drop_product),
    ("a product is opened twice", repeat_product),
    ("a product is opened before its sum is expanded", open_early),
    ("a product has another factor", lambda w, s: s[3][OTHER].__setitem__(0, s[3][OTHER][0] ^ 1)),
    ("stage 0 opens a factor", open_at_stage_0),
    ("a view is missing from the list of wires", lambda w, s: w.pop(0)),
    ("a view is listed twice", lambda w, s: w.insert(0, w[0])),
]


def main(files, work):
    os.makedirs(work, exist_ok=True)
    for name in "batch.kf", "union.prog", "reg.txt":
        shutil.copy(f"{files}/{name}", work)
    for name, change in MUTANTS:
        head, wires, stages = read(files + "/union.prog.cov")
        change(wires, stages)
        write(work + "/union.prog.cov", head, wires, stages)
        run = sp.run([COMPILE, "batch.kf", "verifier"], cwd=work, capture_output=True, text=True)
        print(f"{name}:", run.stdout.strip() if run.returncode else "compiles")


if __name__ == "__main__":
    main(*sys.argv[1:])
