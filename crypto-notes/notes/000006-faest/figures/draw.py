#!/usr/bin/env python3
"""Draws the figures of the note's README. Usage: draw.py [name ...]"""

import pathlib
import re
import sys
from functools import cache

HERE = pathlib.Path(__file__).absolute().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent / "faest-v3-security/python/bounds"))
import paper
import rom
from kit import render
from parameters import SETS

SET = {p.name: p for p in SETS}
MEASURED = dict(re.findall(r"\\newcommand\{\\num(\w+)\}\{(.*)\}", (HERE.parent / "potluck/tex/numbers.tex").read_text()))
measured = lambda name: MEASURED[name].replace(r"\,", " ")


def order(f):
    y = f.title("Signing order in FAEST v3 and FAEST′", "In FAEST′ only the last step depends on the message.") + 22
    steps = [("Commit", "expand the tree"), ("Check", "publish $d$"), ("Prove", "send $a$"), ("Open", "select nodes")]
    tops = [64, 174, 284, 394]
    pill = lambda x, yy: f.box(x, yy - 13, 72, 26, "message", size=14, r=13, fill="message", stroke="message", ink="page", bold=True)
    for x, name, changed in ((24, "FAEST version 3", False), (288, "FAEST′, proposed here", True)):
        mid = x + 156
        f.text(x, y + 18, name, size=17, bold=True)
        if changed:
            f.rect(x, y + 30, 248, 307, fill="wash", r=8)
            f.text(x + 12, y + 52, "precomputed: the presignature", fill="sub")
        start = y + (342 if changed else 30)
        f.rect(x, start, 248, y + 478 - start, fill="message_wash", r=8)
        f.text(x + 12, y + (464 if changed else 52), "after the message arrives", fill="message")
        look = lambda waits: dict(stroke="message", width=1.7) if waits else {}
        for n, (step, top) in enumerate(zip(steps, tops)):
            f.rect(mid - 80, y + top, 160, 46, fill="page", r=6, **{"stroke": "line", **look(not changed or n == 3)})
            f.text(mid, y + top + 19, step[0], bold=True, anchor="middle")
            f.text(mid, y + top + 37, step[1], size=14.5, fill="sub", anchor="middle")
            if n < 3:
                at = top + 66
                f.line(mid, y + top + 46, mid, y + at)
                f.line(mid, y + at + 24, mid, y + tops[n + 1] - 1, arrow=True)
                f.box(mid - 50, y + at, 100, 24, f"challenge {n + 1}", size=14, r=12, **look(not changed or n == 2))
        colour, width = ("sub", 1.3) if changed else ("message", 2)
        f.path(f"M{x + 44},{y + 129} V{y + 87} H{mid - 82}", stroke=colour, width=width, arrow=True)
        f.line(x + 80, y + 142, mid - 52, y + 142, stroke=colour, width=width, arrow=True)
        if changed:
            f.box(x + 7, y + 129, 72, 26, "public key", size=14, r=13, fill="wash", stroke="none", ink="sub")
            pill(x + 8, y + 362)
            f.line(x + 80, y + 362, mid - 52, y + 362, stroke="message", width=2, arrow=True)
        else:
            pill(x + 8, y + 142)
    f.height = int(y + 502)


def rounds(f):
    y = f.title("The online rounds of Potluck", "A 2-of-3 key, with quorum A and B.") + 22
    a, c, b = 96, 280, 464
    f.rect(24, y, 512, 64, fill="wash", r=8)
    f.text(38, y + 27, f"Presigning in MPC: {measured('Rounds')} rounds, {measured('OfflineHM')} from each of the three.")
    f.text(38, y + 49, "Each holds {secret|shares of $a$ and of every node}.")
    top = y + 82
    for x, name in ((a, "signer A"), (c, "coordinator"), (b, "signer B")):
        f.line(x, top + 30, x, top + (420 if x == c else 392), dash="2 4")
        f.box(x - 56, top, 112, 30, name, bold=True)

    def send(yy, label, outward, colour):
        for x in (a, b):
            near, far = (c - 5, x + 5) if x < c else (c + 5, x - 5)
            f.line(*((near, yy, far, yy) if outward else (far, yy, near, yy)), stroke=colour, width=1.8, arrow=True)
            f.text((x + c) / 2, yy - 8, label if x < c else label.replace("A's", "B's"), size=14.5, fill=colour, anchor="middle")

    for n, yy in ((1, top + 46), (2, top + 226)):
        f.line(24, yy, 536, yy, stroke="rule")
        f.text(24, yy + 23, f"Round {n}", bold=True)
    send(top + 100, "message, quorum", True, "message")
    send(top + 140, "masked shares: $a$, tags", False, "secret")
    f.box(c - 134, top + 158, 268, 50, "The masks cancel only if both\nanswered the same request: {public|$a$ opens}.", size=14.5)
    send(top + 274, "$a$ and A's tag", True, "public")
    for x in (a, b):
        f.box(x - 62, top + 290, 124, 50, "check the tag,\ncompute $Δ$", size=14.5)
    send(top + 378, "shares of selected nodes", False, "secret")
    f.box(c - 120, top + 404, 240, 36, "one ordinary FAEST′ signature", bold=True, fill="public_wash", stroke="public", ink="public", width=1.6)
    f.text(c, top + 466, f"{measured('OnlineBytes')} from each signer, {measured('OnlineLAN')} on an emulated LAN", fill="sub", anchor="middle")
    f.height = int(top + 490)


def labels(f):
    y = f.title("VOLE matrix, gate labels and the key",
                "The verifier's bits are the signer's, flipped (●) wherever\n$u$ and the challenge $Δ$ both have a 1.") + 18
    u, delta, cell = [1, 0, 1, 1, 0, 1], [1, 0, 0, 1, 1, 0], 25
    flips = [[a & b for b in delta] for a in u]
    row, column = 2, 3
    assert flips[row] == delta and [r[column] for r in flips] == u
    for x, name, colour, note in ((84, "Read by rows", "public", "$v_i + u_i Δ$\na linear function at $Δ$"),
                                  (364, "Read by columns", "secret", "$L$ or $L + u$\none of a pair of labels")):
        by_rows, top = x < 200, y + 82
        f.text(x - 60, y + 26, name, size=17, bold=True)
        f.text(x - 11, top - 15, "$Δ$", size=17, fill="public", anchor="end")
        f.text(x - 44, top + 3 * cell + 4, "$u$", size=17, fill="secret", anchor="end")
        for b, bit in enumerate(delta):
            f.box(x + b * cell, top - 33, cell - 2, cell - 2, f"${bit}$", fill="public_wash", stroke="none", ink="public", r=3)
        for j, bit in enumerate(u):
            f.box(x - 33, top + j * cell, cell - 2, cell - 2, f"${bit}$", fill="secret_wash", stroke="none", ink="secret", r=3)
            for b in range(6):
                picked = j == row if by_rows else b == column
                f.rect(x + b * cell, top + j * cell, cell - 2, cell - 2, fill="rule" if picked else "wash", r=3)
                if flips[j][b]:
                    f.circle(x + (b + 0.5) * cell - 1, top + (j + 0.5) * cell - 1, 5.5 if picked else 4, fill=colour if picked else "line")
        w, h = (6, 1) if by_rows else (1, 6)
        f.rect(x - 3 + (0 if by_rows else column * cell), top - 3 + (row * cell if by_rows else 0), w * cell + 4, h * cell + 4,
               stroke="ink", r=5, width=1.8)
        f.text(x + 3 * cell - 18, top + 6 * cell + 28, note, size=15.5, anchor="middle", leading=1.4)
    y += 314
    f.line(24, y, 536, y, stroke="rule")
    f.text(24, y + 32, "The signer hashes both labels of a pair", size=17, bold=True)
    for x, colour, name, note in ((24, "public", "$L′$", "the verifier computes it"), (336, "secret", "$L′ + u$", "stays hidden")):
        f.rect(x, y + 50, 200, 58, fill=colour + "_wash", stroke=colour, r=6)
        f.text(x + 100, y + 75, name, size=19, fill=colour, anchor="middle", bold=True)
        f.text(x + 100, y + 96, note, anchor="middle")
    f.line(232, y + 86, 328, y + 86, stroke="secret", width=1.6, arrow=True)
    f.text(280, y + 76, "add $u$", fill="secret", anchor="middle")
    f.text(24, y + 146, "The same $u$ masks the key:  ${public|d} = {key|k} + {secret|u}$", size=17, bold=True)
    base = y + 198
    f.text(268, base, "{secret|hidden label}$  =$", size=22, anchor="end", bold=True)
    for x, half, term, colour, note in ((322, 38, "$L′ + d$", "public", "public"), (420, 24, "$k$", "key", "the key")):
        f.text(x, base, term, size=23, fill=colour, anchor="middle", bold=True)
        f.brace(x - half, x + half, base + 10, stroke=colour)
        f.text(x, base + 36, note, fill=colour, anchor="middle")
    f.text(380, base, "$+$", size=23, anchor="middle", bold=True)
    f.height = int(base + 60)


@cache
def bounds():
    """The classical levels for FAEST-EM-128f against log2 of the number of signatures, compared with the paper's table."""
    level = lambda hiding: {s: float(v) for s in range(65) if (v := rom.level(SET["EM-128f"], s, "A0", hiding)) != "void"}
    many, single = level("A2*"), level("PRP")
    row = paper.by_set("rom.tex", "tab:ours")["EM-128f"]
    assert set(many.values()) == {float(row[0])} and len(many) == 65
    assert [single[0], single[32]] == [float(row[3]), float(row[4])] and 64 not in single
    return many, single


def levels(f):
    many, single = bounds()
    y = f.title("Classical security level of FAEST-EM-128f",
                "Bits of security from the proof, with generic attacks\non AES taken as optimal.")
    left, right, high, low = 64, 524, 128, 60
    at = lambda s, v: (left + (right - left) * s / 64, y + 52 + (high - v) * 3.5)
    for s in range(16, 64, 16):
        f.line(*at(s, high), *at(s, low), stroke="wash")
    for v in range(high, low, -16):
        f.line(*at(0, v), *at(64, v), **(dict(dash="2 4") if v == high else dict(stroke="wash")))
        f.text(left - 10, at(0, v)[1] + 5, str(v), fill="sub", anchor="end")
    f.text(right, at(0, high)[1] - 8, "target", fill="sub", anchor="end")
    f.poly([at(*q) for q in single.items()], stroke="sub", width=2.2)
    f.poly([at(*q) for q in many.items()], stroke="ink", width=3)
    f.text(right, at(0, many[64])[1] + 23, f"multi-key assumption: {many[64]}", bold=True, anchor="end")
    x, yy = at(32, single[32])
    f.circle(x, yy, 4.5, fill="sub")
    f.text(x + 12, yy - 30, f"tree from single-key security:\n{single[32]} after $2^{{32}}$ signatures", fill="sub")
    last = max(single)
    x, yy = at(last, single[last])
    f.path(f"M{x - 5},{yy - 5} l10,10 m0,-10 l-10,10", stroke="sub", width=2.2)
    f.text(x + 14, yy - 24, f"no bound\nafter $2^{{{last}}}$", fill="sub", leading=1.45)
    axis = at(0, low)[1] + 6
    f.line(left, axis, right, axis)
    for s in range(0, 65, 16):
        f.line(at(s, low)[0], axis, at(s, low)[0], axis + 5)
        f.text(at(s, low)[0], axis + 24, f"$2^{{{s}}}$" if s else "$1$", fill="sub", anchor="middle")
    f.text((left + right) / 2, axis + 50, "number of signatures", fill="sub", anchor="middle")
    f.height = int(axis + 72)


if __name__ == "__main__":
    drawings = [order, rounds, labels, levels]
    if unknown := set(sys.argv[1:]) - {d.__name__ for d in drawings}:
        sys.exit(f"no drawing named {', '.join(sorted(unknown))}")
    render([d for d in drawings if d.__name__ in sys.argv[1:] or len(sys.argv) == 1], HERE)
