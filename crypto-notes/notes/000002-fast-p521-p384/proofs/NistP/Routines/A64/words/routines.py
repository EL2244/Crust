"""The lines of a piece: what it reads and writes, and its formulas in the words of stage files."""
import re
import lines384

P, H = lines384.C.p, lines384.H


def split(line):
    sep = ":=" if ":=" in line else "=" if "=" in line else "~"
    dst, expr = (x.strip() for x in line.split(sep))
    return dst, sep, expr


def apart(lines):
    """two products side by side as two lines"""
    return [x for l in lines for x in ([a.strip() + " = " + b.strip() for a, b in zip(*(s.split("|") for s in l.split("@")))] if "@" in l else [l])]


def reads(expr):
    return [w for w in re.findall(r"[A-Za-z]\w*", expr) if w not in ("half", "unh", "difh", "sumh")]


def sides(lines, where):
    """the names that the routine reads from its places, and those that it writes there, in the order of the places"""
    ins, made = [], set()
    for l in apart(lines):
        dst, _, expr = split(l)
        ins += [w for w in reads(expr) if w not in made and w not in ins]
        made.add(dst)
    assert all(w in where for w in ins), (ins, lines)
    return [n for n in where if n in ins], [n for n in where if n in made]


def formula(expr):
    """a line of the generator in the words of stage files"""
    if m := re.fullmatch(r"(half|unh|difh|sumh)\((.*)\)", expr):
        a = [x.strip() for x in m[2].split(",")]
        return {"half": "%s / 2", "unh": "%s - " + hex(H), "difh": "%s - %s", "sumh": "%s + %s - " + hex(2 * H)}[m[1]] % tuple(a)
    return ("0 - " + expr[1:] if expr[0] == "-" else expr).replace("*", " * ")
