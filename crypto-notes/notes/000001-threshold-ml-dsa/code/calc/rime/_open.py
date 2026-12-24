"""The rows of the open form (suite 9), read from the specification of the variants."""
from dataclasses import dataclass
from pathlib import Path

SPEC = Path(__file__).resolve().parents[3] / "specs" / "rime-variants.md"


@dataclass(frozen=True)
class Rank:
    v: int  # a nonce has the variances 32 v and v
    ell: int  # Z ln M, for Z = 64 v
    nom: int
    nb: int
    ceiling: int  # Qb
    phi: int  # the forcing level, in units of 2^-16


@dataclass(frozen=True)
class OpenRow:
    t: int
    n: int
    vp: tuple  # 256 times the variances of a piece
    k: int
    hidden: int
    tilt: int
    off: int
    ranks: tuple  # one entry for each rank


def open_rows():
    lines = []
    for line in SPEC.read_text().split("\nsuite 9:", 1)[1].splitlines()[1:]:
        if line.startswith("    |"):
            lines[-1] += line
        elif line[:1].isdigit():
            lines.append(line)
        else:
            break
    out = []
    for line in lines:
        head, *groups = [[int(x) for x in part.split()] for part in line.split("|")]
        ranks = tuple(Rank(*groups[j % len(groups)]) for j in range(head[0]))
        out.append(OpenRow(head[0], head[1], tuple(head[2:4]), *head[4:8], ranks))
    return out
