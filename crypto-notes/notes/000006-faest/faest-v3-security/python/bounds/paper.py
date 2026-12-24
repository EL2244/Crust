"""Reads the tables of the paper from its LaTeX sources, and compares computed rows with them."""

import re
import sys
from pathlib import Path

TEX = Path(__file__).resolve().parents[2] / "tex"


def rows(tex_file, label):
    """The rows under the head of the table with this label, as lists of cells.

    Dollar signs and spaces are dropped, and a dagger becomes a star.
    """
    text = (TEX / tex_file).read_text(encoding="utf-8")
    tables = re.findall(r"\\begin\{table\}.*?\\end\{table\}", text, re.S)
    (table,) = [t for t in tables if f"\\label{{{label}}}" in t]
    body = table.split(r"\midrule")[1].split(r"\bottomrule")[0]
    body = re.sub(r"[$\s]", "", body.replace(r"$^\dagger$", "*"))
    return [row.split("&") for row in body.split("\\\\") if row]


def by_set(tex_file, label):
    """The cells of a table by parameter set. A row such as "128s / f" is split in two."""
    table = {}
    for name, *cells in rows(tex_file, label):
        if "/" not in name:
            table[name] = cells
            continue
        s = name.split("/")[0]
        for side, key in enumerate((s, s[:-1] + "f")):
            # One value stands for both sets, and so does a star.
            star = ["*" if cell.endswith("*") else "" for cell in cells]
            table[key] = [c.rstrip("*").split("/")[-side] + m for c, m in zip(cells, star)]
    return table


def compare(label, computed, printed):
    """Stop with an error unless the computed table has the paper's rows, and no others."""
    wrong = [key for key in {**computed, **printed} if computed.get(key) != printed.get(key)]
    for key in wrong:
        print(f"{key}: computed {computed.get(key)}, printed {printed.get(key)}", file=sys.stderr)
    if wrong:
        sys.exit(f"The table {label} differs from the paper.")
    print(f"The table {label} agrees with the paper.")


def summary(lean=False):
    """The left or the right half of the table in the introduction, by the name of the row."""
    cells = [row for row in rows("introduction.tex", "tab:summary") if len(row) > 1]
    return {row[0].replace(r"\quad", ""): row[5:] if lean else row[1:4] for row in cells}
