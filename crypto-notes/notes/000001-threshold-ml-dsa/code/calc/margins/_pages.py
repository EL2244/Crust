"""Fills the tables and lists of security/margins*.md from tables.out.

Run: python3 _pages.py [--check]

The text between <!-- table NAME --> and <!-- end --> is the part of tables.out under the heading NAME, with formulas in the form
that GitHub renders. The part Yardstick fills the last two columns of the table of cost models. With --check no file changes, and
the exit code is 1 if a page differs. If a fault is found, no file changes.
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
FOLDER = HERE.parents[2] / "security"
PAGES = sorted(FOLDER.glob("margins*.md"))
PARTS = dict(re.findall(r"(?ms)^### ([^\n]+)\n+(.*?)\n*(?=^### |\Z)", (HERE / "tables.out").read_text(encoding="utf-8")))
UNSHOWN = {"Failed"}  # parts that no page prints
GREEK = dict(zip("alpha beta gamma delta eta kappa lambda mu rho sigma tau omega".split(), "αβγδηκλμρστω"))
faults, used = [], set()


def as_text(formula):
    """A short formula in the text of a link, where GitHub renders no math."""
    forms = ((r"\\mathbf\{(\w)\}", "<b>{}</b>".format), (r"\\(%s)\b" % "|".join(GREEK), GREEK.get),
             (r"\^\{([^{}]*)\}", lambda x: f"<sup>{as_text(x)}</sup>"), (r"(?<!\\)\b([A-Za-z])\b", "<i>{}</i>".format), (r"(-)", lambda _: "−"))
    text = re.sub("|".join(form for form, _ in forms), lambda m: forms[m.lastindex - 1][1](m[m.lastindex]), formula)
    faults.extend([f"the text of a link holds the formula {formula}, which has no plain form"] * bool(re.search(r"[\\^_{}]", text)))
    return text


def shown(text):
    """A part of tables.out as the pages show it."""
    faults.extend(f"a lone dollar sign, or a formula in the form of the pages: {line[:60]}"
                  for line in text.split("\n") if line.count("$") % 2 or "$\x60" in line)
    text = re.sub(r"\[[^\[\]]*\]\(", lambda link: re.sub(r"\$([^$]+)\$", lambda m: as_text(m[1]), link[0]), text)
    faults.extend(f"a link to no file: {path}" for path in set(re.findall(r"\]\((?!https?:)([^)# ]+)", text)) if not (FOLDER / path).exists())
    return re.sub(r"\$([^$\n]+)\$", "$\x60\\1\x60$", text).replace("](../security/", "](")


def part(m):
    if m[1] not in PARTS or "<!-- table" in m[2] or not m[3]:
        faults.append(f"the marker {m[1]} names no part of tables.out, or has no end")
        return m[0]
    used.add(m[1])
    return f"<!-- table {m[1]} -->\n\n{shown(PARTS[m[1]])}\n\n<!-- end -->"


def models(m):
    rows, levels = m[2].split("\n")[:-1], PARTS["Yardstick"].split("\n")[2:]
    names = [level.split("|")[1].strip(" q") for level in levels]  # q40 is the row for depth 2^40
    ok = len(rows) == len(levels) and all(name in row.split("|")[1].lower() for name, row in zip(names, rows))
    if ok:
        used.add("Yardstick")
    else:
        faults.append("the rows of a table of cost models do not match the part Yardstick")
    return m[1] + "".join(row.rsplit("|", 3)[0] + "|" + level.split("|", 2)[2] + "\n" for row, level in zip(rows, levels))


def main():
    old = {page: page.read_text(encoding="utf-8") for page in PAGES}
    new = {page: re.sub(r"(?s)<!-- table ([^>]+) -->(.*?)(<!-- end -->|\Z)", part, text) for page, text in old.items()}
    new = {page: re.sub(r"(?m)^(\| Model \|.* ML-DSA-65 \| Strong form \|\n.*\n)((?:\|.*\n)+)", models, text) for page, text in new.items()}
    faults.extend(f"{page.name}: the markers do not pair" for page, text in old.items() if text.count("<!-- table ") != text.count("<!-- end -->"))
    faults.extend(f"no page holds the part {name}" for name in PARTS if name not in used | UNSHOWN)
    if faults:
        sys.exit("\n".join(["fault: " + fault for fault in dict.fromkeys(faults)] + ["no file changed"]))
    changed = [page for page in PAGES if new[page] != old[page]]
    for page in changed:
        print("differs:" if "--check" in sys.argv else "written:", page.name)
        if "--check" not in sys.argv:
            page.write_text(new[page], encoding="utf-8")
    return bool(changed) and "--check" in sys.argv


if __name__ == "__main__":
    sys.exit(main())
