#!/usr/bin/env python3
"""The centred row of Glaze: the output of specs/reference/glaze_centred.py against section 9 of specs/glaze-centred.md.

Run: python3 printed.py FILE   with that specification as FILE. It runs the reference beside FILE with 16 trials, in about
ten minutes. It exits 0 if each printed line stands in a block of the section, and each value of four or more characters
in the blocks before the last is printed. It also compares the verdicts that ../tests/centred.rs holds for a very wide
row 0, and some figures of the section's prose, which stand here as literals.

The reference runs no code of the crates. It reads the two digests pd from the specification, so a change of one shows in
the names.
"""
import subprocess
import sys
from pathlib import Path

from lines import VALUE, Section, words


def compare(section, printed, test):
    expect, failed, wide, nonce, heads = section.expect, section.failed, [], [], set()

    def claim(holds, what):
        if not holds:
            failed.append(what)

    for line in printed.splitlines():
        w = words(line)
        v = [x for x in w if VALUE.fullmatch(x)]
        head = " ".join(w[:3])
        heads.add(head)
        if w[0] == "stream":
            expect("stream begins", v[:1]), expect("reduced SHA-256", v[1:])
        elif w[0] == "w":
            expect("w f", v[:20]), expect("noise", ["50000", *v[20:]])
        elif head == "Centre ones every":
            expect("ones every f {1} g {2} y {3} everywhere saturates g {5} y {6}".format(*v), v)
        elif w[0] == "Centre":
            expect(w[1], v)
        elif head == "control a saturating":
            claim(w[-5:] == ["on", "stream", "least", "most", "leastM"], line)
        elif w[0] == "SteerC":
            expect(f"{w[1]} {w[2]}", w[3:])
        elif w[0] == "void":
            claim(w[1] == "True", line), expect("reduced void", ["12", "322642"])
        elif head == "Rate row 17":
            claim(f"assert_eq!(trials, 0x{w[-1]});" in test, line)
        elif w[0] in ("Rate", "n_0", "Steer", "tables"):
            expect("row", v)
        elif w[0] == "KeyCheck":
            if "control" in w:
                wide, v = wide + v[-4:], v[:-4]
            claim("tie" not in w or v[-2] == "22", line)
            labels = " ".join(x for x in w if x in ("tie", "spike", "pass", "K3", "K4"))
            expect(labels, v if "K4" in w else v[:-3] + v[-1:])
        elif head == "control the cell":
            expect("control cell", v), expect("control var2 kappa begins", wide)
        elif w[0] == "g":
            expect("g times", v)
        elif w[0] == "nonce":
            expect("", v[:-1]), claim(v[-1] == ("8" if v[0] == "28" else "12"), line)
        elif w[0] == "centres":
            expect("", v), claim(float(w[-4]) > -39 and min(map(float, w[-3:])) > -52, line)
        elif line.startswith("  control"):
            nonce.append(v[-1]), claim(w[-1] == "fails", line)
        elif w[0] == "names":
            expect("", v[:6]), expect("", v[:1] + v[6:])
        elif w[0] in ("pick-view", "list"):
            expect(w[0], v)
        elif head == "control the row":
            expect("control row name sn", v)
        elif w[0] == "records":
            expect("all records", v)
        elif w[0] == "each":
            for first, last, at in ((1, 10, 0), (11, 20, 10), (21, 28, 20), (101, 111, 28), (112, 122, 39)):
                expect("rows to", [first, last, *v[at : at + last - first + 1]])
        elif head == "control B of":
            expect("control B", v)
        elif w[0] == "deal":
            expect("list g entry", v)
        elif w[0] == "entry":
            expect("entry", v[1:]), expect("an entry with row", ["2", v[0]])
        else:
            failed.append(f"a line of unknown form: {line}")
    claim(len(nonce) == 15, "the controls on the centres are not five for each row")
    claim({"control a saturating", "Rate row 17"} <= heads, "a control or the wide row is not printed")
    expect("controls on row 12 var2 w {} first draw {}".format(*nonce[10:12]), nonce[10:12])
    expect("var2 Gamma {} off w {} Gamma {}".format(*nonce[12:]), nonce[12:])
    failed += [f"not printed: {value}" for value in section.unformed(4, last=False)]


def main():
    file = Path(sys.argv[1]).resolve()
    run = subprocess.run([sys.executable, file.parent / "reference/glaze_centred.py", "16"], capture_output=True, text=True)
    if run.returncode:
        sys.exit(run.stderr)
    section = Section(file.read_text())
    compare(section, run.stdout, (Path(__file__).resolve().parents[1] / "tests/centred.rs").read_text())
    print("\n".join(section.failed) or "all lines agree")
    return 1 if section.failed else 0


if __name__ == "__main__":
    sys.exit(main())
