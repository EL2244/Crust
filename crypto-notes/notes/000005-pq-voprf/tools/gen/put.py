"""For the generators: the parameters, and put."""
import json, pathlib, re

ROOT = next(p for p in pathlib.Path(__file__).resolve().parents if (p / "params").is_dir())
LEAN = ROOT / "lean/Sylvanite"
J = json.loads((ROOT / "params/suites.json").read_text())
START = r"^((?:/--(?:(?!-/).)*-/\s*|set_option [^\n]* in\n|noncomputable )*(?:theorem|def|abbrev|instance|example) )"


def put(text, *parts):
    """Writes the declarations of text. A part is a file, or a file and a pattern for the names that go there; the first that fits
    takes the declaration. A file keeps what stands before its first declaration (imports, namespace) and its last line."""
    pieces = re.split(START, text, flags=re.M | re.S)
    assert not pieces[0].strip(), pieces[0]
    parts = [(p, "") if isinstance(p, str) else p for p in parts]
    out = {f: "" for f, _ in parts}
    for a, b in zip(pieces[1::2], pieces[2::2]):
        out[next(f for f, names in parts if re.match(names, b))] += a + b
    for f, body in out.items():
        old = (p := LEAN / f"{f}.lean").read_text()
        new = re.split(START, old, flags=re.M | re.S)[0] + body.rstrip("\n") + "\n" * (1 + (old.splitlines()[-2] == "")) + old.splitlines()[-1] + "\n"
        if new != old:
            p.write_text(new)
