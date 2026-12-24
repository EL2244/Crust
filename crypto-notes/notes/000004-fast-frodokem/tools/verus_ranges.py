#!/usr/bin/env python3
"""Calls of the routines at the ends of their ranges, and one step outside, against the contracts.

Verus assumes the contracts of frodo/kernel.rs, so a requires that asked for too little would break no
proof. The table has the counts and lengths that the Lean theorems assume and the wrappers check. For a
copy of code/, the script writes a caller for each case. Verus has to accept the callers inside the ranges
and to refuse the others for a precondition. It also has to refuse what a twin in frodo/portable.rs gives
and the theorem does not. tools/verus.sh runs it.
"""
import json, os, pathlib, re, shutil, subprocess, sys, tempfile

NOTE = pathlib.Path(__file__).resolve().parent.parent
AES = ("out=16*n {s}=16*n scratch=30976+16*n stream=blocks*rate", "",
       "n=640 blocks=46 rate=136; n=976 blocks=116 rate=168; n=1344 blocks=159; blocks=0",
       "n=648 blocks=1; n=640 blocks=47; n=976 blocks=117; n=1344 blocks=160; rate=0; rate=144")
TABLE = "all_small(s); holds_operand(layout@, {t}@, s, n as nat)"
STRIDE = "n=640 stride=1279; stride=4097"
# routine: lengths, conditions on contents, cases inside, cases outside. A case changes the first one inside.
ROUTINES = {
    "sample": ("", "", "x=128 top=32767; x=65536", "x=0; x=64; x=129; top=32768 at=0; top=32768 at=11"),
    "aes_as": (AES[0].format(s="st"), *AES[1:]),
    "aes_sa": (AES[0].format(s="s"), *AES[1:]),
    "sponge2": ("input=blocks*rate_in out=blocks*rate_out", "",
                "blocks=1 rate_in=136 rate_out=168; blocks=1024 rate_in=168 rate_out=136; rate_in=0; rate_out=0",
                "blocks=0; blocks=1025; rate_in=144; rate_out=144; rate_in=1; rate_out=1"),
    "shake_rows": ("out=lanes*stride", "",
                   "form=Zmm lanes=8 blocks=1 stride=176 first=65528; blocks=16 stride=4096; form=Avx2 lanes=4 first=65532",
                   "blocks=0; blocks=17 stride=4096; stride=175; stride=4097; first=65529; form=Vl lanes=4 first=65533"),
    "rows_as": ("out=16*count st=16*n rows=count*stride", "",
                "n=640 count=4 stride=1280; n=1344 count=8 stride=4096", f"n=648 stride=4096; count=0; count=6; count=12; {STRIDE}"),
    "rows_sa": ("out=16*n s=16*n rows=count*stride", "",
                "form=Avx2 count=4 n=640 first=636 stride=1280; form=Vnni count=8 first=632 stride=4096",
                f"n=648 stride=4096; first=637; form=Vnni count=8 first=633; {STRIDE}"),
    "prepare": ("table=32*n+256 s=16*n", "all_small(s@)", "layout=Dot n=640; layout=Mla n=1344", "n=648"),
    "sa_tile": ("table=32*n+256 s=16*n out=128",
                TABLE.format(t="old(table)") + "; holds_terms(layout@, old(table)@, rk@, false, n as nat)",
                "layout=Dot n=640 first=632 states=50; layout=Mla first=0 states=0; states=25",
                "n=648; first=4; first=640; states=1; states=75"),
    "as_tile": ("table=32*n+256 s=16*n out=16*count",
                TABLE.format(t="table") + "; holds_terms(layout@, table@, rk@, true, n as nat)",
                "layout=Dot count=4 n=640 first=636 states=25; layout=Mla count=8 first=632 states=50; states=0",
                "n=648; first=637; layout=Mla count=8 first=633; states=1; states=50; layout=Mla count=8 first=0 states=75"),
    "table_rows_as": ("table=32*n+256 s=16*n out=64 rows=4*stride", TABLE.format(t="table"),
                      "layout=Dot n=640 stride=1280; layout=Mla n=1344 stride=4096", f"n=648 stride=4096; {STRIDE}"),
    "table_rows_sa": ("table=32*n+256 s=16*n out=16*n rows=count*stride", TABLE.format(t="table"),
                      "layout=Dot n=640 first=636 count=4 stride=1280; layout=Mla first=616 count=24 stride=4096",
                      f"n=648 stride=4096; first=2; first=0 count=6; count=0; first=0 count=28; count=8; first=640; {STRIDE}"),
    "squeeze_rows": ("states=25*lanes out=lanes*stride", "",
                     "form=Two lanes=2 blocks=1 stride=168; form=Three lanes=3 blocks=16 stride=4096; form=Four lanes=4",
                     "blocks=0; blocks=17 stride=4096; stride=167; stride=4097"),
}
# routine, case, and what no theorem gives after that call.
UNSAID = [("sponge2", "rate_in=0", "group(states@, 0) == absorb_blocks(group(old(states)@, 0), input@, 0)")]


def cases(lengths, contents, inside, outside):
    """Whether the case is inside, its values, its conditions and its description."""
    read = lambda text: dict(item.split("=") for item in text.split())
    first, contents = read(inside.split(";")[0]), list(filter(None, contents.split("; ")))

    def values(text):
        given = first | read(text)
        numbers = {k: int(v) for k, v in given.items() if v.isdigit()}
        return given | {k: eval(v, numbers) for k, v in read(lengths).items()}

    yield from ((True, values(text), contents, text) for text in inside.split("; "))
    yield from ((False, values(text), contents, text) for text in outside.split("; "))
    for name in read(lengths):
        for step in (-1, 1):
            yield False, values("") | {name: values("")[name] + step}, contents, f"{name} of a length off by {step}"
    for left in contents:
        yield False, values(""), [c for c in contents if c != left], f"without {left}"


def caller(number, routine, signature, values, contents, about):
    ghost = "s" in values and not re.search(r"\bs:", signature)
    needs = list(contents)
    for name, kind in re.findall(r"(\w+): ([^,]+)", signature) + ghost * [("s", "Seq")]:
        if name in values:
            read = {"&m": f"old({name})@.len()", "&[": f"{name}@.len()", "Se": "s.len()", "Ru": f"{name}@"}.get(kind[:2], name)
            needs.append(f"{read} == {kind[5:-1] + '::' if kind[:2] == 'Ru' else ''}{values[name]}")
    if routine == "sample":
        at = values.get("at", 0)
        needs += [f"word(table@, {at}) == {values['top']}", f"forall|i: int| 0 <= i < 12 && i != {at} ==> #[trigger] word(table@, i) == 0"]
    after = f"proof! {{ assert({about[5:]}); }}" if about.startswith("that ") else ""
    arguments = ", ".join(re.findall(r"(\w+):", signature))
    return (f"#[verus_spec({ghost * 'with Ghost(s): Ghost<Seq<u8>> '}requires {', '.join(needs)})] fn case{number}({signature}) "
            f"{{ {ghost * 'proof_with! { Ghost(s) } '}{routine}({arguments}); {after} }}")


def main():
    kernel = (NOTE / "code/src/frodo/kernel.rs").read_text()
    found = dict(re.findall(r"^\)\)\]\n(?:#.*\n)*pub\(crate\) fn (\w+)\(([^)]*)\)", kernel, re.M))
    assert set(found) == set(ROUTINES), "the table and kernel.rs name other routines"
    every = [(routine, *case) for routine, row in ROUTINES.items() for case in cases(*row)]
    every += [(r, False, next(c[2] for c in every if c[0] == r and c[4] == case), [], "that " + claim) for r, case, claim in UNSAID]
    lines = ["use super::kernel::*; use super::spec::kernels::*; use crate::sha3::{group, spec::*}; use vstd::prelude::*;"]
    lines += [caller(i, r, " ".join(found[r].split()), *case) for i, (r, _, *case) in enumerate(every)]
    deps = pathlib.Path(os.environ.get("CARGO_TARGET_DIR") or NOTE / "code/target/verus") / "debug/deps"
    with tempfile.TemporaryDirectory() as folder:
        src = pathlib.Path(shutil.copytree(NOTE / "code/src", folder + "/src"))
        (src / "frodo/ranges.rs").write_text("\n".join(lines))
        with open(src / "frodo/mod.rs", "a") as file:
            file.write("mod ranges;\n")
        out = subprocess.run(
            [os.path.join(os.environ.get("VERUS_BIN", ""), "verus"), "--crate-type=lib", "--crate-name=fastfrodo", "--edition=2024",
             "-Ctarget-cpu=x86-64-v3", f"--extern=zeroize={next(deps.glob('libzeroize-*.rlib'))}", "--error-format=json",
             "--verify-only-module=frodo::ranges", "--num-threads=1", "src/lib.rs"], cwd=folder, capture_output=True, text=True)
    errors = [e for line in out.stderr.splitlines() if line.startswith("{") and (e := json.loads(line)).get("level") == "error" and e["spans"]]
    expected = ("precondition not satisfied", "assertion failed")
    refused = {s["line_start"] - 2 for e in errors if e["message"] in expected
               for s in e["spans"] if s["file_name"].endswith("ranges.rs")}
    wrong = [f"{r}: {'refuses' if inside else 'accepts'} {about}" for i, (r, inside, _, _, about) in enumerate(every) if inside == (i in refused)]
    wrong += [e["message"] for e in errors if e["message"] not in expected]
    accepted = sum(case[1] for case in every)
    if not wrong and f"{accepted} verified, {len(every) - accepted} errors" not in out.stdout:
        wrong = [out.stdout + out.stderr]
    print("\n".join(wrong) or f"verus_ranges.py: {accepted} calls accepted, {len(every) - accepted} refused")
    return bool(wrong)


if __name__ == "__main__":
    sys.exit(main())
