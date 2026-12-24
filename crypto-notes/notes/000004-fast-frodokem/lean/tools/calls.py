#!/usr/bin/env python3
"""Write the calls that the _CONTRACT claims are about as Rust, or with --check compare them.

For each statement of Spec/Contracts.lean a function tells the Kani harnesses which routine has to run,
with which arguments and which size of frame, and then calls the function of that contract if it is in
frodo/kernel.rs. The routines, variants and frames are those of Challenge.lean. A table goes by its
name. A statement of another shape is refused; `meets` and `ready` are not read.
"""

import re
import sys

from common import LEAN, NOTE, Failure, write

SRC = NOTE / "code/src"
TABLES = {"round_constants": "RC", "sponge2_table": "SPONGE2", "keccak_pair_counts": "COUNTS"}
ARCHS = {"X86": "x86_64", "Arm": "aarch64"}
STATEMENT = re.compile(
    r"def (\w+)_contract((?: \(\w+ : [\w.]+\))*) : Prop := ∀ \[Unspecified\] ([\w ]+), "
    r"meets mc (\w+) \[((?:\(\w+, \w+\)(?:, )?)*)\] \((\w+) ([\w ]+)\) \[([^\[\]]*)\] (?=def |end )")
CLAIM = re.compile(r"def \w+_CONTRACT : Prop := (\w+)_contract (?:\(entry )?(?:frodo_|(?=sha3_))(\w+)_mc\)?((?: \.\w+| \d+)*) (?=def |end )")
# What may be declared besides: nothing that could give a name of the statements another meaning.
OTHER = re.compile(r"\b(?:(?:def|abbrev) (?!\w+_contract |[A-Z\d_]+ |Table |ready |meets )|"
                   r"(?:theorem|instance|opaque|notation|infix[lr]?|prefix|postfix|macro\w*|syntax|export)\b)")
TOKEN = re.compile(r"\s*(BitVec\.ofNat 64 (?:(\w+)\.len|\((\w+)\.len / (\d+)\))|<<< \d\d?\b|\|\|\||[+*]|\d+#64|\w+(?:\.ptr)?)")


def namespaces(file: str, kind: str):
    """The text of each architecture on one line, and the number of definitions of the kind."""
    text = " ".join(re.sub(r"/-.*?-/|--[^\n]*", "", (LEAN / file).read_text(), flags=re.S).split()) + " "
    if "-/" in text or OTHER.search(text) or (kind == "CONTRACT" and re.search(r"def \w*[a-z]", text)):
        raise Failure(f"{file}: a declaration or a comment is not read")
    for name, arch in ARCHS.items():
        part = " ".join(re.findall(rf"namespace {name} (.*?end ){name} ", text))
        yield arch, part, len(re.findall(rf"def \w+_{kind}\b", part))


def word(text: str, rust: dict[str, tuple[str, str]]) -> str:
    """An argument as a Wrapping<u64>. rust gives the name and the type of each variable."""
    if "<<<" in text and re.search(r"[+*]", text):
        raise Failure(f"{text}: the two languages group these operators differently")
    out, at = [], 0
    while at < len(text):
        if not (m := TOKEN.match(text, at)):
            raise Failure(f"{text}: not read")
        token, at = m[1], m.end()
        name, kind = rust.get(m[2] or m[3] or token.removesuffix(".ptr"), (token, ""))
        is_slice = kind.startswith("&") and ";" not in kind
        if token.startswith("BitVec") and is_slice:
            out.append(f"Wrapping(({name}.len() / {m[4] or 1}) as u64)")
        elif token.endswith(".ptr") == is_slice and kind.startswith("&"):
            out.append(f"at({name})")
        elif kind == "usize" and "." not in token:
            out.append(f"Wrapping({name} as u64)")
        elif re.fullmatch(r"\d+(#64)?", token):
            out.append(f"Wrapping({token.removesuffix('#64')}u64)")
        elif token.startswith("<<<") and int(token[4:]) < 64 or token in ("|||", "+", "*"):
            out.append(re.sub(r"<<< (\d+)", r"<< \1usize", token).replace("|||", "|"))
        elif kind == "bool" and out == ["if"]:
            out.append(name)
        elif token in ("if", "then", "else") and not kind:
            out.append({"if": "if", "then": "{", "else": "} else {"}[token])
        else:
            raise Failure(f"{text}: {token} is not read")
    return " ".join(out) + (" }" if out[0] == "if" else "")


def function(statement, claims) -> str:
    _, given, bound, frame, tables, contract, applied, listed = statement
    given, applied = re.findall(r"\((\w+)", given), applied.split()
    tables = re.findall(r"\((\w+), (\w+)\)", tables)
    used = sorted(applied + [t for t, _ in tables] + [frame] * (frame in given))
    if sorted(set(given + bound.split())) != used or not dict(tables).keys() <= set(listed.split(", ")):
        raise Failure(f"{contract}: a variable is not used once, or a table is not passed")
    tables = dict(tables)
    printed = re.search(rf"^def {contract} (.*?) :\s+Contract where", (LEAN / "Gen/Verus.lean").read_text(), re.M | re.S)
    names = " ".join(re.findall(r"\(([\w ]+) :", printed[1])).split()
    text = (SRC / "frodo/kernel.rs").read_text() + (SRC / "sha3/mod.rs").read_text()
    public, signature = re.search(rf"^(pub\(crate\) )?fn {contract}\((.*?)\) \{{", text, re.M | re.S).groups()
    types = dict(re.findall(r"(\w+): ([^,]+)", signature))
    rust = {v: (n, types[n]) for v, n in zip(applied, names, strict=True) if n in types}
    want = [f"Holds(&{TABLES[tables[a]]})" if a in tables else f"Word({word(a, rust)})" for a in listed.split(", ")]
    variant, *more = [g for g in given if g != frame] or [None]
    if more or variant and not rust[variant][1].startswith("Runs<"):
        raise Failure(f"{contract}: a parameter is neither the variant nor the frame")
    rows = []
    for code, values in claims:
        value = dict(zip(given, values.split(), strict=True))
        rows.append((value.get(variant), f"(model::{code} as *const (), {int(value.get(frame, frame))})"))
    if variant:
        name, kind = rust[variant]
        arms = "".join(f"        {kind[5:-1]}::{v[1:]} => {row},\n" for v, row in rows)
        routine = f"match {name}.get() {{\n{arms}    }}"
    elif len(rows) == 1:
        routine = rows[0][1]
    else:
        routine = f"one_of(model, [{', '.join(row for _, row in rows)}])"
    # The functions of sha3/mod.rs are private: a harness calls them through the functions above them.
    if not public:
        types = ({} if len(rows) == 1 else {"model": "*const ()"}) | {n: t for n, t in rust.values()}
    lines = [f"pub(super) fn {contract}({', '.join(f'{n}: {t}' for n, t in types.items())}) {{",
             f"    let routine = {routine};",
             f"    expect(routine, [{', '.join(want + ['Unused'] * (8 - len(want)))}]);"]
    lines += [f"    kernel::{contract}({', '.join(types)});"] if public else []
    return "\n".join(lines + ["}"])


def main() -> int:
    head = "// Written by lean/tools/calls.py from lean/Spec/Contracts.lean and lean/Challenge.lean.\n"
    files = {SRC / "keccak/kani_calls.rs": head}
    for (arch, text, count), (_, claimed, routines) in zip(namespaces("Spec/Contracts.lean", "contract"),
                                                           namespaces("Challenge.lean", "CONTRACT")):
        statements, claims = STATEMENT.findall(text), CLAIM.findall(claimed)
        if not count or (len(statements), len(claims)) != (count, routines) or {s[0] for s in statements} != {c[0] for c in claims}:
            raise Failure(f"{arch}: a statement or a claim is not read")
        frodo = SRC / f"kernels/frodo/{arch}/kani_calls.rs"
        files[frodo] = head
        for s in statements:
            text = function(s, [c[1:] for c in claims if c[0] == s[0]])
            if s[5].startswith("kernel_"):
                files[SRC / "keccak/kani_calls.rs"] += f'\n#[cfg(target_arch = "{arch}")]\n{text}\n'
            else:
                files[frodo] += f"\n{text}\n"
        print(f"calls.py: {arch}, {count} statements, {routines} routines")
    return write(files)


if __name__ == "__main__":
    sys.exit(main())
