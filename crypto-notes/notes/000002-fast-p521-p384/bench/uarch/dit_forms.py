#!/usr/bin/env python3
"""dit_forms.py: every instruction form in the AArch64 assembly of the C and Rust implementations, set against the extract of Arm's pages
in code/tools/dit_a64.txt.  It reads all the text, whether secrets reach it or not, and prints the forms that the extract lacks or gives
with a condition (sve2: where SVE2 is implemented; predicate: for a fixed predicate) or without the promise of PSTATE.DIT (no).  It fails unless these are the forms in results/dit-forms.txt (--write replaces that file)."""
import collections, os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CODE = HERE + "/../../code"
PREFIX = "" if os.uname().machine == "aarch64" else "aarch64-linux-gnu-"


def form(text):
    op, _, rest = text.partition("\t")
    ops = [o.strip() for o in re.findall(r"\[[^]]*\]!?|\{[^}]*\}(?:\[\d+\])?|[^,]+", rest.split("//")[0]) if o.strip()]
    ops = [o for o in ops if o] or [""]
    kind = "sve" if any(re.match(r"\{?[zp]\d\d?\b", o) for o in ops) else "neon" if any(re.match(r"\{?[vqdshb]\d\d?\b", o) for o in ops) and not re.match(r"bl?$|b\.|[ct]bn?z|adrp?$", op) else "base"
    how = "memory" if any(o[:1] == "[" for o in ops) else "element" if ops[-1].endswith("]") else "immediate" if ops[-1][:1] == "#" or len(ops) > 2 and ops[-2][:1] == "#" else "registers"
    how += "-lane" * (how == "memory" and ops[0][0] == "{" and ops[0][-1] == "]")
    how += "-predicated" * any(re.match(r"p\d+(/[mz])?$", o) for o in ops[1:2])
    how += "-dit" * (op in ("mrs", "msr") and "dit" in ops)
    how += "-general" * (kind != "base" and how != "memory" and any(re.match(r"[xw](\d|zr)", o) for o in ops))
    op = op.split(".")[0]
    return f"{kind} {op.rstrip('2') if kind == 'neon' and not re.match('zip|uzp|trn|ld|st', op) else op} {how}"


# aliases that objdump prints, by the form whose page they share; further forms of the kinds that the extract marks none (branches, hints, system registers, addresses of code)
ALIAS = {"base cinv registers": "base csinv registers", "base cneg registers": "base csneg registers", "base negs registers": "base subs registers",
         "base ngc registers": "base sbc registers", "base ngcs registers": "base sbcs registers", "base ands immediate": "base tst immediate",
         "neon mov element-general": "neon umov element-general"}
NO_DATA = re.compile(r"base (adrp?|autiasp|paciasp|bti|sb|tbnz|msr immediate-dit)\b")
said = {" ".join(w[:3]): w[3] for w in (l.split() for l in open(CODE + "/tools/dit_a64.txt") if l[0] != "#")}
with tempfile.TemporaryDirectory() as t:
    subprocess.run([PREFIX + "gcc", "-c", "-I" + CODE + "/small/asm", "-o", t + "/a.o", CODE + "/small/asm/machine_aarch64.S"], check=True)
    dump = subprocess.run([PREFIX + "objdump", "-d", "--no-show-raw-insn", "-j", ".text", t + "/a.o"], check=True, capture_output=True, text=True).stdout
count = collections.Counter(form(m[1]) for m in re.finditer(r"^ *[0-9a-f]+:\t(\S.*)", dump, re.M))
lines = [f"{sum(count.values())} instructions in {len(count)} forms"] + [f"{f}: {said.get(f, 'not in the extract')}, {n}" for f, n in sorted(count.items()) if said.get(ALIAS.get(f, f)) not in ("yes", "none") and not NO_DATA.match(f)]
lines.append("outside the list: " + ", ".join(sorted(f[5:] for f in count if said.get(f) == "none" or NO_DATA.match(f))))
text, path = "\n".join(lines) + "\n", HERE + "/results/dit-forms.txt"
print(text, end="")
if "--write" in sys.argv:
    open(path, "w").write(text)
sys.exit(text != open(path).read())
