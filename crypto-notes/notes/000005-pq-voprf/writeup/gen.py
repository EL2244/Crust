#!/usr/bin/env python3
r"""gen.py [docs | lean [check]]: writes gen/ (the values of \val, tables) from facts.py and fills the templates in docs/.
Without an argument a document that differs from its source is a fault; docs writes them."""
import json, re, sys, textwrap
import repo
from repo import HERE, ROOT
if sys.argv[1:2] == ["lean"]:  # lean: writes lean.json from the built tree; lean check: compares
    import lean
    new, f = lean.export(), HERE / "lean.json"
    sys.exit(f.write_text(new) and 0 if sys.argv[2:] != ["check"] else new != f.read_text() and "writeup/lean.json is stale: writeup/gen.py lean")
from facts import blocks, missing, tables, values

failed = missing
(gen := HERE / "gen").mkdir(exist_ok=True)
tables["values"] = "".join(rf"\expandafter\def\csname val@{k}\endcsname{{{v}}}" + "\n" for k, v in values.items())
for n, t in tables.items():
    (gen / f"{n}.tex").write_text(t)
(gen / "values.json").write_text(json.dumps(values, indent=0))

plain = lambda v: re.sub(r"\\(?:text|texttt|mathrm)\{([^}]*)\}", r"\1", str(v)).replace("{,}", ",")
fault = lambda text: failed.append(f"{src.name}: {text}") or "??"
def name(m):
    for n in repo.expand(m[1]):
        if len(repo.resolve(n)) != 1: fault(f"{n} resolves to {repo.resolve(n)[:3]}")
    return "`" + m[1] + "`"
def block(m):
    kind, _, arg = m[1].partition(" ")
    if kind == "claim":
        n, word, rests = map(str.strip, arg.split("|")); c = repo.CLAIMS.get(n) or {}
        return f"| C{c['n']} | {c['sentence']} | {c['about']}; {c['model']} | {word} | {rests} | [`{c['name']}`]({c['file']}#L{c['line']}) | {values[f'claim.{n}.lines']} |" if c else fault("no claim " + n)
    if kind == "lean": return "```lean\n" + repo.decls()[repo.resolve(arg)[0]][2].rstrip() + "\n```" if len(repo.resolve(arg)) == 1 else fault("no definition " + arg)
    if kind == "file":
        if not (ROOT / arg).is_file(): return fault("no file " + arg)
        t = (ROOT / arg).read_text(); part = re.search(r"// USE:.*?\n(.*?)\n *// END", t, re.S)
        return f"```{ {'rs': 'rust', 'mjs': 'js'}.get(arg.split('.')[-1], '')}\n" + textwrap.dedent(part[1] if part else t.split("#[test]")[0]).strip("\n") + "\n```"
    return blocks.get(kind) or fault("no block " + kind)
for src in sorted((HERE / "docs").glob("*.in")):  # {{key}} is a value, [[name]] a Lean name, a line ((kind ..)) a block
    t = re.sub(r"\{\{(.*?)\}\}", lambda m: plain(values[m[1]] if "??" not in str(values.get(m[1], "??")) else fault("no value " + m[1])), src.read_text())
    t = re.sub(r"(?m)^\(\((.*)\)\)$", block, re.sub(r"\[\[(.*?)\]\]", name, t))
    if src.stem == "SOUNDNESS": [fault(f"no row for {c['name']}") for c in repo.CLAIMS.values() if f"[`{c['name']}`]" not in t]
    out = ROOT / ("" if src.stem in ("README", "SOUNDNESS") else "writeup") / (src.stem + ".md")
    if sys.argv[1:] == ["docs"]: out.write_text(t)
    elif not out.exists() or out.read_text() != t: failed.append(f"{out.relative_to(ROOT)} is stale: writeup/gen.py docs")
(gen / "failed.txt").write_text("".join(x + "\n" for x in failed))
