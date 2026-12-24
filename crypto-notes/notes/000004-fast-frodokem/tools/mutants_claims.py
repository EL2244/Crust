"""The kind claims of tools/mutants.py: changes to the statements of the Lean claims.

    tools/mutants.py claims COUNT [--only REGEX]      after a build of lean/

COUNT is for each definition of Challenge.lean and of the regions, calls, statements, contracts, stack
and Verus in Spec/. Two judges see each change. The files of Witness/ in PINS derive from the claims what a
caller needs, so they fail if a claim is weaker (instance). Where they pass, the proofs are run on the
changed statement (proof). The kind of a change to a statement of a routine ends
with its part: side (conditions before the call), args, reads, writes, pre, post or events.
"""
import os, re, shutil, subprocess
from mutants import NOTE, close, lean_imports, lean_sites, link_built

LEAN = NOTE / "lean"
SIBLINGS = [("dot", "mla"), ("_as_", "_sa_"), ("squeeze2", "squeeze3"), ("squeeze4", "squeeze3"), ("scalar_mc", "sha3_mc"),
            ("aesni", "vaes"), ("vl", "vnni"), ("wino", "vl"), ("avx2", "vl"), ("rows8", "rows4_vl"), ("avx512", "scalar")]
VARIANTS = [row.split() for row in ("Aesni Vaes VnniYmm Vnni Wino", "Avx2 VnniYmm", "Avx2 Vl Zmm", "Two Three Four")]
PINS = {"stack": "StackClaims Stack StackRuns", "contract": "ContractClaims VerusCalls VerusRuns",
        "verus": "ContractClaims VerusRuns VerusCalls Verus", "call": "Caller Call X86Leaks ContractClaims StackClaims",
        "x86": "X86Claims X86Instances", "arm": "ArmClaims", "basic": "Basic Caller Call Start Keccak ArmCalls X86Calls"}
NARROW = {"n": 640, "p": 0, "first": 0, "blocks": 1, "count": 4, "len": 128, "stride": 4096, "pc": 0, "sp": 65536, "ra": 0}
# Spec/Call.lean and Spec/Stack.lean: a text, the kind of change and what takes its place.
CALL = [("∀ s u,", "narrow", "∀ s, ∃ u,"), ("∀ n u t es,", "narrow", "∃ u, ∀ n t es,"),
        *(("s.rip = pc →", "narrow", f"s.rip = pc → {x} →") for x in
          ("pc = 0", "s.reg 0 = 0", "s.reg 17 = 0", "s.reg 20 = 0", "s.reg 32 = 0", "s.mem ra = 0", "u = (fun _ _ => 0)",
           "no_overlap (pc, mc.length) (ra, 1)")),
        ("(fun _ => True)", "narrow", "(· ra = 0)"),
        *(("es = evs", "leak", f"es.map (·.{x}) = evs.map (·.{x})") for x in ("rip", "addr", "size", "isStore", "leaks")),
        *(("es = evs", "leak", f"es.map ({{· with {x}}}) = evs.map ({{· with {x}}})")
          for x in ("rip := 0", "addr := 0", "size := 0", "isStore := false", "leaks := []")),
        ("l ≠ c.sp →", "add", "l ≠ c.sp → l < 32 →"), ("∀ r ∈ ws,", "add", "∀ r ∈ (sp, 8) :: ws,"),
        ("∀ r ∈ ws,", "add", "∀ r ∈ (pc, 1) :: ws,"), ("then wr else rd", "swap", "then rd else wr"),
        ("then wr else rd", "add", "then wr ++ rd else rd"), ("then wr else rd", "add", "then wr else wr ++ rd"),
        ("((sp, c.pop) :: rd) ws", "drop", "rd ws"), ("((sp, c.pop) :: rd) ws", "add", "((sp, c.pop) :: rd) ((sp, c.pop) :: ws)"),
        ("((sp, c.pop) :: rd) ws", "add", "((sp, 8) :: rd) ws"), ("((sp, c.pop) :: rd) ws", "add", "((pc, 1) :: (sp, c.pop) :: rd) ws"),
        ("(sp, c.pop) :: ro", "narrow", "(sp, c.pop) :: (0, 1) :: ro"), ("(sp, c.pop) :: ro", "drop", "ro"),
        ("(pc, mc.length) :: (sp", "drop", "(sp"), ("ws.Pairwise", "narrow", "(ro ++ ws).Pairwise"),
        *(("scratch l := [", "add", f"scratch l := l == {x} || [") for x in (3, 5, 12, 15, 20, 24, 31)),
        *(("scratch l := f", "add", f"scratch l := l == {x} || f") for x in (20, 36, 96, 152, 183, 279, 286, 287)),
        ("X86.fetch", "name", "A64.fetch"), ("A64.fetch", "name", "X86.fetch"), ("fetch watched", "leak", "fetch []"),
        *(("s.rip.toNat % c.align = 0 →", "narrow", f"s.rip.toNat % c.align = 0 → {x} →")
          for x in ("s.rip = 0", "k = 0", "s.reg c.sp = 65536", "s.reg 0 = 0")),
        *(("t.rip ≠ last →", "narrow", f"t.rip ≠ last → {x} →") for x in ("n = 0", "e.size ≠ 0", "v = (fun _ => 0)")),
        ("(es ++ [e])", "drop", "es"), ("(es ++ [e])", "drop", "[e]"), ("∀ m w", "narrow", "∃ m, ∀ w"),
        ("e.isStore = true →", "narrow", ""), ("ret <:+ mc", "drop", "True"), ("→ quiet fs", "drop", "→ True"),
        ("t.rip = last → t.reg c.sp = s.reg c.sp", "drop", "True"), ("w t = some", "name", "w t' = some"),
        ("w t = some", "name", "w s = some"), ("v t = some", "name", "v s = some")]


def items(text, at):
    """The places of the items of the list that opens at the index at."""
    while text[at] != "]":
        end = close(text, at + 1)
        end -= text[end - 1] == ","
        yield at + 1, end
        at = end


def shut(text, at):
    """The index after the bracket that closes the first one from the index at."""
    first = re.compile(r"[(\[]").search(text, at).start()
    return next(i + 1 for i in range(first, len(text)) if text[i] in ")]" and
                sum(text.count(c, first, i + 1) for c in "([") == sum(text.count(c, first, i + 1) for c in ")]"))


def definitions(raw):
    text = re.sub(r"/-.*?-/|--[^\n]*", lambda m: re.sub(r"[^\n]", " ", m[0]), raw, flags=re.S)
    for d in re.finditer(r"^(def|structure) (?:(?:X86|Arm|Seq|u8|u64)\.)?(\w+).*?(:=|where|\n  \|)(.*?)(?=^\S)", text, re.M | re.S):
        space = re.findall(r"^namespace (?:FrodoAsm\.)?(?:Spec\.)?(X86|Arm|Verus)$", text[:d.start()], re.M)
        yield text, d, ".".join(space[-1:] + [d[0].split()[1]])


def parts(text, d):
    """The places of the call in a statement and of what it is applied to, by name."""
    if not (m := re.compile(r"call_(correct|safe) convention mc pc sp ra").search(text, d.start(4), d.end(4))) or d[2] == "meets":
        return {}
    found, at = {"call": m.span()}, m.end()
    for name in ("args", "writes", "pre", "post") if m[1] == "correct" else ("args", "reads", "writes", "events"):
        at = re.compile(r"\S").search(text, at).start()
        end = shut(text, at) if text[at] in "([" else re.compile(r"\w+").match(text, at).end()
        found[name], at = (at, end), end
    if m := re.compile(r"args =\s+(?=\[)").search(text, d.start(4), d.end(4)):
        found["args"] = (m.end(), shut(text, m.end()))
    return found


def shorter(text, start):
    """The list that opens at start, less one item."""
    found = list(items(text, start))
    for p, q in found:
        yield (p, q, "drop", "") if len(found) == 1 else (p - 1, q, "drop", "") if p - 1 > start else (p, q + 1, "drop", "")


def more_sites(text, d):
    """Changes that tools/mutants.py does not make for other definitions."""
    at, body = d.start(4), d[4]
    find = lambda pattern: ((at + m.start(), at + m.end(), m) for m in re.finditer(pattern, body, re.M | re.S))
    groups, call = {}, parts(text, d)
    for names, kind in re.findall(r"\(([\w ]+) : ([^()]+|List \([^()]+\))\)", d[0]):
        groups.setdefault(kind, []).extend(names.split())
    words = groups.get("BitVec 64", [])
    for names in groups.values():  # a variable for the next of its type
        for v, other in zip(names, names[1:] + names[:1]):
            yield from ((a, b, "variable", other) for a, b, _ in find(rf"(?<![\w.]){v}\b(?![\w ]* :(?!:)|')") if v != other)
    for a, b, m in find(r"\w+_mc\b"):
        yield from ((a, b, "routine", m[0].replace(x, y)) for p in SIBLINGS for x, y in (p, p[::-1]) if x in m[0])
    for a, b, m in find(r"(?<= \.)[A-Z]\w+"):
        yield from ((a, b, "name", o) for row in VARIANTS if m[0] in row for o in row if o != m[0])
    yield from ((a, b, "drop", "(fun _ => True)") for a, b, _ in find(r"high_zero"))
    yield from ((a, b, "add", "high_zero") for a, b, _ in find(r"\(fun _ => True\)|fun _ => True") if "_mc" in body)
    yield from ((a, b, "name", "aes_%s_product" % {"as": "sa", "sa": "as"}[m[1]]) for a, b, m in find(r"aes_(as|sa)_product"))
    yield from ((a, b, "name", m[1]) for a, b, m in find(r"keccak_f (\w+)"))
    yield from ((a, b, op, new) for old, op, new in CALL for a, b, _ in find(re.escape(old)) if "Verus" not in text)
    if d[2] == "watched":
        yield from ((a, b, "leak", new) for a, b, _, new in shorter(text, text.index("[", at)))
    if call:
        start = call["call"][0]
        yield from ((start, start, "narrow", f"{v} = {k} → ") for v, k in NARROW.items() if v in groups.get("Nat", []) + words)
        yield from ((a + 4, b - 2, "drop", "True") for a, b, _ in find(r"^    (?!args|let)\w[^→]*? →$"))
        found = list(items(text, call["args"][0]))
        yield found[-1][0] - 1, found[-1][1], "drop", ""
        yield found[-1][1], found[-1][1], "narrow", ", 0#64"
        yield from ((p, s, "swap", f"{text[r:s]}, {text[p:q]}") for (p, q), (r, s) in zip(found, found[1:]))
        apart = re.compile(r"separate convention mc pc sp\s+").search(text, at).end()
        lists = [(apart, "narrow")] + [(call[x][0], "add") for x in ("reads", "writes") if x in call]
        for a, op in lists:
            b = shut(text, a) if text[a] in "([" else re.compile(r"\w+").match(text, a).end()
            has = text[a:b].replace("ro ++", "(tab, (rk, (rc,").replace("ws", "(out, (st,")
            yield from ((a, b, op, f"(({v}, 1) :: {text[a:b]})") for v in words
                        if v != "step" and not re.search(rf"\({v}[, ]", has) and (op == "add" or v == "ra"))
            yield from shorter(text, a) if text[a] == "[" else ()
        if "reads" in call:
            (a, b), (c, e) = call["reads"], call["writes"]
            yield a, e, "swap", f"{text[c:e]} {text[a:b]}"
            m = re.search(r"(∃ trace_of : .*?),(\s+∀ .*?\)),", body, re.S)
            yield at + m.start(), at + m.end(), "leak", f"{m[2]}, {m[1]},"
    elif d[2].startswith(("sa_tile_", "frame")):
        for a, _, _ in find(r"\[(?=\()"):
            yield from shorter(text, a)
    # The forms of Spec/Contracts.lean.
    for a, b, m in find(r"(?<= )ready c"):
        yield from ((a, a, "narrow", f"{v} = 0 → ") for v in ("pc", "sp", "ra", "frame"))
    for a, b, m in find(r"meets mc \w+ \[.*?\] \(.*?\)\s+(?=\[)"):
        names = re.search(r"\] ([\w ]+),", body)[1].split()
        yield from ((a, a, "narrow", f"{v}.len = 0 → " if f"{v}.ptr" in body else f"{v} = default → ") for v in names)
        found = list(items(text, b))
        yield found[-1][0] - 1, found[-1][1], "drop", ""
        yield from ((p, s, "swap", f"{text[r:s]}, {text[p:q]}") for (p, q), (r, s) in zip(found, found[1:]))
    for a, b, m in find(r"\(ws \+\+ c\.reads (.*?\)\)) ws"):
        yield a + 1, a + 1, "add", "(0, 2 ^ 64) :: "
        yield b - 2, b, "add", "(ws ++ c.reads)"
    yield from ((a, b, "add", "(c.writes ++ c.reads)") for a, b, _ in find(r"c\.writes"))
    yield from ((a, b, "add", "((sp, 8) :: ws)") for a, b, _ in find(r"(?<=args )ws\b") if "convention" in body)
    yield from ((a, b, "add", "(ws ++ fixed)") for a, b, _ in find(r"\bws(?=\.P|,)") if "fixed" in body)
    yield from ((a, b, "drop", "True") for a, b, _ in find(r"c\.ensures mem mem'"))
    yield from ((a, b, "name", o) for a, b, m in find(r"mem mem'") for o in ("mem mem", "mem' mem'"))
    yield from ((a, b, "add", f"{m[0]} ∧ False") for a, b, m in find(r"c\.requires mem"))
    yield from ((a, b, "name", {"∃": "∀", "∀": "∃"}[m[0]]) for a, b, m in find(r"[∃∀](?= (evs|[ewrt])\b)"))
    for a, b, m in find(r"(?<=if )[^\n]*?(?= then)") if "namespace FrodoAsm.Verus" in text else ():
        both = m[0].split(" ∧ ")
        yield from ((a, b, "drop", " ∧ ".join(both[:i] + ["True"] + both[i + 1:])) for i in range(len(both)))
        yield a, b, "add", "False"


def sites(raw, arch):
    old = list(lean_sites(raw, arch))
    for text, d, name in definitions(raw):
        call = parts(text, d)
        found = [(a, b, op.partition("@")[0], new) for a, b, op, new in old if d.start(4) <= a < d.end(4)
                 and (not new.isalpha() or new in ("True", "true", "false", "Mla", "Dot"))]
        for a, b, op, new in found + list(more_sites(text, d)):
            part = next((x for x, (p, q) in call.items() if p <= a < q and x != "call"), "side")
            op = "drop" if op in ("conjunct", "field") else op
            if raw[a:b].split() != new.split() and d[2] != "Convention":
                yield a, b, f"{op}/{part}@{name}", new


def prepare(folder):
    (folder / "lean/Spec").mkdir(parents=True)
    link_built(folder / "lib")


def judge(folder, name):
    text, old = (folder / name).read_text(), (NOTE / name).read_text()
    at = next((i for i, (a, b) in enumerate(zip(text, old)) if a != b), 0)
    d, full = [(d, full) for _, d, full in definitions(old) if d.start() <= at][-1]
    changed, seen, built = name[5:-5].replace("/", "."), {}, []
    path = lambda module: LEAN / (module.replace(".", "/") + ".lean")

    def check(source, module=None):
        """The first error in the text source, which is compiled as module if one is given."""
        (folder / "Now.lean").write_text(source)
        command = ["timeout", "600", "lean", "-DautoImplicit=false", "-DmaxErrors=1", "-j2", "-M6000", folder / "Now.lean"]
        if module:
            file = module.replace(".", "/")
            (folder / "src" / file).parent.mkdir(parents=True, exist_ok=True)
            shutil.move(folder / "Now.lean", folder / "src" / f"{file}.lean")
            (folder / "lib" / f"{file}.olean").unlink(missing_ok=True)
            built.append(file)
            command[-1:] = ["-R", folder / "src", "-o", folder / "lib" / f"{file}.olean", folder / "src" / f"{file}.lean"]
        done = subprocess.run(command, cwd=LEAN, env=os.environ | {"LEAN_PATH": str(folder / "lib")},
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if m := re.search(r":(\d+):\d+: error[^:]*: (.*?)(?=^\S+:\d+:\d+: |\Z)", done.stdout, re.M | re.S):
            line = source.split("\n")[int(m[1]) - 1].strip()
            return f"{line[:60]} | {' '.join(m[2].split())[:200]}"
        return f"exit {done.returncode}" if done.returncode else ""

    modules = [str(p.relative_to(LEAN))[:-5].replace("/", ".") for p in LEAN.rglob("*.lean")
               if p.parts[len(LEAN.parts)] in ("Spec", "Gen", "Proof", "Witness", "Challenge.lean", "Solution.lean")]
    above = sorted((m for m in modules if changed in lean_imports(LEAN, m, seen)), key=lambda m: (len(seen[m]), m))
    reach = {d[2]}
    found = [x for m in [changed, *above] if m[:2] != "Wi" for x in
             re.findall(r"^(?:private )?(?:def|structure|abbrev) (\w+)(.*?)(?=^\S)", path(m).read_text(), re.M | re.S)]
    while more := {x for x, body in found if x not in reach and reach & set(re.findall(r"\w+", body))}:
        reach |= more
    names = lambda source: reach & set(re.findall(r"\w+", source))
    try:
        proof = check(text, changed)  # a lemma of the file may fail
        if proof and check(text.replace("\nnamespace", "\nset_option debug.proofAsSorry true\nnamespace", 1), changed) or any(check(path(m).read_text(), m) for m in above if m[:2] in ("Sp", "Ge", "Ch")):
            return "invalid", ""
        only = lambda source, kind: "\n\n".join(b for b in source.split("\n\n") if not re.match(kind, b) or names(b))
        topic = re.search("stack|contract|verus|spec.call|basic|x86|arm", f"{changed} {full.partition('_')[2]} {full}".lower())[0]
        pins = (path(w).read_text() for w in ("Witness." + w for w in PINS[topic.removeprefix("spec.")].split()) if w in above)
        kind = "theorem of_" if topic in ("x86", "arm") else r"theorem \S+_SUBROUTINE_"
        instance = next(filter(None, (check(only(p, kind)) for p in pins)), "")
        if proof or instance:
            pass
        elif changed == "Challenge":
            proof = check(only(path("Solution").read_text(), "theorem"))
        else:
            again = set()
            other = {"X86.": ".Arm.", "Arm.": ".X86."}.get(full[:4], "?")
            rows = lambda m: ".Routines." in m and "Bridge" in m  # slow, so last, and only if the check has changed
            for m in sorted((m for m in above if m[:2] in ("Pr", "So") and other not in m), key=rows):
                if reach & {"arch", "passes"} if rows(m) else names(path(m).read_text()) or again & seen[m]:
                    again.add(m)
                    if error := check(path(m).read_text(), m):
                        proof = f"{m}: {error}"
                        break
        return "instance" if instance else "proof" if proof else "survived", instance or proof
    finally:
        for file in built:
            (folder / "lib" / f"{file}.olean").unlink(missing_ok=True)
            (folder / "lib" / f"{file}.olean").symlink_to(LEAN / f".lake/build/lib/lean/{file}.olean")


SPECS = {"claims": (["lean/Challenge.lean", *(f"lean/Spec/{f}.lean" for f in
                                              "Basic Call ArmStatements X86Statements Contracts Stack Verus".split())],
                    sites, prepare, judge)}
