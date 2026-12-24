"""KIND clauses of tools/mutants.py: changes to the requires and ensures clauses in Verus.

COUNT is for the requires, and for the ensures, of each function. A clause or a part of one is dropped
(drop, part), an equivalence loses a direction (half), the requires become false (never), or an operator,
a number or a name changes. A contract of frodo/kernel.rs changes in its twin of frodo/portable.rs too.
Verus reads the modules that name the function, and the verdict says what it refuses first: body (the
proof of the function, or of its twin), caller (a function of the crate that calls it), client
(tools/verus-client.rs), range (tools/verus_ranges.py) or model (the body that tools/verus_draws.py
proves against the contract of draw). It is limit where Z3 only ran out of resources. Run tools/verus.sh first.
"""
import json, os, re, shutil, sys

from mutants import NOTE, SPEC_NAMES, pairs, plain, run, rust_sites

NAMES = pairs("""
old~final Ok~Err Some~None spec_ek_len~spec_ct_len spec_dk_len→spec_ek_len spec_seed_len~spec_ss_len
spec_is_loadable~spec_is_seed_form spec_decaps→spec_rejection spec_rejection→spec_decaps forall~exists filled→drawn
holds_operand→is_sa_tile rate_in~rate_out blocks~stride first~count n~count seed~c sk~c pk~sk a~b u~salt coins→pk
out~scratch out~table out~stream
""")
HEAD = re.compile(r", verus_spec\(|^( *)(?:pub(?:\(\w+\))? )?(?:proof )?fn (\w+)[^{]*?\n\1    (?=requires|ensures)", re.M)
KNOWN = []  # the modules that Verus reads
FLAT = str.maketrans("([{)]}", "((()))")


def level(text, a, b, pattern):
    """The matches of pattern between a and b, outside brackets and outside the binders of a quantifier."""
    depth, at = 0, a
    while at < b:
        if m := re.compile(r"(forall|exists)\|[^|]*\||#\[[^\]]*\]").match(text, at):
            at = m.end()
        elif depth == 0 and (m := re.compile(pattern).match(text, at, b)):
            yield m
            at = m.end()
        else:
            depth += {"(": 1, ")": -1}.get(text[at].translate(FLAT), 0)
            at += 1


def split(text, a, b, pattern):
    """The spans between the matches, without white space at their ends."""
    cuts = [a, *(x for m in level(text, a, b, pattern) for x in m.span()), b]
    for i, j in zip(cuts[::2], cuts[1::2]):
        part = text[i:j]
        if part.strip():
            yield i + len(part) - len(part.lstrip()), j - len(part) + len(part.rstrip())


def contracts(text):
    """Name, start and end of the text that holds the clauses of each function."""
    for m in HEAD.finditer(text):
        if m[2]:
            name, end = m[2], re.compile(rf"^{m[1]}\{{", re.M).search(text, m.end()).start()
        else:
            end = next(level(text, m.end(), len(text), r"\)")).start()
            name = re.compile(r"\b(?:fn|static|const(?! fn)) (\w+)").search(text, end)[1]
        owner = re.findall(r"^impl (?:\S+ for )?(\w+)|^\}", text[:m.start()], re.M)[-1:]
        if name != "three_draws" and re.search(r"\b(requires|ensures)\b", text[m.end():end]):
            yield "::".join(filter(None, [*owner, name])), m.end(), end


def parts(text, a, b, whole=True):
    """Each part of the formula between a and b, with what takes its place."""
    keep = lambda i, j, value: f"({text[i:j]} {'||' if value == 'true' else '&&'} {value})" if "#[trigger]" in text[i:j] \
        and not re.match(r"\(?(forall|exists)", text[i:j]) else value
    if not whole:
        yield a, b, "part", keep(a, b, "true")
    if m := re.compile(r"(forall|exists)\|[^|]*\|\s*").match(text, a):
        yield from parts(text, m.end(), b)
        return
    if text[a] in "({" and next(level(text, a + 1, b, r"[)}]")).end() == b:
        inner = list(split(text, a + 1, b - 1, ";"))[-1]
        yield from parts(text, *inner)
        return
    for sign in (r"&&&", r"\|\|\|", r"==>", r"\|\|", r"&&"):
        found = list(split(text, a, b, rf"(?<![&|=]){sign}(?![&|])"))
        if len(found) > 1 or sign in ("&&&", r"\|\|\|") and re.compile(sign).match(text, a):
            if sign == "==>":
                found = [found[0], (found[1][0], b)]
            for i, j in found:
                if "|" in sign:
                    yield i, j, "part", keep(i, j, "false")
                if " matches " not in text[i:j] or sign == "&&&" or "==>" in text[i:j]:
                    yield from parts(text, i, j, False)
            return
    if re.compile(r"r is \w+ == ").match(text, a):
        m = next(level(text, a, b, " == "))
        yield m.start(), m.end(), "half", " ==> "
        yield m.start(), m.end(), "half", " <== "
    elif len(chain := list(level(text, a, b, " <=? "))) == 2:
        yield a, chain[0].end(), "part", ""
        yield chain[1].start(), b, "part", ""


def sites(raw, arch):
    text, found = plain(raw), set()
    for name, a, b in contracts(text):
        heads = list(level(text, a, b, r"(?<![\w.])(requires|ensures|decreases)\b"))
        if name.isupper() or name.endswith(("::clone", "::as_ref")):
            pass  # these take no requires
        elif heads[0][1] == "ensures":
            found.add((heads[0].start(), heads[0].start(), f"never@requires {name}", "requires false, "))
        else:
            found.add((heads[0].end(), heads[0].end(), f"never@requires {name}", " false,"))
        for head, end in zip(heads, [h.start() for h in heads[1:]] + [b]):
            here = []
            for i, j in split(text, head.end(), end, ","):
                here += [(i, j, "drop", "true"), *parts(text, i, j)]
            body, at = ";" + text[head.end():end], head.end() - 1
            more = [s for s in rust_sites(body, arch) if s[2] in ("operator", "number")]
            more += [(m.start(), m.end(), "name", o) for m in re.finditer(r"(?<![|\w])\w+\b(?!:)", body)
                     for o in NAMES[m[0]] + SPEC_NAMES[m[0]] if re.search(rf"\b{o}\b", text[a:b + 400]) or len(o) > 6]
            more += [(m.start(), m.end(), "number", "10"[int(m[0])]) for m in re.finditer(r"(?<=\)\.)[01]\b", body)]
            here += [(at + i, at + j, op, new) for i, j, op, new in more]
            found |= {(i, j, f"{op}@{head[1]} {name}", new + "\n" * raw.count("\n", i, j))
                      for i, j, op, new in here if head[1] != "decreases" and raw[i:j] != new}
    return found


def prepare(folder):
    shutil.copytree(NOTE / "code", folder / "code", ignore=shutil.ignore_patterns("target"))
    shutil.copytree(NOTE / "tools", folder / "tools", ignore=shutil.ignore_patterns("raw", "target", "out"))


def first_error(out):
    """The kind and the places of the first error that is not a lack of resources, if there is one."""
    errors = [e for line in out.splitlines() if line.startswith("{") and (e := json.loads(line)).get("level") == "error" and e["spans"]]
    errors.sort(key=lambda e: "rlimit" in e["message"])
    return errors[0] if errors else None


def judge(folder, name):
    old, new, src = (NOTE / name).read_text(), (folder / name).read_text(), folder / "code/src"
    at = next(i for i, (x, y) in enumerate(zip(old, new)) if x != y)
    function, a, b = next(c for c in contracts(plain(old)) if c[1] <= at <= c[2])
    short, twin = function.split("::")[-1], src / "frodo/portable.rs"
    kept = twin.read_text()
    verus = [os.path.join(os.environ.get("VERUS_BIN", ""), "verus"), "--crate-type=lib", "--edition=2024", "--num-threads=1",
             "--error-format=json", "--multiple-errors=0", "--no-auto-recommends-check"]
    deps = NOTE / "code/target/verus/debug/deps"
    crate = verus + ["--crate-name=fastfrodo", "-Ctarget-cpu=x86-64-v3", "--rlimit=40", "src/lib.rs",
                     f"--extern=zeroize={next(deps.glob('libzeroize-*.rlib'))}"]
    try:
        if name.endswith("frodo/kernel.rs"):
            i, j = next(c[1:] for c in contracts(plain(kept)) if c[0] == function)
            text = new[a:b + len(new) - len(old)].replace("form@", "form").replace("layout@", "layout")
            twin.write_text(kept[:i] + text + kept[j:])
        if run(crate + ["--no-verify", "--compile", "--export=fastfrodo.vir"], folder / "code", None)[0]:
            return "invalid", ""
        known = KNOWN or KNOWN.extend(re.findall(r"- ([\w:]+)", run(crate + ["--verify-only-module=?"], NOTE / "code", None)[1])) or KNOWN
        modules = {str(p.relative_to(src))[:-3].removesuffix("/mod").replace("/", "::") for p in src.rglob("*.rs")
                   if re.search(rf"\b{short}\b", p.read_text())}
        code, out = run(crate + [f"--verify-only-module={m}" for m in known if m in modules], folder / "code", 900)
        error, verdict = first_error(out), "caller"
        if not code:
            code, out = run(verus + ["--crate-name=client", f"-Ldependency={deps}", "--extern=fastfrodo=libfastfrodo.rlib",
                                     "--import=fastfrodo=fastfrodo.vir", "../tools/verus-client.rs"], folder / "code", 900)
            error, verdict = first_error(out), "client"
        ranges = ""
        if name.endswith("frodo/kernel.rs"):
            wrong, said = run(["env", f"CARGO_TARGET_DIR={deps.parents[1]}", sys.executable, "tools/verus_ranges.py"], folder, 900)
            ranges = said.strip().splitlines()[0] if wrong else ""
        if not code and function == "draw":
            said = run([sys.executable, "../tools/verus_draws.py", *(a for a in crate if "json" not in a)], folder / "code", 1800)[1]
            if "FAILED: a model of draw" in said:
                return "model", "tools/verus_draws.py"
        if not code:
            return ("range", ranges) if ranges else ("survived", "")
        if not error or "verification results" not in out:
            return "invalid", error["message"][:60] if error else ""
        if "rlimit" in error["message"]:
            return "limit", error["spans"][0]["file_name"]
        # The function that Verus was proving holds the span that is not a clause of a callee.
        span = next((s for s in error["spans"] if "failed pre" not in (s["label"] or "") and s["file_name"].endswith(".rs")
                     and (folder / "code" / s["file_name"]).exists() and "failed this post" not in (s["label"] or "")), error["spans"][0])
        lines = (folder / "code" / span["file_name"]).read_text().splitlines()[:span["line_end"]]
        inside = re.findall(r"\b(?:fn|static) (\w+)", "\n".join(lines))[-1]
        before = len(re.findall(rf"\b(?:fn|static) {short}\b", "\n".join(lines))) - 1  # other functions of this name
        own = span["file_name"] == name[5:] and before <= len(re.findall(rf"\b(?:fn|static) {short}\b", old[:b]))
        if verdict == "caller" and inside == short and (own or span["file_name"] == "src/frodo/portable.rs"):
            verdict = "body"
        return verdict, f"{span['file_name'].removeprefix('src/').removeprefix('../tools/')} {inside}: {error['message'][:40]}" + "; range" * bool(ranges)
    finally:
        twin.write_text(kept)


FILES = "frodo/kernel sha3/mod frodo/mod frodo/ephemeral frodo/draws frodo/math/correct"
SPECS = {"clauses": ([f"code/src/{f}.rs" for f in FILES.split()], sites, prepare, judge)}
