#!/usr/bin/env python3
"""Small changes, one at a time, against the proofs: what the shared tools/mutate and tools/lean do not judge.

    tools/mutants.py KIND COUNT [--seed N] [--jobs N] [--only REGEX] [--target TRIPLE] [--again LOG] [--after LOG]

COUNT mutants are drawn among those where REGEX matches the path and the kind of change; --again takes the
survivors of a log, and --after leaves out what a log has judged. One line for each mutant: verdict, place,
kind of change, what refused it, and the change. results/mutants has the results.

KIND verus changes a definition of the Verus specification, and COUNT is for each definition. Known answers
judge first (tools/spec). The verdict is killed, proof (only a proof fails), survived or invalid (does not
compile). Run tools/verus.sh first. The files tools/mutants_*.py add kinds, which their heads describe.
"""
import argparse, collections, importlib, os, pathlib, platform, queue, random, re, shutil, signal
import subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

NOTE = pathlib.Path(__file__).resolve().parent.parent
sys.path.append(str(NOTE / "lean/tools"))
from common import anchor, shared  # noqa: E402


def pairs(text):
    table = collections.defaultdict(list)
    for a, sign, b in re.findall(r"(\S+?)(~|→)(\S+)", text):
        table[a].append(b)
        if sign == "~":
            table[b].append(a)
    return table


OPCODES = pairs("""
vaesenc~vaesenclast xor→or vpxor→vpor vpxorq→vporq vpor→vpand vpor→vpxor vpandn~vpand and→or add~sub addq→subq
subl→addl vpaddw~vpsubw vpaddw→vpaddd vpaddw→vpaddsw vpsubw→vpsubd vpdpwssd→vpdpwssds vpdpwssd→vpdpbusd
vpmullw→vpmulhw vpmaddwd→vpmullw vpbroadcastd~vpbroadcastq vpbroadcastd~vpbroadcastw vprolq→vprorq vprolq→vpsllq
vprolvq→vprorvq vpunpcklwd~vpunpckhwd vpunpckldq~vpunpckhdq vpunpcklqdq~vpunpckhqdq vpunpcklwd~vpunpckldq shl~shr
shr~sar vpsrlq~vpsllq vpslld~vpsrld vpsrld→vpsrad vpsrlw~vpsraw vpsllw→vpsrlw vpcmpgtw→vpcmpeqw vpcmpgtw→vpcmpgtd
vpmovdw→vpmovsdw vpermi2w→vpermt2w vmovq→vmovd cmp→test jne~je vbroadcasti32x4→vpbroadcastq
vbroadcasti128→vpbroadcastq vshufi64x2→valignq
eor→orr bic→and bic→orn and→orr aese→aesd aesmc→aesimc ror→lsr sdot→udot mla→mls shl→ushr sri~sli sri→ushr
trn1~trn2 uzp1~uzp2 trn1→zip1 uzp1→zip1 bcax~eor3 cmhi→cmhs cmhi→cmgt subs→sub subs→adds b.ne~b.eq cbz~cbnz lsl→lsr
b.le→b.lt ble→blt
""")
# The two sources of these can change places.
COMMUTE = set("vpxor vpxorq vpor vpand vpaddw vpmullw vpmaddwd vpdpwssd xor eor and add mla sdot eor3".split())
WIDTH = {"%z": 64, "%y": 32, "%x": 16, "q": 16, "v": 16, "w": 4}
RINGS = ["rax rcx rdx rbx rsi rdi rbp".split(), "eax ecx edx ebx esi edi ebp".split()]


def next_register(name):
    for ring in RINGS:
        if name in ring:
            return ring[(ring.index(name) + 1) % len(ring)]
    m = re.fullmatch(r"([a-z]+)(\d+)(d?)", name)
    return m and f"{m[1]}{int(m[2]) ^ 1}{m[3]}"


def asm_sites(text, arch):
    at = 0
    for line in text.splitlines(keepends=True):
        start, at = at, at + len(line)
        m = re.fullmatch(r"(\s+)([a-z][a-z0-9.]*)[ \t]*([^\n]*?)\s*(//.*)?\n?", line)
        if not m or m[2] in ("endbr64", "nop"):
            continue
        op, base = m[2], start + m.start(3)
        yield start, start + m.end(3), "delete", ""
        for other in OPCODES[op]:
            yield start + m.start(2), start + m.end(2), "opcode", other
        parts = re.findall(r"(?:\([^)]*\)|\[[^\]]*\]|\{[^}]*\}|[^,])+", m[3])
        sources = [i for i, p in enumerate(parts) if re.fullmatch(r"\s*%?[a-z]+\d*d?(\.\w+)?", p)]
        sources = sources[-3:-1] if arch == "x86_64" and len(parts) > 2 else sources[-2:]
        if len(sources) == 2 and not (op in COMMUTE and len(parts) > 2):
            i, j = sources
            swapped = [p.strip() for p in parts]
            swapped[i], swapped[j] = swapped[j], swapped[i]
            if swapped[i] != swapped[j]:
                yield base, start + m.end(3), "swap", ", ".join(swapped)
        for r in re.finditer(r"(?<![\w.])(?:%|(?=[xwvqd]\d))([a-z]+\d*d?)\b", m[3]):
            if other := next_register(r[1]):
                yield base + r.start(1), base + r.end(1), "register", other
        width = next((w for p, w in WIDTH.items() if re.search(rf"(^|[ {{]){p}", m[3])), 8)
        memory = op[:2] in ("ld", "st")
        for n in re.finditer(r"(?<![\w.])([$#\[]?)(-?(?:0x[0-9a-f]+|\d+))\b(\(?)", m[3]):
            step = width if n[3] or (memory and n[1] == "#") else 255 if op == "movi" else 1
            for value in (int(n[2], 0) + step, int(n[2], 0) - step):
                yield base + n.start(2), base + n.end(2), "number", str(value)


def close(text, at):
    """The end of the item, statement or bracket that begins at the index at."""
    depth = 0
    for i in range(at, len(text)):
        depth += (text[i] in "([{") - (text[i] in ")]}")
        if depth < 0:
            return i
        if depth == 0 and (text[i] in ";," or text[i] == "}" and not re.match(r"\s*([;.?,)]|else)", text[i + 1:i + 40])):
            return i + 1
    return len(text)


def plain(text):
    """The text with blanks for comments and for the contents of strings."""
    blank = lambda s: re.sub(r"[^\n]", " ", s)
    return re.sub(r"""//[^\n]*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])'""",
                  lambda m: blank(m[0]) if m[0][0] != '"' else '"' + blank(m[0][1:-1]) + '"', text, flags=re.S)


def rust_text(raw, arch):
    """The same, with blanks for attributes, proofs and what a build for arch leaves out."""
    text = plain(raw)
    other = "aarch64" if arch == "x86_64" else "x86_64"
    absent = rf'#\[cfg\((all\()?(test|kani|target_arch = "\w+", kani|verus_|fastfrodo_bench|any\(kani|target_arch = "{other}"|not\(target_arch = "{arch}")'
    ghost = r"\b(proof|proof_decl|proof_with|verus|debug_assert\w*)!|\bconst _:|^\s*(pub(\(\w+\))? )?use "
    at = 0
    while m := re.compile(rf"#!?\[|{ghost}", re.M).search(text, at):
        end = close(text, m.start())
        if m[0][0] == "#":
            depth, end = 0, m.end() - 1
            while depth or end < m.end():
                depth, end = depth + (text[end] == "[") - (text[end] == "]"), end + 1
            if re.match(absent, raw[m.start():]):
                head = re.compile(r"[^{;]*\bfn [^{;]*").match(text, end)
                end = close(text, head.end() if head and "}" not in head[0] else end)
        text = text[:m.start()] + re.sub(r"[^\n]", " ", text[m.start():end]) + text[end:]
        at = m.end()
    return text


OPERATORS = pairs("""
<~<= >~>= <→> ==~!= +~- *→+ /→* %→/ &~| ^→| <<~>> &&~|| +=~-= |=→&= ^=→|= &=→|= wrapping_add~wrapping_sub
wrapping_mul→wrapping_add min~max true~false rotate_left~rotate_right is_ok~is_err is_some~is_none all~any
to_le_bytes→to_be_bytes from_le_bytes→from_be_bytes begin_dit→begin
""")


def rust_sites(raw, arch):
    text = rust_text(raw, arch)
    for m in re.finditer(r"(?<=\s)[-<>=!+*/%&|^]{1,2}(?=\s)|\b(true|false)\b|(?<=[.:])\w+(?=\()", text):
        for other in OPERATORS[m[0]]:
            yield m.start(), m.end(), "operator", other
    for m in re.finditer(r"(?<=[ (])!(?=[\w(])|(?<=\.\.)=", text):
        yield m.start(), m.end(), "operator", ""
    for m in re.finditer(r"(?<!\w)(?<![\w)\]]\.)(0x[0-9a-fA-F_]+|\d[\d_]*)(?=([ui](\d+|size))?\b)", text):
        value = int(m[1].rstrip("_"), 0)
        for other in {value + 1, max(value - 1, 0)} - {value}:
            yield m.start(1), m.end(1), "number", str(other)
    for m in re.finditer(r"\bif (?!let )([^{};]*[^{};\s]) \{", text):
        for other in ("true", "false"):
            yield m.start(1), m.end(1), "condition", other
    for m in re.finditer(r"^ +(?=let _|(?!let |pub |const |static |type |fn |unsafe fn |safe fn )[\w*(])", text, re.M):
        end = close(text, m.end())
        before = text[:m.start()].rstrip()[-1]
        if before in "{};" and text[end - 1] == ";":
            yield m.end(), end, "delete", "\n" * raw.count("\n", m.end(), end)
    for call in re.finditer(r"\basm!\(", text):
        for m in re.compile(r'"[^"]*",').finditer(text, call.end(), close(text, call.end() - 1)):
            yield m.start(), m.end(), "delete", '"",'


def files(kind, arch):
    other = "aarch64" if arch == "x86_64" else "x86_64"
    if kind in SPECS and callable(SPECS[kind][0]):
        return SPECS[kind][0](arch)
    if kind in SPECS:
        return [p for glob in SPECS[kind][0] for p in sorted(NOTE.glob(glob))]
    skip = rf"tests|testkit|spec|math|proofs|kani|bench|overrides|lib\.rs|floor|{other}|{'^$' if arch == 'x86_64' else 'avx'}"
    return [p for p in sorted(NOTE.glob("code/src/**/*.rs")) if not re.search(skip, str(p.relative_to(NOTE)))]


SPEC_NAMES = pairs("""
take~skip shake128~shake256 mat_add~mat_sub mat_mul→mat_add pack_bytes~bytes pack_bits~bits unsigned~signed
gen_aes~gen_shake s1~e1 e1~e2 b1~b2 c1~c2 big_c~big_c1 k1~s st~e n~n_hat i~j k~j before~after len_sec~len_se
len_salt→len_sec len_a→len_sec rows~cols RATE_128~RATE_256 sub_word~rot_word shift_rows~sub_bytes theta~chi rho~pi
seed_len→pk_len pk_len~sk_len ct_len→sk_len at_640~at_976 at_1344→at_976 log_q~b affine~gf_inv seed_form→shake
""")


def verus_sites(raw, arch):
    text, found = plain(raw), []
    for m in re.finditer(r"^( *)[\w() ]*\bspec fn (\w+).*?( \{$|^\1\{$)(.*?^\1\})", text, re.M | re.S):
        body = " " * m.start(3) + m[3] + m[4]
        sites = [s for s in rust_sites(body, arch) if s[2] != "delete"]
        sites += [(n.start(), n.end(), "name", o) for n in re.finditer(r"(?<![|\w])\w+\b(?!:)", body) for o in SPEC_NAMES[n[0]]]
        sites += [(n.start(), n.end(), "delete", "") for n in re.finditer(r" \+ \w+\b(?![(.\[])|&&& [^\n{]*$", body, re.M)]
        sites += [(n.start(), n.end(), "swap", f"{n[2]}, {n[1]}") for n in re.finditer(r"(?<=[( ])(?=([\w.]+), ([\w.]+)[,)])\1, \2", body)]
        sites += [(n.start(), n.end(), "number", "10"[int(n[0])]) for n in re.finditer(r"(?<=\)\.)[01]\b", body)]
        found += [(a, b, f"{op}@{m[2]}", new) for a, b, op, new in sites if raw[a:b] != new]
    return found


def verus_prepare(folder):
    shutil.copytree(NOTE / "code", folder / "code", ignore=shutil.ignore_patterns("target"))
    shutil.copytree(NOTE / "tools/spec", folder / "tools/spec")
    shutil.copytree(NOTE / "lean", folder / "lean", ignore=shutil.ignore_patterns(".lake", "Gen", "Proof", "Witness"))
    os.environ.setdefault("SPEC_SETS", "^F.*640-AES|^e.*640-SHAKE")


def verus_judge(folder, name):
    """The known answers first, then the proofs. tools/verus.sh has to have run once."""
    verus = [os.path.join(os.environ.get("VERUS_BIN", ""), "verus"), "--crate-type=lib", "--crate-name=fastfrodo",
             "--edition=2024", "-Ctarget-cpu=x86-64-v3", "--num-threads=1", "--rlimit=40", "src/lib.rs",
             f"--extern=zeroize={next(NOTE.glob('code/target/verus/debug/deps/libzeroize-*.rlib'))}"]
    if run(verus + ["--no-verify"], folder / "code", None)[0]:
        return "invalid", ""
    code, out = run([sys.executable, "-m", "unittest", "discover", "-fs", "tools/spec"], folder, 400)
    if code:
        return "killed", (re.findall(r"^(?:ERROR|FAIL): (\w+)", out, re.M) or ["timeout"])[0]
    child = subprocess.Popen(["timeout", "900"] + verus, cwd=folder / "code", stderr=subprocess.PIPE,
                             stdout=subprocess.DEVNULL, text=True, start_new_session=True)
    for line in child.stderr:
        if line.startswith("error"):
            place = child.stderr.readline().split()[-1:]
            os.killpg(child.pid, signal.SIGKILL)
            return "proof", "".join(place)
    return ("proof", "timeout") if child.wait() else ("survived", "")


LEAN_OPERATORS = pairs("""
+~- *→+ /→* %→/ <~≤ ≤→< =→≠ ≠→= ∧~∨ ^^^→||| |||→&&& &&&→||| <<<~>>> ~~~→ take~drop true~false op_rol~op_ror
i~j k~j k~n r~k r~c x~y a~b s~out before~after first~count rin~rout st~rc out~table tab~rk S~A ro~ws blocks~stride
L~k Mla~Dot SHIFTROWS→SUBBYTES is_as→is_sa_tile rho→pi theta_c→theta_d
""".replace("→ ", "→() "))


def lean_sites(raw, arch):
    text = re.sub(r"/-.*?-/|--[^\n]*", lambda m: re.sub(r"[^\n]", " ", m[0]), raw, flags=re.S)
    for d in re.finditer(r"^(def|structure) (\w+).*?(:=|where|\n  \|)(.*?)(?=^\S)", text, re.M | re.S):
        at, body, name = d.start(4), d[4], "@" + d[2]
        for m in re.finditer(r"(?<![\w.])[A-Za-z_]\w*\b(?! : )|(?<=\.)\w+|~~~|(?<= )[^\w\s(\[]+(?=\s)", body):
            for other in LEAN_OPERATORS[m[0]]:
                if len(other) > 2 or not other.isalpha() or re.search(rf"\b{other}\b", d[0]):
                    yield at + m.start(), at + m.end(), "operator" + name, other.strip("()")
        for m in re.finditer(r"(?<!\w)(?<!BitVec )(?<!ofNat )(?<![#.])(0x[0-9a-f]+|\d+)\b", body):
            for other in {int(m[0], 0) + 1, max(int(m[0], 0) - 1, 0)} - {int(m[0], 0)}:
                yield at + m.start(), at + m.end(), "number" + name, str(other)
        for m in re.finditer(r"^  \w+ : (.*)", body if d[1] == "structure" else "", re.M):
            yield at + m.start(1), at + m.end(1), "field" + name, "True"
        for m in re.finditer("∧", body):  # each side of a conjunction, in its turn replaced by True
            for step, opens, shuts in ((1, "([", ")]"), (-1, ")]", "([")):
                i, depth = m.start() + step, 0
                while 0 <= i < len(body) and (depth or body[i] not in "∧→," + shuts and body[i - 1:i + 1] != "=>"):
                    depth, i = depth + (body[i] in opens) - (body[i] in shuts), i + step
                if step == 1 and re.match(r"\s*[∀∃]", body[m.end():]):
                    i = close(body, m.end()) if depth else next(
                        (j for j in range(m.end(), len(body)) if body.count("(", m.end(), j + 1) < body.count(")", m.end(), j + 1)), len(body.rstrip()))
                a, b = (m.end(), i) if step == 1 else (i + 1, m.start())
                yield at + a, at + b, "conjunct" + name, " True " + "\n" * body.count("\n", a, b)


def lean_imports(folder, module, seen):
    path = folder / (module.replace(".", "/") + ".lean")
    if module not in seen and path.exists():
        below = re.findall(r"^import (\S+)", path.read_text(), re.M)
        seen[module] = set(below).union(*(lean_imports(folder, m, seen) for m in below))
    return seen.get(module, set())


def link_built(lib):
    """Links to the compiled files of lean/ and of the packages that it requires."""
    lib.mkdir()
    for built in [NOTE / "lean/.lake/build/lib/lean", *shared()]:
        subprocess.run(["cp", "-rs", f"{built}/.", lib], check=True)


# kind: (globs, or a function of the architecture, for files; sites, prepare(folder), judge(folder, file) giving the verdict and what gave it)
SPECS = {
    "verus": ([f"code/src/{f}.rs" for f in "aes/spec sha3/spec sha3/mod frodo/spec/* frodo/kernel frodo/mod frodo/ephemeral "
               "frodo/math/correct frodo/math/encrypt frodo/math/inverse".split()], verus_sites, verus_prepare, verus_judge),
}

KINDS = {kind: spec[1] for kind, spec in SPECS.items()}


def run(command, folder, limit):
    child = subprocess.Popen(command, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                             errors="replace", start_new_session=True)
    try:
        out = child.communicate(timeout=limit)[0]
        return child.returncode, out
    except subprocess.TimeoutExpired:
        return 1, "test timeout ... FAILED"
    finally:
        subprocess.run(["pkill", "-KILL", "-s", str(child.pid)])  # safe: as a rule nothing is left to end
        child.wait()
        child.stdout.close()


def judge(folder, target, limits):
    """The verdict of the crate's tests on a copy, and the test that gave it."""
    cargo = ["cargo", "test", "--locked", "--release", "--target", target]
    if run(cargo + ["--lib", "--no-run"], folder / "code", None)[0]:
        return "invalid", ""
    # The quick comparisons come first.
    for stage, limit in zip([["--lib", "--", "agree"], ["--tests", "--", "--skip", "linked_bytes"]], limits):
        code, out = run(cargo + stage, folder / "code", limit)
        if code:
            failed = re.findall(r"^test (\S+) .*\.\.\. FAILED", out, re.M) or re.findall(r"signal: \d+, (\w+)", out)
            return ("killed", failed[0]) if failed else ("invalid", "")
    return "survived", ""


def load():
    """Adds the kinds of tools/mutants_*.py."""
    sys.modules.setdefault("mutants", sys.modules[__name__])
    for path in sorted(NOTE.glob("tools/mutants_*.py")):
        more = importlib.import_module(path.stem).SPECS
        SPECS.update(more)
        KINDS.update({kind: spec[1] for kind, spec in more.items()})


def main():
    load()
    parser = argparse.ArgumentParser(usage=__doc__)
    parser.add_argument("kind", choices=KINDS)
    parser.add_argument("count", type=int)
    parser.add_argument("--seed", default="1")
    parser.add_argument("--jobs", type=int, default=len(os.sched_getaffinity(0)))
    parser.add_argument("--only", default="")
    parser.add_argument("--target", default=platform.machine() + "-unknown-linux-gnu")
    parser.add_argument("--again", type=pathlib.Path)
    parser.add_argument("--after", type=pathlib.Path)
    args = parser.parse_args()
    arch = args.target.split("-")[0]
    os.environ.update(CARGO_PROFILE_RELEASE_INCREMENTAL="true", CARGO_BUILD_JOBS="1", RUST_TEST_THREADS="1",
                      MUTANTS_TARGET=args.target)
    again = args.again and {(l.split("\t")[1].split(":")[0], l.split("\t")[4])
                            for l in args.again.read_text().splitlines() if l.startswith(("survived\t", "same\t", "proof\t"))}
    judged = {tuple(l.split("\t")[1::3]) for l in args.after.read_text().splitlines()} if args.after else ()

    def describe(name, text, a, b, new):
        first, last = text.rfind("\n", 0, a) + 1, text.find("\n", b)
        show = lambda s: " ".join(s.split())[:160]
        return f"{name}:{text.count(chr(10), 0, a) + 1}", f"{show(text[first:last])} => {show(text[first:a] + new + text[b:last])}"

    mutants = []
    for path in files(args.kind, arch):
        name, text = str(path.relative_to(NOTE)), path.read_text()
        sites = sorted({s for s in KINDS[args.kind](text, arch) if re.search(args.only, f"{name} {s[2]}")})
        if again:
            sites = [s for s in sites if (name, describe(name, text, s[0], s[1], s[3])[1]) in again]
        groups = collections.defaultdict(list)
        for site in sites:
            groups[site[2].partition("@")[2]].append(site)
        chosen = [s for group, found in groups.items()
                  for s in random.Random(args.seed + name + group).sample(found, min(args.count, len(found)))]
        mutants += [(name, text, *s) for s in chosen if describe(name, text, s[0], s[1], s[3]) not in judged]
        sites and print(f"# {name}: {len(chosen)} of {len(sites)}", flush=True)

    work, free = pathlib.Path(tempfile.mkdtemp(prefix="mutants")), queue.Queue()
    shutil.copy(NOTE / "rust-toolchain.toml", work)

    def prepare(i):
        folder = work / str(i)
        SPECS[args.kind][2](folder)
        free.put(folder)

    def one(mutant):
        name, text, a, b, op, new = mutant
        folder = free.get()
        (folder / name).write_text(text[:a] + new + text[b:])
        verdict, test = SPECS[args.kind][3](folder, name)
        (folder / name).write_text(text)
        free.put(folder)
        place, change = describe(name, text, a, b, new)
        print(verdict, place, op, test, change, sep="\t", flush=True)
        return op.partition("@")[0], verdict

    jobs = max(1, min(args.jobs, len(mutants)))
    with ThreadPoolExecutor(jobs) as pool:
        list(pool.map(prepare, range(jobs)))
        counts = collections.Counter(pool.map(one, mutants))
    shutil.rmtree(work)
    for (op, verdict), n in sorted(counts.items()):
        print(f"# {op} {verdict} {n}")


if __name__ == "__main__":
    main()
