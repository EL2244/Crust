#!/usr/bin/env python3
"""run.py [--check] [GROUP...]: tests the Aeneas library's models of Rust against rustc, and writes tools/models.tested.

A probe is a "pub fn" on one line of slices.rs or programs.rs, or made by ints.py. Charon and Aeneas translate it;
Lean runs it over the real library with a 64-bit and a 32-bit usize, and must return what rustc's code returns (native,
wasm32, and Miri for x86-64 and i686 on a sample), or both panic. A first argument of 8 bits takes all its values,
unless another is Near; in the 64-bit run over the real library, so does a second such argument beside it.
control_*: a model known to be wrong; it must build over the real library and differ from rustc there.
A probe that does not translate, or calls a function without a model, is left out. The probes also run over
tools/cosim/fast/Aeneas.lean where they build. tools/models.tested lists what the passing probes of all groups mention; --check fails if it is stale.
Argument types Ix, Sz, Sh and Near are integers chosen as an index, a small size, a shift, or near the first argument.
"""

import itertools
import os
import random
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE), str(ROOT / "tools/cosim/fast")]
sys.dont_write_bytecode = True
import ints
import rewrite

W, TC = ROOT / "target/models", Path(os.environ.get("SYLV_TC", Path.home() / ".cache/sylvanite")) / "bin"
HEAD = "use alloc::vec::Vec;\nuse core::cmp::Ordering;\npub type Ix = usize;\npub type Sz<T> = T;\npub type Sh<T> = T;\npub type Near<T> = T;\n"
EDGES = [0, 1, 2, 3, 7, 8, 9, 15, 16, 17] + [(s * 2**k + d) % 2**128 for k in (5, 6, 7, 8, 15, 16, 31, 32, 63, 64, 127) for d in (-1, 0, 1) for s in (1, -1)]
POOL = ThreadPoolExecutor(os.cpu_count())


def sh(*cmd, **kw):
    return subprocess.run(list(map(str, cmd)), capture_output=True, text=True, **kw)


def must(*cmd, **kw):
    r = sh(*cmd, **kw)
    if r.returncode:
        sys.exit(f"models: refused: {' '.join(map(str, cmd))[:200]}\n{(r.stdout[-200:] + r.stderr)[-4000:]}")
    return r.stdout


def split(s):
    """Splits at the commas outside brackets."""
    return [x.strip() for x in re.findall(r"(?:[^,<\[(]|<(?:[^<>]|<[^<>]*>)*>|\[(?:[^][]|\[[^][]*\])*\]|\([^)]*\))+", s)]


def value(t, r, first):
    """A random argument of type t, as the numbers that the harnesses read."""
    t = re.sub(r"^&(mut )?", "", t)
    if m := re.fullmatch(r"\[(\w+); (\d+)\]", t):
        mode = r.randrange(6)
        return [x for _ in range(int(m[2])) for x in word(r, mode)]
    if m := re.fullmatch(r"\[(\w+)\]|Vec<(\w+)>", t):
        n, mode = r.randrange(7), r.randrange(6)
        return [n] + [x for _ in range(n) for x in word(r, mode)]
    if m := re.fullmatch(r"\[(.*); (\d+)\]", t):
        return [x for _ in range(int(m[2])) for x in value(m[1], r, 0)]
    if t.startswith("["):
        n = r.randrange(7)
        return [n] + [x for _ in range(n) for x in value(t[1:-1], r, 0)]
    if t.startswith("("):
        return [x for u in split(t[1:-1]) for x in value(u, r, 0)]
    if t.startswith("Option"):
        return r.choice([[0], [1] + word(r, 5)])
    if t.startswith("Result"):
        return [r.randrange(2)] + word(r, 5)
    if t == "bool":
        return [r.randrange(2)]
    if t == "Ix":
        return [r.randrange(8) if r.randrange(8) else r.choice(EDGES)]
    if t.startswith("Sz"):
        return [r.randrange(10)]
    if t.startswith("Sh"):
        return [r.choice([r.randrange(9), r.randrange(66), r.randrange(131), r.choice(EDGES), r.choice(EDGES)])]
    if t.startswith("Near"):
        return [(first + r.randrange(-3, 13)) % 2**128]
    return word(r, 5)


def word(r, mode):
    k = r.randrange(1, 129)
    return [[r.getrandbits(128), r.choice(EDGES), r.randrange(20), r.getrandbits(k), -r.getrandbits(k) % 2**128,
             (r.choice(EDGES) + r.randrange(-9, 9)) % 2**128][mode if mode < 5 else r.choice([0, 1, 1, 1, 2, 3, 3, 4, 5])]]


def widths(t):
    return [32, 64] if "size" in t else [int(re.search(r"\d+", t)[0])]


def edges(t):
    if t.startswith("Sh"):
        return [0, 1, 2**32, 2**64, 2**128 - 1, 2**127] + [2**k + d for k in range(3, 9) for d in (-1, 0, 1)]
    return [0, 1, 2, 3, 2**128 - 1, 2**128 - 2] + [2**k + d for b in widths(t) for k in (b // 2, b - 1) for d in (-1, 0, 1)]


def inputs(k, name, types, size):
    """Lines for probe k. size: 2 all 8-bit values, 1 a sample, 0 a few."""
    r, out = random.Random(name), []
    byte = lambda t: re.fullmatch(r"(Sh<)?[ui]8>?", t)
    star = size and types and byte(types[0]) and not any(t.startswith("Near") for t in types)
    every = star and size == 2 and len(types) > 1 and byte(types[1])
    n = 1 if not types or star and len(types) == 1 else 256 if every else [4, 12, 40][size] if star else [4, 400, 1500][size]
    if "[u64; 16]" in "".join(types):
        n = min(n, 100)
    for i in range(n):
        args = []
        for t in types:
            same = [a for u, a in zip(types, args) if u.strip("&mut ") == t.strip("&mut ")]
            args.append(same[-1] if same and r.randrange(6) == 0 else value(t, r, args[0][0] if args and args[0] else 0))
        args = ([["*"]] if star else args[:1]) + ([[i]] if every else args[1:2]) + args[2:]
        out.append(" ".join(map(str, [k] + sum(args, []))))
    if size and not star and 0 < len(types) < 3 and all(re.fullmatch(r"(Sh<)?[ui](\d+|size)>?", t) for t in types):
        out += [" ".join(map(str, (k, *xs))) for xs in itertools.product(*map(edges, types))]
        # Products at the limit of the type.
        for b in widths(types[0]) * (len(types) - 1):
            for top in (2**b, 2**(b - 1), -2**(b - 1)) * 8:
                x = r.getrandbits(r.randrange(1, b)) + 1
                out += [f"{k} {x} {(top // x + d) % 2**128}" for d in (-1, 0, 1)]
    return out


def translate(group, source):
    """The items of Aeneas's output, without those that have a hole."""
    d = W / group
    d.mkdir(parents=True, exist_ok=True)
    (d / "lib.rs").write_text("#![no_std]\nextern crate alloc;\n" + source)
    must(TC / "charon", "rustc", "--preset=aeneas", "--sysroot", "default", "--dest-file", "p.llbc", "--", "--crate-type=lib",
         f"--crate-name=p_{group}", "--edition=2024", "-Zallow-features=", "-Awarnings", "lib.rs", cwd=d)
    (d / "P.lean").unlink(missing_ok=True)
    sh(TC / "aeneas", "p.llbc", "-dest", ".", "-backend", "lean", "-no-progress-bar", "-all-computable", cwd=d)
    head, _, body = (d / "P.lean").read_text().partition(f"namespace p_{group}\n")
    head = re.sub(r"set_option linter.*\n", "", head).replace("set_option", "attribute [-instance] optionCoe\nset_option linter.all false\nset_option", 1) + f"namespace p_{group}\n"
    items = re.split(r"\n\n(?=/-- |mutual)", "\n" + body.rpartition(f"end p_{group}")[0])[1:]
    return head, [c.strip() for c in items if not re.search(r"\bsorry\b|^(axiom|opaque) ", c, re.M)]


def build(group, head, items, lib, env):
    """Builds the items that Lean accepts as Probe.<group>; returns the names they define."""
    d = W / lib / "Probe"
    d.mkdir(parents=True, exist_ok=True)
    while True:
        text = head + "\n\n".join(items) + f"\nend p_{group}\n"
        (d / f"{group}.lean").write_text(text)
        r = sh("lean", "-DmaxErrors=100000", f"Probe/{group}.lean", "-o", f"Probe/{group}.olean", cwd=d.parent, env=env)
        if not r.returncode:
            return set(re.findall(r"^(?:nonrec )?def (?:_root_\.\w+\.)?(\w+)\s", text, re.M))
        lines, at, keep = set(map(int, re.findall(r"^Probe/\w+\.lean:(\d+):\d+: error", r.stdout, re.M))), head.count("\n") + 1, []
        for c in items:
            n = c.count("\n") + 2
            keep += [c] * (not lines & set(range(at, at + n)))
            at += n
        if len(keep) == len(items):
            sys.exit(f"models: refused: {lib}/{group}: {r.stdout[:2000]}{r.stderr[:2000]}")
        items = keep


def main():
    check, only = "--check" in sys.argv, [a for a in sys.argv[1:] if a != "--check"]
    src = {t: "\n".join(ints.probes(t)) for t in ints.U + ints.I}
    src |= {"slices": (HERE / "slices.rs").read_text() + "\n".join(ints.bools()), "programs": (HERE / "programs.rs").read_text()}
    if set(only) - src.keys():
        sys.exit(f"models: the groups are {' '.join(src)}")
    src = {g: HEAD + s for g, s in src.items() if g in only or not only}
    probes = [(g, n, [a.partition(": ")[2] for a in split(args)]) for g, s in src.items()
              for n, args in re.findall(r"^pub fn (\w+)\((.*?)\) (?:->|\{)", s, re.M)]
    # Rust: one crate with all probes.
    (W / "src").mkdir(parents=True, exist_ok=True)
    arms = ""
    for k, (g, n, ts) in enumerate(probes):
        own = lambda t: re.sub(r"^\[(?!.*; \d+\]$)(.*)\]$", r"Vec<\1>", re.sub(r"^&(mut )?", "", t))
        arms += (f"fn p{k}(i: &mut In, o: &mut Vec<u128>) {{ use m_{g}::*; " + "".join(f"let mut a{j} = <{own(t)} as Arg>::take(i); " for j, t in enumerate(ts))
                 + f"{n}(" + ", ".join(re.match(r"(&(mut )?)?", t)[0] + f"a{j}" for j, t in enumerate(ts)) + ").put(o); "
                 + "".join(f"a{j}.put(o); " for j, t in enumerate(ts) if t.startswith("&mut")) + "}\n")
    (W / "src/main.rs").write_text(
        f'#![cfg_attr(target_arch = "wasm32", no_std)]\n#![allow(warnings)]\nextern crate alloc;\n#[path = "{HERE}/harness.rs"]\nmod harness;\n'
        + "use alloc::vec::Vec;\nuse harness::*;\n" + "".join(f"mod m_{g} {{\n{s}\n}}\n" for g, s in src.items()) + arms
        + "static P: &[fn(&mut In, &mut Vec<u128>)] = &[" + ", ".join(f"p{k}" for k in range(len(probes))) + "];\n"
        + "pub fn run(k: usize, i: &mut In, o: &mut Vec<u128>) { P[k](i, o) }\n"
        + '#[cfg(not(target_arch = "wasm32"))]\nfn main() { harness::main() }\n')
    (W / "Cargo.toml").write_text('[package]\nname = "probes"\nedition = "2024"\n[workspace]\n')
    rustc = ["rustc", "--edition=2024", "-Coverflow-checks=on", "src/main.rs"]
    jobs = [POOL.submit(must, *rustc, *f, cwd=W) for f in (["-o", "o0"], ["-Copt-level=3", "-o", "o3"], [
        "--target=wasm32-unknown-unknown", "--crate-type=cdylib", "-Copt-level=3", "-Cpanic=abort", "-Clink-arg=--export=__stack_pointer", "-o", "p.wasm"])]
    # Lean: the real library, and the fast one at each width.
    (W / "nb32.c").write_text("extern void *l_System_Platform_numBits;\n"
                              "__attribute__((constructor)) static void f(void) { l_System_Platform_numBits = (void *)(32 << 1 | 1); }\n")
    must("cc", "-shared", "-fPIC", "nb32.c", "-o", "nb32.so", cwd=W)
    (W / "lean-toolchain").write_text((ROOT / "lean/lean-toolchain").read_text())
    path = must(ROOT / "tools/lk", "env", "printenv", "LEAN_PATH").strip()
    env = {lib: dict(os.environ, LEAN_PATH=f"{W / lib}:{path * (lib == 'real')}") for lib in ("real", "fast64", "fast32")}
    top, real, fast, both = re.split(r"-- real\n|-- fast\n|-- both\n", (HERE / "Harness.lean").read_text())
    for lib in env:
        (W / lib).mkdir(exist_ok=True)
        if lib != "real":
            (W / lib / "Aeneas.lean").write_text(rewrite.library(int(lib[4:])))
            must("lean", "Aeneas.lean", "-o", "Aeneas.olean", cwd=W / lib, env=env[lib])
        (W / lib / "Harness.lean").write_text(top + (real if lib == "real" else fast) + both)
        must("lean", "Harness.lean", "-o", "Harness.olean", cwd=W / lib, env=env[lib])
    made = dict(zip(src, POOL.map(translate, src, src.values())))
    tasks = [(g, lib) for lib in env for g in src]
    fit = lambda lib, t: t if lib == "real" else rewrite.rewrite(t)
    built = dict(zip(tasks, POOL.map(lambda t: build(t[0], fit(t[1], made[t[0]][0]), [fit(t[1], c) for c in made[t[0]][1]], t[1], env[t[1]]), tasks)))
    for g, lib in tasks:
        (W / lib / f"Main_{g}.lean").write_text(f"import Harness\nimport Probe.{g}\nset_option maxRecDepth 100000\ndef main := Harness.main ["
            + ", ".join(f"({k}, Harness.Run.run p_{g}.{n})" for k, (h, n, _) in enumerate(probes) if h == g and n in built[g, lib]) + "]\n")
    [j.result() for j in jobs]

    def run(cmd, lines, n=1, **kw):
        """Runs cmd on the lines, in n pieces; returns a function that gives the output lines."""
        jobs = [POOL.submit(must, *cmd, input="".join(l + "\n" for l in lines[j::n]), **kw) for j in range(n)]
        def result():
            out = [None] * len(lines)
            for j in range(n):
                got = jobs[j].result().split("\n")[:-1]
                if len(got) != len(lines[j::n]):
                    sys.exit(f"models: refused: {cmd[0]} answered {len(got)} of {len(lines[j::n])} inputs")
                out[j::n] = got
            return out
        return result

    lines = {s: [(k, l) for k, (g, n, ts) in enumerate(probes) if n in built[g, "real"] | built[g, "fast64"] for l in inputs(k, n, ts, s)] for s in (0, 1, 2)}
    text = lambda s: [l for _, l in lines[s]]
    native, wasm = [W / "o0"], ["node", HERE / "harness.js", W / "p.wasm"]
    miri = lambda t: ["cargo", "miri", "run", "-q", "--target", t + "-unknown-linux-gnu"]
    menv = dict(os.environ, MIRIFLAGS="-Zmiri-disable-isolation", MIRI_CWD=str(W))
    sh("rustup", "component", "add", "miri", "rust-src", cwd=W)
    for t in ("x86_64", "i686"):
        must(*miri(t), input="", cwd=W, env=menv)
    pairs = [(f"Miri {t}", 0, run(c, text(0)), run(miri(t), text(0), 2, cwd=W, env=menv)) for t, c in (("x86_64", native), ("i686", wasm))]
    rust = {(64, 2): run(native, text(2), 4), (64, 1): run(native, text(1)), (32, 1): run(wasm, text(1), 4)}
    pairs.append(("opt-level 3", 2, rust[64, 2], run([W / "o3"], text(2), 2)))
    bad = 0
    lean = []
    for lib, bits, s in (("real", 64, 2), ("real", 32, 1), ("fast64", 64, 1), ("fast32", 32, 1)):
        for g in src:
            rows = [i for i, (k, _) in enumerate(lines[s]) if probes[k][0] == g and probes[k][1] in built[g, lib]]
            cmd = ["lean", "--tstack=1000000"] + [f"--load-dynlib={W}/nb32.so"] * (lib == "real" and bits == 32) + ["--run", f"Main_{g}.lean"]
            lean.append((lib, bits, s, rows, run(cmd, [lines[s][i][1] for i in rows], 10 if s == 2 and g in ("u8", "i8") else 1, cwd=W / lib, env=env[lib])))
    for what, s, a, b in pairs:
        for (k, l), x, y in zip(lines[s], a(), b()):
            if x != y:
                bad += 1
                print(f"{probes[k][1]}: {what} DIFFERS from rustc on {l}: {y:.200}, not {x:.200}")
    rust = {k: v() for k, v in rust.items()}
    seen, count = {}, 0
    for lib, bits, s, rows, out in lean:
        for i, got in zip(rows, out()):
            k, l = lines[s][i]
            t = seen.setdefault((k, lib, bits), [0, None])
            for a, (x, y) in enumerate(zip(rust[bits, s][i].split(";")[:-1], got.split(";")[:-1], strict=True)):
                count += 1
                t[0] += y != "panic "
                if x != y and not t[1]:
                    t[1] = f"{l.replace('*', str(a))}: Lean {y:.200}, Rust {x:.200}"
    failed = set()
    for (k, lib, bits), (returned, diff) in seen.items():
        control = probes[k][1].startswith("control_")
        fault = ("does not differ" * (not diff) if lib == "real" else "") if control else f"DIFFERS on {diff}" if diff else "never returns" * (not returned)
        if fault:
            bad += 1
            print(f"{probes[k][1]} ({lib[:4]} library, {bits} bits): {fault}")
        if fault or control:
            failed.add(k)
    listed = {lib: must("lean", "--tstack=1000000", "--run", ROOT / "tools/Models.lean", "list", *(f"Probe.{g}" for g in src), "--",
                        *(f"p_{g}.{n}" for k, (g, n, _) in enumerate(probes) if n in built[g, lib] and k not in failed), cwd=W, env=env[lib]).split("\n")
              for lib in ("real", "fast64")}
    left = [n for g, n, _ in probes if n not in built[g, "real"]]
    for n in left:
        if n.startswith("control_"):
            bad += 1
            print(f"{n}: does not build")
    print("models: left out, no model, for some types at least:", *sorted({re.sub(r"[ui](\d+|size)", "T", n) for n in left}))
    print("models: fast library, reached by no probe:", *(l.split(".", 2)[2] for l in listed["fast64"] if l.startswith("unreached") and not re.search("term|_aux_|fmt", l)))
    print(f"models: {len(probes) - len(left)} probes, {count} runs in Lean")
    # Formatting is not modelled; models.allow lists it.
    tested = "".join(l + "\n" for l in sorted(set(listed["real"])) if l and not l.startswith(("unreached", "core.fmt", "Dyn")))
    if bad:
        sys.exit(f"models: refused: {bad} faults")
    if check and not only and tested != (ROOT / "tools/models.tested").read_text():
        sys.exit("models: refused: tools/models.tested is stale: run tools/models/run.py")
    if not check and not only:
        (ROOT / "tools/models.tested").write_text(tested)


main()
