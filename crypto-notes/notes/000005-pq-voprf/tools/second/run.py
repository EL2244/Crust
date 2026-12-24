#!/usr/bin/env python3
"""run.py [PATTERN]: translates the verified crates a second time (thir.rs, second.py) and has Lean prove, for each function
and constant of lean/Sylvanite/Gen, that whatever it returns the second translation returns. PATTERN selects modules.
run.py --mutate SEED [PATTERN]: changes each Rust body in one place before the second translation, as if Aeneas had
mistranslated it; the check must notice, except for a dropped call that only erases or marks a value,
or a swap of the two results that a fault check compares. Needs the rustc-dev component."""
import graphlib
import json
import os
import random
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from second import INT, item_name, translate, walk

HERE = Path(__file__).resolve().parent
ROOT = Path(os.environ.get("SYLV_ROOT", HERE.parent.parent)).resolve()
W, LEAN = ROOT / "target/second", ROOT / "lean"
HEAD = """{imports}open Aeneas Aeneas.Std Result ControlFlow sylvanite_core.Shipped
attribute [-instance] optionCoe
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.all false
noncomputable section

"""
# Not translations of Rust items: the classes for the permutation and the hash, and the instances that the library uses.
GLUE = {"Sylvanite.Gen.Shipped", "Sylvanite.Gen.T.Perm", "Sylvanite.Gen.T.Hasher"}
# Reductions and games: checked like the others, but no crate of the library may use them.
PROOF = (ROOT / "tools/proof-crates").read_text().split() if (ROOT / "tools/proof-crates").exists() else []
out = lambda *a, **k: subprocess.run(a, check=True, stdout=subprocess.PIPE, text=True, **k).stdout
camel = lambda s: "".join(w[:1].upper() + w[1:] for w in re.split(r"[^A-Za-z0-9]+", s))
source = lambda m: LEAN.joinpath(*m.split(".")).with_suffix(".lean")


def dump():
    """The THIR of each crate, which must be the same for a 64-bit debug build and a 32-bit release build."""
    if not (W / "thir").exists() or (W / "thir").stat().st_mtime < (HERE / "thir.rs").stat().st_mtime:
        W.mkdir(parents=True, exist_ok=True)
        out("rustc", "--edition=2024", "-O", "-Cprefer-dynamic", HERE / "thir.rs", "-o", W / "thir", cwd=ROOT)
    sysroot, done = out("rustc", "--print", "sysroot", cwd=ROOT).strip(), []
    for p in (ROOT / "code").glob("*/Cargo.toml"):
        if p.parent.name not in PROOF and re.search(rf"sylvanite-({'|'.join(PROOF)})(?![\w-])|/({'|'.join(PROOF)})\"", p.read_text()) and PROOF:
            sys.exit(f"second: refused: {p.parent.name} uses a crate of tools/proof-crates")
    for c in ["ct"] + (ROOT / "tools/verified-crates").read_text().split():
        seen = set()
        for lib, flags in ((W / "lib", []), (W / "lib32", ["-O", "--target=wasm32-unknown-unknown"])):
            args = ["--crate-type=rlib", "--crate-name=sylvanite_" + c.replace("-", "_"), "--edition=2024", "-Awarnings", "--cfg=sylvanite_plain", "-L", lib, "src/lib.rs", *flags]
            args += [f"--extern=sylvanite_{d}={lib}/libsylvanite_{d}.rlib" for d in done]
            out("rustc", *args, "--emit=metadata,link", "--out-dir", lib, cwd=ROOT / "code" / c)
            if c != "ct":
                seen.add(out(W / "thir", "--sysroot", sysroot, *args, cwd=ROOT / "code" / c, env=dict(os.environ, LD_LIBRARY_PATH=sysroot + "/lib")))
        if len(seen) > 1:
            sys.exit(f"second: refused: {c} depends on the target or profile")
        if seen:
            yield c, json.loads(seen.pop())
        done.append(c.replace("-", "_"))


SWAP = dict(Add="Sub", Sub="Add", Mul="Add", Div="Mul", Rem="Div", Shl="Shr", Shr="Shl", BitAnd="BitOr", BitOr="BitAnd", BitXor="BitOr",
            Lt="Le", Le="Lt", Gt="Ge", Ge="Gt", Eq="Ne", Ne="Eq", And="Or", Or="And")


def mutate(body, r):
    """Changes a number, an operator, the order of two arguments or branches, or drops an assignment or a call; says which."""
    same = lambda xs: [(i, j) for i in range(len(xs)) for j in range(i) if xs[i]["ty"] == xs[j]["ty"] and xs[i] != xs[j] and xs[i]["ty"]["k"] != "mut"]
    unit = {"k": "tuple", "ts": []}
    sites = [e for e, _ in walk(body) for x in [e["e"]] if x["k"] == "lit" or x["k"] in ("binary", "logic", "assignop") or x["k"] == "assign" and x["b"]["e"]["k"] != "adt"
             or x["k"] == "call" and (same(x["args"]) or e["ty"] == unit) or x["k"] == "if" and x["b"] and x["c"]["e"]["k"] != "iflet"]
    if not sites:
        return None
    e = r.choice(sites)
    x, how = e["e"], e["e"]["k"]
    if how == "lit":
        x["v"] ^= 1
    elif how in ("binary", "logic"):
        x["op"] = SWAP[x["op"]]
    elif how == "if":
        x["a"], x["b"] = x["b"], x["a"]
    elif how == "call" and same(x["args"]):
        i, j = r.choice(same(x["args"]))
        x["args"][i], x["args"][j] = x["args"][j], x["args"][i]
    else:
        e["e"], how = {"k": "tuple", "es": []}, "dropped " + how
    return how + " " + str(x.get("v", x.get("op", x.get("f", {}).get("item", {}).get("path", [""])[-1])))


def run(env, *cmd):
    r = subprocess.run(cmd, env=env, cwd=LEAN, capture_output=True, text=True, errors="replace")
    return r.returncode, r.stdout + r.stderr


def lean(env, root, mod, text=None):
    path = root.joinpath(*mod.split(".")).with_suffix(".lean")
    olean = W.joinpath("olean", *mod.split(".")).with_suffix(".olean")
    for p in (path, olean):
        p.parent.mkdir(parents=True, exist_ok=True)
    if text:
        path.write_text(text)
    return run(env, "lean", "--tstack=400000", "-M", "8000", "--root", root, "-o", olean, path)


def probes(env):
    """Runs probes.rs in rustc and through the second translation."""
    text = (HERE / "probes.rs").read_text()
    yes, no = (re.findall(rf"pub fn ({p}_\w+)", text) for p in ("yes", "no"))
    (W / "probes_main.rs").write_text(text + "fn main() { std::panic::set_hook(Box::new(|_| {}));" + "".join(
        f'println!("{{:?}}", std::panic::catch_unwind({f}).ok());' for f in yes) + "}")
    out("rustc", "--edition=2024", W / "probes_main.rs", "-o", W / "probes_main", cwd=ROOT)
    sysroot = out("rustc", "--print", "sysroot", cwd=ROOT).strip()
    files, refused = translate(json.loads(out(W / "thir", "--sysroot", sysroot, "--crate-type=lib", "--edition=2024", HERE / "probes.rs", cwd=ROOT,
                                              env=dict(os.environ, LD_LIBRARY_PATH=sysroot + "/lib"))), [])
    text = re.sub(r"^def Claim.«(.*?)».*", r"def \1 := @Twin.«\1»", "".join(files.values()), flags=re.M)
    text += "".join(f'#eval IO.println (match probes.{f}.match with | .ok v => s!"Some({{v.val}})" | _ => "None")\n' for f in yes)
    log = lean(env, W, "Probes", HEAD.format(imports="import Second.Elab\nimport Sylvanite.Gen.Shipped\n").replace("noncomputable ", "") + text)[1]
    return ["probes: " + log] * (log != out(W / "probes_main")) + ["probes: " + str(refused)] * (sorted(r.split(":")[3] for r in refused) != sorted(no))


def main():
    seed, changed = sys.argv[2] if sys.argv[1:2] == ["--mutate"] else None, {}
    pattern = "".join(sys.argv[3 if seed else 1:])
    gen = {".".join(p.relative_to(LEAN).with_suffix("").parts) for p in (LEAN / "Sylvanite/Gen").rglob("*.lean")}
    jobs, bad, left, known = {}, [], gen - GLUE, set()
    names = {f"_root_.{ns}.{n}" for m in gen for t in [source(m).read_text()] for ns in re.findall(r"^namespace (\w+)", t, re.M)[:1]
             for n in re.findall(r"^def\s+(\S+)", t, re.M)}
    for name, crate in dump():
        files, refused = translate(crate, names)
        # Calls, and the functions that the record of an impl holds. If all have claims and there is no cycle, the claims compose by induction.
        text, calls = "".join(files.values()), {}
        for f, body in re.findall(r"^def Twin.«(.*?)»(.*?)^def Claim", text, re.S | re.M):
            calls[f] = set(re.findall(r"gen% _root_\.([^\s)]+)", body))
        for record, f in re.findall(r"^example .*?\(gen% _root_\.(\S+) .* = gen% _root_\.(\S+)", text, re.M):
            calls.setdefault(record, set()).add(f)
        graphlib.TopologicalSorter(calls).prepare()
        known |= set(calls)
        bad += [f"{f} calls {g}, which has no claim" for f in calls for g in calls[f] - known
                if not re.match(r"sylvanite_ct\.|.*\.Insts\.CoreMarkerCopy$", g) and not refused]
        if seed:
            changed |= {item_name(b["item"])[7:]: mutate(b["body"], random.Random(seed + item_name(b["item"]))) for b in crate["bodies"]}
            files, refused = translate(crate, names)[0], []
        bad += [f"{name}/{r}" for r in refused if re.search(pattern, f"{name}/{r}", re.I)]
        for file, text in files.items():
            root = "Sylvanite.Gen" + "." * (name != "core") + camel(name) * (name != "core")
            mod = ".".join(map(camel, re.sub(r"^src/|(/mod)?\.rs$", "", file).split("/")))
            mods = [m for m in (f"{root}.{mod}", f"{root}.T.{mod}") if m in gen]
            left -= set(mods)
            if re.search(pattern, f"{name}/{file}", re.I):
                assert f"{camel(name)}.{mod}" not in jobs
                jobs[f"{camel(name)}.{mod}"] = name, mods, text
    bad += [f"{m} comes from no Rust file" for m in sorted(left)] + ["nothing to check"] * (not jobs)
    out(ROOT / "tools/lk", "build", *sorted(gen))
    env = dict(os.environ, LEAN_NUM_THREADS="1", PATH=out(ROOT / "tools/lk", "env", "printenv", "PATH").strip(), LEAN_PATH=f"{W}/olean:" + out(ROOT / "tools/lk", "env", "printenv", "LEAN_PATH").strip())
    shutil.rmtree(W / "olean", ignore_errors=True)
    for m in ("Ref", "Elab", "Tactic"):
        if (r := lean(env, HERE.parent.parent / "lean", "Second." + m))[0]:
            sys.exit(r[1])
    bad += probes(env)
    l4l = ["bash", "-c", 'ulimit -s unlimited; exec "$@"', "-", *out(HERE.parent / "kernels.sh", "lean4lean-command").split()]
    head = lambda mods: HEAD.format(imports="".join(f"import {m}\n" for m in mods))
    proofs = lambda text, more="": "".join(f"theorem Agrees.«{f}» : Claim.«{f}» := by second\n{more.format(f)}" for f in re.findall(r"^def Claim.«(.*?)»", text, re.M))

    def check(m):
        _, mods, text = jobs[m]
        mods = ["Second.Ref", "Second.Elab", "Sylvanite.Gen.Shipped", *mods]
        if seed:
            one = lambda t: lean(env, W, "Mutant." + m, head(mods + ["Second.Tactic"]) + t + proofs(t, "#print axioms Agrees.«{}»\n") + '#print "end of file"')[1]
            log = one(text)
            if "end of file" not in log:  # Lean gave up on one item: take them one by one
                log = "".join(map(one, re.findall(r"^def Twin.*?^def Claim.*?\n", text, re.S | re.M)))
            return [f"not noticed: {n}: {changed[n]}" for n, ax in re.findall(r"'Agrees.«(.*?)»' (d[^']*)", log) if changed[n] and "sorryAx" not in ax]
        for step in (lambda: lean(env, W, "Claims." + m, head(mods) + text), lambda: run(env, "leanchecker", "Claims." + m),
                     lambda: lean(env, W, "Proofs." + m, head(["Second.Tactic", "Claims." + m]) + proofs(text)), lambda: run(env, "leanchecker", "Proofs." + m),
                     lambda: run(env, *l4l, "Claims." + m), lambda: run(env, *l4l, "Proofs." + m)):
            if (r := step())[0]:
                return [f"{m}\n{r[1][:3000]}"]
        return []

    def covered(name):
        mine = [m for m in jobs if jobs[m][0] == name]
        rc, log = run(env, "lean", "--tstack=1000000", "--run", HERE / "Check.lean", *(g for m in mine for g in jobs[m][1] + ["Proofs." + m]))
        print(name, log, end="")
        return [name] * bool(rc)

    with ThreadPoolExecutor(int(os.environ.get("JOBS", min(10, os.cpu_count())))) as pool:
        bad += sum(pool.map(check, jobs), [])
        if not seed and not bad:
            bad += ["Second"] * bool(run(env, "leanchecker", "Second")[0]) + sum(pool.map(covered, sorted({j[0] for j in jobs.values()})), [])
    if seed:
        quiet = [b for b in bad if re.search(r"dropped call (public_slice|keep|erase\w*|bytes|words|strings|elements|digests|outputs)$|: call (from_pair|twice)$", b)]
        print(f"second: {sum(map(bool, changed.values()))} changes, {len(quiet)} without effect on results:", *(b.split(": ")[1] for b in quiet))
        bad = [b for b in bad if b not in quiet]
    for b in bad:
        print("second: refused:", b)
    sys.exit(bool(bad))


main()
