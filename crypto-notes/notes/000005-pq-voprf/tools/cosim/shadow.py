"""Builds target/cosim/root: a copy of the verified crates with the cases added to each as a module named cosim."""

import os
import re
import shutil
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE, W = ROOT / "tools/cosim", ROOT / "target" / os.environ.get("COSIM_DIR", "cosim")
S = W / "root"
INTS = "u8 u16 u32 u64 usize i8 i16 i32 i64 bool".split()


def crates():
    """Directory and Rust name of each verified crate."""
    listed = ROOT / "tools/verified-crates"
    dirs = [l.split()[0] for l in listed.read_text().split("\n") if l.strip() and l[0] != "#"] if listed.exists() else ["core"]
    dirs = [Path(d).name for d in dirs]
    return [(d, tomllib.loads((ROOT / "code" / d / "Cargo.toml").read_text())["package"]["name"]) for d in dirs]


def shipped():
    """The crates of the library: all but those of tools/proof-crates."""
    return [d for d, _ in crates() if d not in (ROOT / "tools/proof-crates").read_text().split()]


def wrapped(path):
    """wrap/CRATE/M.rs is appended to the module M. Where it names real_f, the module's f is renamed so and the wrap's f takes its place, in every run."""
    return sorted(set(re.findall(r"\breal_(\w+)", path.read_text())))


def constants(src):
    """A case per file that returns the value of every constant, field by field. Returns the text and what it left out."""
    text = {".".join(p.relative_to(src).with_suffix("").parts): p.read_text().split("\n#[cfg(test)]")[0] for p in sorted(src.rglob("*.rs"))}
    path = lambda m: "crate" + "".join("::" + x for x in m.split(".") if x not in ("lib", "mod"))
    alias = {n: t for s in text.values() for n, t in re.findall(r"^(?:pub )?type (\w+) = (.*);", s, re.M)}
    struct = {n: (m, re.findall(r"^    pub (\w+): (.*),$", b, re.M), len(re.findall(r"^    [^/ #].*,$", b, re.M)))
              for m, s in text.items() for n, b in re.findall(r"^pub struct (\w+) \{\n(.*?)^\}", s, re.M | re.S)}
    length = {n: path(m) + "::" + n for m, s in text.items() for n in re.findall(r"^pub const (\w+): usize", s, re.M)}
    funs, left = {}, []

    def full(t):
        t = re.sub(r"\b[A-Z]\w*", lambda x: full(alias[x[0]]) if x[0] in alias else
                   path(struct[x[0]][0]) + "::" + x[0] if x[0] in struct else length.get(x[0], x[0]), t)
        return t

    def put(t, e):
        """A statement that appends the words of e, of type t."""
        t = alias.get(t, t)
        if t in INTS:
            return f"r.push({e} as u64);"
        if t in ("u128", "i128"):
            return f"r.push({e} as u64); r.push(({e} >> 64) as u64);"
        if m := re.fullmatch(r"\((\w+), (\w+)\)", t):
            return put(m[1], e + ".0") + put(m[2], e + ".1")
        if m := re.fullmatch(r"&?\[(.*?)(; [^;]*)?\]", t):
            name = "all_" + re.sub(r"\W+", "_", m[1]).lower()
            funs[name] = f"fn {name}(a: &[{full(m[1])}], r: &mut Vec<u64>) {{ let mut i = 0; while i < a.len() {{ {put(m[1], 'a[i]')} i += 1; }} }}"
            return f"{name}({'' if t[0] == '&' else '&'}{e}, r);"
        if t in struct and len(struct[t][1]) == struct[t][2]:
            funs[t] = f"pub fn put_{t.lower()}(a: &{full(t)}, r: &mut Vec<u64>) {{ {' '.join(put(u, 'a.' + f) for f, u in struct[t][1])} }}"
            return f"put_{t.lower()}(&{e}, r);"
        raise KeyError(t)

    cases = ""
    # translate.py hides keccak.rs behind an interface; every round constant acts on the permutation's result.
    for m, s in [x for x in text.items() if x[0] != "keccak"]:
        body = ""
        for n, t in re.findall(r"^(?:pub(?:\(crate\))? )?const (\w+): (.*?) =", s, re.M):
            try:
                body += "    " + put(t, f"{path(m)}::{n}") + "\n"
            except KeyError:
                left.append(f"{m}.{n}")
        if body:
            name = m.replace(".", "_")
            funs["f" + name] = f"fn of_{name}(r: &mut Vec<u64>) {{\n{body}}}"
            cases += f"/// runs: 1\npub fn {name}_rs(x: &[u64; 16]) -> Vec<u64> {{ let mut r = Vec::new(); of_{name}(&mut r); r }}\n"
    return "use alloc::vec::Vec;\n" + "\n".join(funs.values()) + "\n" + cases, left


def build(proofs=True):
    """Returns the cases as (crate, module, name, runs, kind), and the constants of a type that the generated cases cannot print.
    proofs: with the cases of tools/proof-crates."""
    was = {p: (p.read_bytes(), p.stat().st_mtime_ns) for p in S.glob("code/**/*") if p.is_file()}
    shutil.rmtree(S, ignore_errors=True)
    (S / "tools").mkdir(parents=True)
    (S / "lean/Sylvanite/TCB").mkdir(parents=True)
    for f in ("Cargo.toml", "rust-toolchain.toml", "tools/verified-crates"):
        if (ROOT / f).exists():
            shutil.copy(ROOT / f, S / f)
    if (ROOT / "lean").exists():
        shutil.copytree(ROOT / "lean/Sylvanite/TCB/Model", S / "lean/Sylvanite/TCB/Model")
    shutil.copytree(ROOT / "code/ct", S / "code/ct")
    cases, left = [], []
    for d, name in crates():
        src = S / "code" / d / "src"
        shutil.copytree(ROOT / "code" / d / "src", src)
        shutil.copy(ROOT / "code" / d / "Cargo.toml", src.parent)
        consts, out = constants(src)
        # Of a constant that a wrap replaces, the crate's value is printed.
        for wrap in (HERE / "wrap" / d).glob("*.rs"):
            consts = re.sub(rf"::{wrap.stem}::({'|'.join(wrapped(wrap))})\b", rf"::{wrap.stem}::real_\1", consts)
        left += [f"{d}.{c}" for c in out]
        # Line numbers stay those of the crate. run.py checks that these edits leave the translation as it is.
        for p in src.rglob("*.rs"):
            t = re.sub(r"^(pub\(crate\) )?const (?!fn\b)", "pub const ", p.read_text(), flags=re.M)
            t = re.sub(r"^(pub\(crate\) )?mod (?!tests\b)", "pub mod ", t, flags=re.M)
            t = t.split("\n#[cfg(test)]")[0] + "\n"
            if (wrap := HERE / "wrap" / d / p.name).exists():
                t = re.sub(rf"\b(fn|const) ({'|'.join(wrapped(wrap))})\b", r"\1 real_\2", t.replace("avx512!", "avx2!")) + wrap.read_text()
            p.write_text(t + ("pub mod cosim;\n" if p == src / "lib.rs" else ""))
        (src / "cosim").mkdir()
        # A file in cases/ that names later crates joins the last of them.
        home = lambda p: ([c for c, _ in crates() if f"sylvanite_{c}" in p.read_text()] or ["core"])[-1]
        for p in [*(HERE / "cases" / d).glob("*.rs"), *(p for p in (HERE / "cases").glob("*.rs") if home(p) == d)]:
            # COSIM_ONLY=CRATE leaves out the cases of the other crates, apart from core.
            if d not in (("core", *os.environ["COSIM_ONLY"].split(",")) if "COSIM_ONLY" in os.environ else [d] if proofs else shipped()):
                continue
            t = p.read_text()
            if d != "core" and p.parent.name == "cases":
                t = t.replace("crate::", "sylvanite_core::").replace(f"sylvanite_{d}::", "crate::")
            (src / "cosim" / p.name).write_text(t)
            # in_m.rs becomes a child of the module m, so that it can call private functions.
            if p.name.startswith("in_"):
                (src / p.stem[3:]).mkdir(exist_ok=True)
                (src / "cosim" / p.name).rename(src / p.stem[3:] / "cosim.rs")
                with open(src / p.name[3:], "a") as f:
                    f.write("pub mod cosim;\n")
        (src / "cosim/consts.rs").write_text(consts)
        mods = sorted(p.stem for p in (src / "cosim").glob("*.rs"))
        (src / "cosim/mod.rs").write_text("".join(f"pub mod {m};\n" for m in mods))
        paths = [f"cosim/{m}" for m in mods] + sorted(f"{p.parent.name}/cosim" for p in src.glob("*/cosim.rs"))
        cases += [(name.replace("-", "_"), m.replace("/", "::"), n, int(runs or 40), "bytes" if data else "counted" if counted else "") for m in paths for runs, counted, n, data in re.findall(
            r"(?:/// runs: (\d+)(, counted)?\n)?pub fn (\w+)\((?:_?x: &\[u64; 16\]|(d): &\[u8\])\) -> Vec<u64>", (src / f"{m}.rs").read_text())]
    # Files without a change keep their time, so that Cargo builds the others only.
    for p, (text, time) in was.items():
        if p.exists() and p.read_bytes() == text:
            os.utime(p, ns=(time, time))
    return cases, left
