"""What lower.py does not read, it refuses: other manifests, conditions, attributes, macros, features of processors, and assembly."""
import glob, hashlib, os, re, subprocess, sys, tomllib
CONDITIONS = {"test", "miri", "unix", 'feature = "asm"', 'feature = "fixed-x18"', 'target_arch = "x86_64"', 'target_arch = "aarch64"', 'target_os = "linux"', 'target_os = "android"', 'target_os = "freebsd"', 'target_os = "netbsd"', 'target_os = "openbsd"', 'target_os = "none"',
    'target_os = "cygwin"', 'target_env = "sgx"', 'target_env = "ohos"', 'target_vendor = "apple"', 'target_pointer_width = "64"', 'target_endian = "little"',
    'target_feature = "sse2"', 'target_feature = "avx"', 'target_feature = "neon"', 'path = "x86_64.rs"', 'path = "aarch64.rs"'}
ATTRIBUTES = {"allow", "cfg", "cfg_attr", "deny", "derive", "doc", "inline", "link_name", "must_use", "no_std", "path", "repr", "rustfmt::skip", "warn"}
MACROS = {"apart", "asm", "assert", "cfg", "concat", "env", "global_asm", "include_str", "machines", "macro_rules", "matches", "numbers", "pair", "panic", "stringify", "unreachable"}
RENAMED = {"option_env", "debug_assert", "debug_assert_eq", "debug_assert_ne", "file", "line", "column", "module_path", "include", "include_bytes", "cfg_attr", "cfg_select", "is_x86_feature_detected"}
LINTS = {"rust": {"unexpected_cfgs": {"level": "warn", "check-cfg": ["cfg(cosim)", "cfg(kani)", "cfg(fastp_method)"]}}}
TESTS = {"tests": "test", "cases": "cosim", "kani": "kani"}      # files of tests, with the conditions of their modules
PUBLIC = {"public_key", "ecdh", "sign", "verify", "verify_prepared", "ecdh_prepared", "prepare_key", "prepare_peer", "detect", "only", "prefer", "extend", "multiply", "public_keys8", "sign8"}
def refuse(what): sys.exit("refused: " + what)

def pinned(words):
    """pins.txt has the digests of elf.inc and of the crate's macros, which have been read.  The digest, if it is not there."""
    x = hashlib.sha256(" ".join(words).encode()).hexdigest()[:20]
    return None if x in open(os.path.dirname(os.path.abspath(__file__)) + "/pins.txt").read().split() else x

def source(code):
    m = tomllib.load(open(f"{code}/Cargo.toml", "rb"))
    if set(m) - {"package", "features", "lib", "test", "example", "lints"} or m.get("lints", LINTS) != LINTS or set(m["package"]) - {"name", "version", "edition", "rust-version", "license", "description", "autotests", "include"} or \
       (m["package"]["name"], m["package"]["edition"], m["features"], m["lib"]) != ("fastp", "2021", {"default": ["asm"], "asm": [], "fixed-x18": []}, {"path": "rust/src/lib.rs"}):
        refuse("Cargo.toml")
    if x := sum((glob.glob(f"{code}/{f}") for f in ("build.rs", ".cargo", "rust-toolchain*", "rust/src/driver.rs", "rust/src/exports.rs")), []): refuse(x[0])
    above(os.path.realpath(code))
    if pinned(re.sub(r"(?s)/\*.*?\*/", "", open(f"{code}/asm/elf.inc").read()).split()) or any("gasversion" in open(f, encoding="latin-1").read() for f in glob.glob(f"{code}/asm/*.S")): refuse("asm/")
    for f in glob.glob(f"{code}/rust/src/**/*", recursive=True):
        if f.endswith(tuple(f"/{x}.rs" for x in (*TESTS, "checks", "compares", "steps", "cosim"))): continue
        if b"\r" in open(f, "rb").read(): refuse(f"{f}: a carriage return")
        if any(m[0][0] == '"' and re.search(r"\n\s*//", m[0]) for m in re.finditer(r"""//[^\n]*|'(?:\\.|[^'\\])'|"(?:[^"\\]|\\[\s\S])*\"""", open(f).read())): refuse(f"{f}: // in a string")
        text = re.sub(r"(?m)^\s*//.*$", "", open(f).read())
        if "/*" in re.sub(r'"[^"\n]*"', "", text): refuse(f"{f}: a comment within code")
        if x := set(re.findall(r"(\w+)\s+as\s+\w+", " ".join(re.findall(r"\buse\b[^;]*;", text)))) & (MACROS | RENAMED) or re.findall(r"\b(?:Location|sym|type_name|const_eval_select)\b", text): refuse(f"{f}: {x}")
        for x, c in TESTS.items(): text = re.sub(rf'#\[cfg\({c}\)\]\n#\[path = "{x}.rs"\]\n(pub\(crate\) )?mod \w+;', "", text)
        text = re.sub(r'#\[cfg\(not\(fastp_method\)\)\]\n(const METHOD: usize = 0;)\n#\[cfg\(fastp_method\)\] // make check-methods\nconst METHOD: usize = hex\(env!\("FASTP_METHOD"\)\.as_bytes\(\)\)\[0\] as usize;', r"\1", text)      # a switch of the tests
        if re.search(r"\bmod\s+(tests|cases|kani|checks|compares|steps|cosim)\b", text): refuse(f"{f}: a module of the tests")
        if x := set(re.findall(r"#\s*!?\s*\[\s*(?:unsafe\s*\(\s*)?([\w$:]*)", text)) - ATTRIBUTES: refuse(f"{f}: attributes {x}")
        if x := set(re.findall(r"\b([a-z_]\w*)\s*!\s*[(\[{a-z]", text)) - MACROS - {"if", "while", "return", "in", "match"}: refuse(f"{f}: macros {x}")
        for c in re.finditer(r"\bcfg(_attr)?\s*(!\s*[\[{]|!?\s*\()", text):
            depth, i = 1, c.end()
            while depth: depth += (text[i] in "([{") - (text[i] in ")]}"); i += 1
            if x := {w.strip() for w in re.split(r"[(),\]}]", re.sub(r"\b(all|any|not)\s*\(", "(", text[c.end():i])) if w.strip()} - CONDITIONS: refuse(f"{f}: conditions {x}")
        if x := set(re.findall(r"(?:env|include_str)\s*!\s*\(([^)]*)\)", text)) - {"$format", "$file"} - {f'"CARGO_PKG_VERSION_{k}"' for k in ("MAJOR", "MINOR", "PATCH")}: refuse(f"{f}: {x}")
        if re.search(r"#\s*\[\s*path\b", text.replace('#[path = "public.rs"]\npub(crate) mod public;', "")): refuse(f"{f}: path")

def lowered(code, target, version, text):
    """The assembly of the module is that of asm/, or there is none; only xgetbv of core has features beyond the target's."""
    arch, prefix = target.split("-")[0], "rust_" + "_".join(version) + "_"
    have = "".join(re.sub(r"\\([0-9A-F]{2}|\\)", lambda e: "\\" if e[1] == "\\" else chr(int(e[1], 16)), l) + "\n" for l in re.findall(r'(?m)^(?:module asm| +) ?"(.*)"$', text))
    want = open(f"{code}/asm/elf.inc", encoding="latin-1").read() + f"\n.macro function name\n symbol {prefix}\\name\n.endm\n.macro endfunction name\n endsymbol {prefix}\\name\n.endm\n.macro text name\n place {prefix}\\name\n.endm\n" + \
        open(f"{code}/asm/machine_{arch}.S", encoding="latin-1").read() + "\n" + ".text\n.irp name,function,endfunction,symbol,endsymbol,rodata,late,gap,address,text,place\n.purgem \\name\n.endr\n"
    if have and have != want: refuse("the assembly of the module")
    more = re.findall(r'(?m)^attributes (#\d+) = .*"target-features"="(?!\+v8a,\+outline-atomics")', text)
    for l in re.findall(r"(?m)^define .*$", text):
        if "xgetbv" not in l.split("(")[0] and set(re.findall(r"#\d+", l)) & set(more): refuse("features of " + l)

def command(log, t):
    """cargo ran rustc once, on lib.rs, with the arguments of a release build and those of lower.py; no configuration lies above the copy."""
    runs = re.findall(r"Running `(.*)`", log)
    if len(runs) != 1: refuse("cargo ran " + str(runs))
    if os.environ.get("SHOW"): print(runs[0])
    known = r"rustc|--crate-name fastp|--edition=2021|rust/src/lib\.rs|--error-format=json|--json=\S+|--crate-type lib|--emit=\S+|-C opt-level=3|-C panic=abort|-C embed-bitcode=no|--cfg 'feature=\"(asm|default)\"'|" \
        r"--check-cfg '[^']*'|-C metadata=\w+|-C extra-filename=-\w+|--warn=unexpected_cfgs|--out-dir \S+|--target \S+|-C strip=debuginfo|-L dependency=\S+|-C(no-prepopulate-passes|symbol-mangling-version=v0|overflow-checks=on)|-Zinline-mir=no"
    if x := re.sub(f"(^| )({known})(?= |$)", "", runs[0]).strip(): refuse("arguments of rustc: " + x)
    above(t)

def above(t):
    while t != "/":
        t = os.path.dirname(t)
        if x := glob.glob(f"{t}/.cargo/config*") + glob.glob(f"{t}/rust-toolchain*") + [f for f in glob.glob(f"{t}/Cargo.toml") if "workspace" in tomllib.load(open(f, "rb"))]: refuse(x[0])

def library(text):
    """No function or constant that is defined has a name to which LLVM gives a meaning."""
    known = re.findall(r"available: '([^']+)'", subprocess.run(["llvm-tli-checker-18", "--dump-tli", "--triple=x86_64-linux-gnu"], capture_output=True, text=True, check=True).stdout)
    if len(known) < 400: refuse("no list of library functions")
    names = {x.strip('"').removeprefix("\\01") for x in re.findall(r'(?m)^(?:define [^@]*)?@("[^"]*"|[-\w.$]+)(?=\(| = (?!external))', text)}
    if x := {x for x in names if x in known or x.startswith(("llvm.", "__")) and not x.startswith(("__const.", "__get_cpuid"))}: refuse(f"names of the library: {x}")

def inputs(d, arch):
    """What rustc read for the crate as it is shipped: its files but the tests, the assembly, and of the environment the version."""
    if x := set(re.findall(r"(?m)^# env-dep:([^=\n]*)", d)) - {f"CARGO_PKG_VERSION_{k}" for k in ("MAJOR", "MINOR", "PATCH")}: refuse(f"environment {x}")
    for f in re.findall(r"(?m)^([^#\n].*):$", d):
        if not re.fullmatch(rf"rust/src/((?!({'|'.join(TESTS)}|checks|compares|steps|cosim)\.rs)\w+\.rs|\.\./\.\./asm/(elf\.inc|machine_{arch}\.S))", f): refuse("the file " + f)
    if len(set(l := re.findall(r"(?m)^([^#\n].*):$", d))) != len(l): refuse("a file is read twice")

def expanded(text, more, prefix):
    """The crate after macros and conditions; more is the same with the modules that lower.py appends."""
    a = len(os.path.commonprefix([text, more])); b = len(os.path.commonprefix([text[a:][::-1], more[::-1]]))
    if a + b != len(text): refuse("the crate depends on the driver")
    T = [m[0] for m in re.finditer(r'''//[^\n]*|/\*.*?\*/|[bc]?r(#*)".*?"\1|[bc]?"(?:[^"\\]|\\.)*"|b?'(?:[^'\\]|\\.[^']*)'|r#|\w+|\S''', text, re.S) if m[0][:2] != "//"]
    if any(x.startswith("/*") for x in T): refuse("a comment within code")
    def behind(i):      # the bracket at i
        depth = 1
        while depth: i += 1; depth += (T[i] in ("(", "[", "{")) - (T[i] in (")", "]", "}"))
        return i + 1
    while "macro_rules" in T:
        i = T.index("macro_rules")
        if T[i + 1] != "!" or T[i + 3] != "{": refuse("macro_rules")
        if x := pinned(T[i:behind(i + 3)]): refuse(f"the macro {T[i + 2]}, {x}")
        T[i:behind(i + 3)] = []
    writers = [(i, behind(i + 2)) for i in range(len(T)) if T[i:i + 3] == ["impl", "Program", "{"]]      # Program::sign writes a program
    for i, x in enumerate(T):      # callers outside the crate reach the functions that the drivers call
        if x == "fn" and T[i + 1] in PUBLIC and not any(p < i < q for p, q in writers) and "pub" not in (T[i - 1], T[i - 2] * (T[i - 1] == "const")): refuse("not public: " + T[i + 1])
    if x := set(T) & {"r#", "TypeId", "type_id", "any", "Any", "type_name", "type_name_of_val", "Location", "sym", "label", "naked_asm", "catch_unwind", "std", "macro", "Deref", "DerefMut"}: refuse(f"names {x}")
    templates = open(os.path.dirname(os.path.abspath(__file__)) + "/asm.txt").read().split("\n")
    for i, x in enumerate(T):
        y = T[i + 1:i + 7]
        if x == "#" and (w := y[2 if y[0] == "!" else 1]) not in ATTRIBUTES - {"cfg", "cfg_attr"} | {"automatically_derived", "coverage", "macro_use", "prelude_import", "rustfmt", "warn"} and y != "! [ feature ( prelude_import )".split(): refuse("the attribute " + w)
        if x == "intrinsics" and y[2] != "discriminant_value": refuse("intrinsics")
        if x == "link_name" and not re.fullmatch(f'"{prefix}fastp_(run_\\w+|text384|text521)"', y[1]): refuse("the name " + y[1])
        if y[:1] == ["!"] and y[1:2] in (["("], ["["], ["{"]) and re.fullmatch(r"[a-z_]\w*", x) and x not in ("asm", "global_asm", "format_args", "if", "while", "return", "in", "match"): refuse("the macro " + x)
        if x == "asm" and y[:1] == ["!"] and (y[2] not in templates or y[3] not in ",)" or y[4][0] == '"'): refuse("the assembly " + y[2])
        if x == "extern" and y[0] == "crate" and y[1] != "core": refuse("the crate " + y[1])
        if x == "extern" and "{" in y[:2]:
            l = T[i:behind(T.index("{", i))]
            if any(u == "static" and ("link_name" not in l[j - 4:j] or v == "mut") for j, (u, v) in enumerate(zip(l, l[1:]))) or any(u == "fn" and v not in ("getauxval", "prctl") and "link_name" not in l[j - 4:j] for j, (u, v) in enumerate(zip(l, l[1:]))): refuse("a name outside")
    if T.count("global_asm") > 1: refuse("more assembly")

def linked(text, kept):
    """Nothing acts or is seen at link time but what the driver exports."""
    if x := re.findall(r'(?m)^(?:@|define).* (?:section "|prologue|prefix).*|^@llvm\..*|^@.* = .*\b(?:alias|ifunc) .*', re.sub(r' c".*"', "", text)): refuse(x[0][:200])
    if x := {x for x in re.findall(r'(?m)^(?:define [^@]*)?@"?([^ (]+)', text) if not x.startswith(("_R", "_ZN", "alloc_", "anon.", "vtable.")) and x not in kept + ["__rust_no_alloc_shim_is_unstable"] + re.findall(r"(?m)^@(rust_[\d_]+fastp_text(?:384|521)) = external ", text)}: refuse(f"names {x}")
