#!/usr/bin/env python3
"""lower.py CODE TARGET OUT [DRIVER]: the LLVM IR of cargo's release build of the crate with driver.rs, after inlining of core, closures and eight small functions of the crate (what these promise of their parameters is lost),
promotion of locals, instsimplify and dce.  Asking for IR makes it one module; functions get their Rust names and lose their marks for inlining.
PANIC=abort: the other panic mode.  CHECKS=on: with overflow checks.  NOINLINE=1, for tests: without inlining.  STRIP=1: without attributes, metadata and lifetimes."""
import glob, hashlib, os, re, shutil, subprocess, sys, tempfile
code, target, out, driver = (sys.argv[1:] + ["driver.rs"])[:4]
tc = os.environ.get("TC", "1.89.0")
sys.dont_write_bytecode = True
import refuse
refuse.source(code)
portable = os.environ.get("PORTABLE")      # asm or plain: with the feature or not; the locals of inverse stay in memory
t = tempfile.mkdtemp()
for d in ("rust", "asm"):
    shutil.copytree(f"{code}/{d}", f"{t}/{d}")
shutil.copy(f"{code}/Cargo.toml", t)
version = re.search(r'version = "(\d+)\.(\d+)\.(\d+)"', open(f"{code}/Cargo.toml").read()).groups()
root = subprocess.run(["rustc", f"+{tc}", "--print", "sysroot"], capture_output=True, text=True, check=True).stdout.strip()
def cargo(*more, **env):
    """The arguments of rustc in a release build, without settings from outside."""
    r = subprocess.run([f"{root}/bin/cargo", "rustc", "-v", "--offline", "--release", "--lib", "--target", target] + ["--no-default-features"] * (portable == "plain") + ["--", *more], cwd=t, capture_output=True, text=True,
        env=dict(env, PATH=f"{root}/bin:/usr/bin:/bin", CARGO_HOME=f"{t}/home", CARGO_TARGET_DIR=f"{t}/target", CARGO_PROFILE_RELEASE_PANIC=os.environ.get("PANIC", "unwind")))
    if r.returncode: sys.exit(r.stderr)
    return r
MORE = ["--emit=llvm-ir=a.ll",
    "-Cno-prepopulate-passes",              # the IR as rustc hands it to LLVM
    "-Csymbol-mangling-version=v0",         # names with their generic arguments
    "-Zinline-mir=no"]                      # the functions that the statements name are there; this needs RUSTC_BOOTSTRAP
refuse.command(cargo().stderr, t)           # the crate as it is shipped builds without it
refuse.inputs(open(glob.glob(f"{t}/target/{target}/release/deps/*.d")[0]).read(), target.split("-")[0])
shipped = cargo("-Zunpretty=expanded", RUSTC_BOOTSTRAP="fastp").stdout
mark = hashlib.sha256(shipped.encode()).hexdigest()[:20]      # the crate cannot name the modules that are appended
shutil.copy(os.path.join(os.path.dirname(os.path.abspath(__file__)), driver), f"{t}/rust/src/driver.rs")
shutil.copy(os.path.join(os.path.dirname(os.path.abspath(__file__)), "exports.rs"), f"{t}/rust/src")
open(f"{t}/rust/src/curve.rs", "a").write(f'\n#[path = "driver.rs"]\nmod driver{mark};\n#[path = "exports.rs"]\nmod exports{mark};\n')
refuse.expanded(shipped, cargo("-Zunpretty=expanded", RUSTC_BOOTSTRAP="fastp").stdout, "rust_" + "_".join(version) + "_")
refuse.command(cargo(*MORE, *["-Coverflow-checks=on"] * (os.environ.get("CHECKS") == "on"), RUSTC_BOOTSTRAP="fastp").stderr, t)
refuse.lowered(code, target, version, open(f"{t}/a.ll", encoding="latin-1").read())
refuse.library(open(f"{t}/a.ll", encoding="latin-1").read())
kept = re.findall(r"no_mangle\]\n.*?(?:fn|static) (\w+)", open(f"{t}/rust/src/driver.rs").read())
refuse.linked(open(f"{t}/a.ll", encoding="latin-1").read(), kept)
lines, name, names = [], "", {}
groups = dict(re.findall(r"(?m)^attributes #(\d+) = \{(.*)\}$", open(f"{t}/a.ll").read()))
for l in open(f"{t}/a.ll"):
    if re.match(r'module asm| +"', l):
        continue
    if l.startswith("; ") and not l.startswith("; Function Attrs"):
        name = l[2:].strip().replace(mark, "")
    if l.startswith("define"):
        own = re.match(r"<*fastp::", name) and "{closure" not in name and not re.match(r"fastp::(machine::(entry|element)|modulus::(array|adds|subs|put|word|smul))\b", name)
        symbol = re.search(r"@(\S+?)\(", l)[1]
        if symbol.startswith("_R"):
            names[symbol] = name + "'" * sum(v.rstrip("'") == name for v in names.values())
        own = own or symbol in kept
        how = " noinline optnone" if portable and name == "fastp::modulus::inverse" else "" if own or os.environ.get("NOINLINE") else " alwaysinline"
        l = re.sub(r" #(\d+)", lambda m: re.sub(r" (alwaysinline|inlinehint|noinline)\b" + r'| "target-features"="[^"]*"' * (not own), "", groups[m[1]]).rstrip() + how, l, count=1)
    lines.append(l)
text = re.sub(r"@(_R\w+)", lambda m: '@"' + names[m[1]] + '"' if m[1] in names else m[0], "".join(lines))
open(f"{t}/b.ll", "w").write(text)
opt = glob.glob(root + "/lib/rustlib/*/bin/opt")[0]
# A panic is stuck, so nothing unwinds: invoke is call, and the blocks that are not reached go.
def unwound(f):
    blocks = re.split(r"(?m)^(?=[-\w.$\"<][^\n]*:(?: +;.*)?$)", f)
    label = lambda b: "%" + re.match(r"(.*?):(?: +;.*)?$", b, re.M)[1]
    seen, todo = set(), blocks[:2]
    while todo:
        if (b := todo.pop()) not in seen: seen.add(b); to = re.findall(r'label (%"[^"]*"|%[-\w.$]+)', b); todo += [c for c in blocks[1:] if label(c) in to]
    return "".join(b for b in blocks if b in seen)
text = subprocess.run([opt, "-S", "-passes=lower-invoke", "b.ll"], cwd=t, check=True, capture_output=True, text=True).stdout
open(f"{t}/b.ll", "w").write(re.sub(r"(?ms)^define .*?(?=^\}$)", lambda m: unwound(m[0]), text))
subprocess.run([opt, "-S", f"--internalize-public-api-list={','.join(kept)}", "-passes=internalize,always-inline,function(lower-expect,sroa,instsimplify,dce),globaldce,strip-dead-prototypes" + os.environ.get("MORE", ""), "b.ll", "-o", "c.ll"], cwd=t, check=True)  # MORE is for tests
strip = os.environ.get("STRIP")
text = open(f"{t}/c.ll").read()
if portable:      # for Port.renest the test that ends inverse early begins a turn
    text = re.sub(r'(?ms)^define [^\n]*@"fastp::modulus::inverse".*?^\}', lambda m: re.sub(r'(?m)^(  %\S+ = call [^\n]*@"fastp::modulus::differs")', r"  br i1 true, label %early, label %early\nearly:\n\1", m[0]), text)
# The machines are called by their addresses.  They are given bodies that call functions of other names, and a table that names them.
fields = re.findall(r"(?m)^declare noundef i32 @(rust_[\d_]+fastp_run_(\w+))\((?:ptr noundef(?:, )?){6}\) unnamed_addr (#\d+)$", text)
for symbol, x, group in fields:
    p = ", ".join(f"ptr noundef %{i}" for i in range(6))
    text = re.sub(f"(?m)^declare noundef i32 @{symbol}\\(.*$", f"define internal noundef i32 @{symbol}({p}) unnamed_addr {group} {{\n  %7 = call noundef i32 @machine_{x}({p})\n  ret i32 %7\n}}\ndeclare i32 @machine_{x}(ptr, ptr, ptr, ptr, ptr, ptr)", text)
if fields: text = text.replace("\ndefine ", f"\n@machines = private constant [{len(fields)} x ptr] [{', '.join('ptr @' + x[0] for x in fields)}]\ndefine ", 1)
for x in set(re.findall(r"!srcloc (!\d+)", text)): text = re.sub(f"(?m)^{x} = .*", f"{x} = !{{i64 0}}", text)      # places in the source, which differ between machines
subprocess.run([opt, "-passes=verify", "-disable-output"], input=text, text=True, check=True)
with open(out, "w") as f:
    for l in text.splitlines(True):
        if not re.match(r";|source_filename|$" + r"|!|attributes| *call void @llvm\.(lifetime|experimental\.noalias)" * bool(strip), l):
            f.write(l if l[0] == "@" else re.sub(r" +; preds = .*" + r"|(, ![a-z.]+ !\d+| #\d+)+(?=( personality ptr @\w+)?( \{)?$)" * bool(strip), "", l))
shutil.rmtree(t)
