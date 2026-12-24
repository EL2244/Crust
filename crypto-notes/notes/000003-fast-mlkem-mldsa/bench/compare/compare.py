#!/usr/bin/env python3
"""Times this library against public ones on this machine (Linux, x86-64 or AArch64). See README.md.

  compare.py fetch [PLUG..]     downloads, checks and unpacks the sources
  compare.py build [PLUG..]     builds each plug, in four link layouts
  compare.py check [LIB..]      differential test of each build against AWS-LC
  compare.py run   [LIB..]      times ours against each build
  compare.py table              prints the cells
  compare.py all   [PLUG..]     the five in turn

Environment: CMP work folder (default ./work); SOURCES a folder of archives already downloaded; CPU the tuned builds'
CPU (default: detected; "none" for no tuned build); GCC14, GCC15, CLANG22 (and GXX14, GXX15, CLANGXX22) the compilers,
LLVM the folder of ld.lld and llvm-ar. For run: ALGS, MODES, RUNS, RUN0 (the first run's number), REPS, NMSG, NIN,
CORES (a comma list, one timing on each), NEAR=1 (only the builds near the fastest so far), IDLE (see pqb.c), FORCE=n
(ours also with the target n of fastpq.h). run ours times this library alone. For check: NDIFF (keys per parameter
set, default 100), FORCE (a comma list of targets).
"""
import glob, hashlib, os, platform, queue, re, shutil, statistics as st, subprocess as sp, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

import report

H = os.path.dirname(os.path.abspath(__file__))
E = os.environ.get
W = os.path.abspath(E("CMP", H + "/work"))
A = E("CMP_ARCH") or {"x86_64": "x86", "aarch64": "arm"}.get(platform.machine()) or sys.exit(__doc__)
CPUS = ("graniterapids emeraldrapids sapphirerapids icelake-server cascadelake znver5 znver4 znver3 znver2 znver1 "
        "neoverse-v2 neoverse-v1 neoverse-n1").split()
ALGS = E("ALGS", "kem512,kem768,kem1024,dsa44,dsa65,dsa87").split(",")
ORACLE = "awslc"
TLS = "glibc.rtld.optional_static_tls=8000000"
SYM = (r"(keygen|fromseed|import|free|pkof|sign|verify|prep|prepfree|prepverify|expand|xfree|signx|fromseedx|sign1)(44|65|87)"
       r"|kem_(keygen|ek|ekfree|enc|dk|dkfree|dec|dkseed|prep|pfree|penc|enc1|dec1|kgdec)(512|768|1024)"
       r"|plug_ok|sign_expands_each_call|dsa_keygen_random|dsa_sign_random|kem_keygen_random|kem_enc_random|dsa_no_ctx")
failed = []  # what did not fetch, build or pass; the exit status is nonzero if anything is here


def sh(cmd, **k):
    return sp.run(cmd, shell=True, executable="/bin/bash", text=True, **k)


def out(cmd):
    return sh(cmd, capture_output=True).stdout


def rows(name):
    return [[c.strip() for c in l.split("|", 3 if name == "sources.txt" else 2)]
            for l in open(f"{H}/{name}") if l.strip() and l[0] != "#"]


def plugs(names):
    return [x for x in rows("builds.txt") if not names or x[0] in list(names) + ["ours", ORACLE]]


def plug_of(lib):
    return max((p[0] for p in rows("builds.txt") if lib.startswith(p[0])), key=len, default=lib)


def tree_digest(d):
    h = hashlib.sha256()
    for f in sorted(os.path.join(r, f) for r, _, fs in os.walk(d) for f in fs if "/.git/" not in r + "/" and f != ".git"):
        if not os.path.islink(f):
            h.update(f"{os.path.relpath(f, d)} {hashlib.sha256(open(f, 'rb').read()).hexdigest()}\n".encode())
    return h.hexdigest()


def fetch_one(name, url, digest, dst, tmp):
    local = glob.glob(f"{E('SOURCES', '/nonexistent')}/{name}.*")
    if url.startswith("git+") and not local:
        repo, tag = url[4:].split("#")
        sh(f"git clone -q --depth 1 --recurse-submodules --shallow-submodules -b {tag} {repo} {tmp}/t", check=True)
    else:
        f = local[0] if local else f"{tmp}/.archive"
        if not local:
            sh(f"curl -fsSL -o {f} '{url}'", check=True)
        if digest.startswith("file:") and hashlib.sha256(open(f, "rb").read()).hexdigest() != digest[5:]:
            raise ValueError("the archive's SHA-256 differs")
        zipped = open(f, "rb").read(2) == b"PK"
        sh(f"unzip -q {f} -d {tmp}" if zipped else f"tar xf {f} -C {tmp}", check=True)
    (top,) = glob.glob(tmp + "/*")
    sh(f"chmod -R u+w {top}")
    if digest.startswith("tree:") and tree_digest(top) != digest[5:]:
        raise ValueError("the files differ from those timed")
    os.rename(top, dst)
    print("fetched", name)


def fetch(names):
    need = {s for p in plugs(names) for s in p[1].split()}
    for name, _, url, digest in rows("sources.txt"):
        dst = f"{W}/src/{name}"
        if name not in need or os.path.isdir(dst):
            continue
        try:
            os.makedirs(f"{W}/src", exist_ok=True)
            with tempfile.TemporaryDirectory(dir=f"{W}/src") as tmp:
                fetch_one(name, url, digest, dst, tmp)
        except (sp.CalledProcessError, ValueError) as e:
            failed.append(name)
            print(name, "FAILED", e)


def compilers():
    os.makedirs(f"{W}/cc/llvm", exist_ok=True)
    for name, var, found in (("gcc14", "GCC14", "gcc-14 gcc"), ("g++14", "GXX14", "g++-14 g++"),
                             ("gcc15", "GCC15", "gcc-15 gcc-14 gcc"), ("g++15", "GXX15", "g++-15 g++-14 g++"),
                             ("clang22", "CLANG22", "clang-22 clang"), ("clang22++", "CLANGXX22", "clang++-22 clang++")):
        c = E(var) or next((x for x in found.split() if shutil.which(x)), None) or sys.exit("no " + name)
        script(f"{W}/cc/{name}-{A}", f'exec {c} "$@"')
    for t in ("ld.lld", "llvm-ar", "llvm-ranlib", "llvm-nm"):
        c = f"{E('LLVM')}/{t}" if E("LLVM") else shutil.which(t + "-22") or shutil.which(t) or sys.exit("no " + t)
        script(f"{W}/cc/llvm/{t}", f'exec {c} "$@"')
    os.makedirs(f"{W}/bin", exist_ok=True)
    script(f"{W}/bin/plug-link", f'exec python3 {H}/compare.py link "$@"')
    # want NAME[.CPU] ARCH: succeeds if that build is meant for this machine
    script(f"{W}/bin/want", '[ "$2" = "$CMP_ARCH" ] && { [ "${1#*.}" = "$1" ] || [ "${1#*.}" = "$CMP_CPU" ]; }')


def script(path, line):
    open(path, "w").write(f"#!/bin/sh\n{line}\n")
    os.chmod(path, 0o755)


def cpu():
    flag = "-march=native" if A == "x86" else "-mcpu=native"
    c = E("CPU") or re.search(r'"-target-cpu" "([^"]+)"', out(f"{W}/cc/clang22-{A} {flag} -### -x c -c /dev/null 2>&1"))[1]
    if c not in CPUS:
        print(f"no tuned builds for {c}; CPU= takes one of", *CPUS)
    return c if c in CPUS else ""


def link(name, a, *src):
    """Links sources, objects and archives into so/NAME-N.so, exporting the symbols of pq.h alone."""
    cc = E("CC") or f"{W}/cc/gcc14-{a}"
    cxx = E("CXX") or re.sub(r"clang22(?=-\w+$)", "clang22++", re.sub(r"gcc(?=\d+-\w+$)", "g++", cc))
    with tempfile.TemporaryDirectory() as t:
        objs = []
        for i, f in enumerate(src):
            if f.endswith((".c", ".S", ".cc")):
                sh(f"{cxx if f.endswith('cc') else cc} -O2 -fPIC -ffunction-sections {E('CFLAGS', '')} -c -o {t}/{i}.o {f}",
                   check=True)
                f = f"{t}/{i}.o"
            objs.append(f)
        nm = out(f"nm {' '.join(objs)} 2> /dev/null")
        syms = sorted({s for s in re.findall(r" [TDBRC] (\S+)", nm) if re.fullmatch(SYM, s)})
        open(t + "/v", "w").write("{ global: " + "".join(s + "; " for s in syms) + " local: *; };")
        for n in E("LAY", "0123"):
            sh(f"{cxx} -shared -o {W}/so/{name.split('.')[0]}-{n}.so {' '.join('-Wl,-u,' + s for s in syms)} "
               f"-Wl,--start-group {' '.join(objs)} -Wl,--end-group "
               f"-Wl,-S,--gc-sections,-Bsymbolic,-z,defs,-z,noexecstack,--version-script={t}/v,--as-needed "
               f"-static-libstdc++ -static-libgcc {E('LDFLAGS', '')} -ldl -lpthread -lm "
               + (f"-B{W}/cc/llvm -fuse-ld=lld -Wl,--shuffle-sections='*={n}'" if n != "0" else ""), check=True)


def build(names):
    compilers()
    for d in ("so", "build", "log"):
        os.makedirs(f"{W}/{d}", exist_ok=True)
    shutil.rmtree(f"{W}/plugs", ignore_errors=True)
    shutil.copytree(f"{H}/plugs", f"{W}/plugs")
    for p in ("pqb", "diff"):
        sh(f"{W}/cc/gcc14-{A} -O2 -w {H}/{p}.c -o {W}/bin/{p} -ldl -lrt", check=True)
    c = cpu()
    env = dict(os.environ, CMP=W, CMP_ARCH=A, CMP_CPU=c, J=E("J", "4"), PATH=f"{W}/bin:{E('PATH')}")
    env.pop("CPU", None)

    def one(group):
        for name, _, cmd in group:
            for f in glob.glob(f"{W}/so/*.so"):
                if plug_of(os.path.basename(f)) == name:
                    os.remove(f)
            with open(f"{W}/log/{name}.txt", "w") as log:
                pre = f"set -e; S={W}/src A={A} T={c} REPO={os.path.dirname(os.path.dirname(H))}; "
                r = sh(pre + cmd, cwd=f"{W}/plugs/{name}", env=env, stdout=log, stderr=log, stdin=sp.DEVNULL)
            failed.extend([name] * bool(r.returncode))
            made = [l for l in libs([]) if plug_of(l) == name]
            print(name, "built" if r.returncode == 0 else f"FAILED ({log.name})", *made, flush=True)

    groups = {}  # plugs that share a source are built one after another
    for p in plugs(names):
        groups.setdefault((p[1] or p[0]).split()[0], []).append(p)
    list(ThreadPoolExecutor(max(1, os.cpu_count() // 4)).map(one, groups.values()))


def libs(names):
    have = sorted(os.path.basename(f)[:-5] for f in glob.glob(f"{W}/so/*-0.so"))
    return [l for l in have if not names or l in names or plug_of(l) in names or l == "ours"]


def check(names):
    for l in libs(names) + ["ours@" + n for n in E("FORCE", "").split(",") if n]:
        r = out(f"GLIBC_TUNABLES={TLS} {E('EMU', '')} {W}/bin/diff {E('NDIFF', '100')} "
                f"{ORACLE}={W}/so/{ORACLE}-0.so {l}={W}/so/{l.split('@')[0]}-0.so 2>&1")
        print(last := r.strip().splitlines()[-1] if r.strip() else f"{l}: no output")
        failed.extend([l] * (not last.endswith(" 0 mismatches")))


def run(names):
    """Appends to out/ALG-MODE-GROUP-RUN0.txt. NEAR=1 keeps, for each algorithm, the builds near the fastest in out/."""
    intel = "GenuineIntel" in open("/proc/cpuinfo").read()
    cores = queue.Queue()
    for c in E("CORES", str(max(os.sched_getaffinity(0)))).split(","):
        cores.put(c)
    os.makedirs(f"{W}/out", exist_ok=True)
    first = int(E("RUN0", "1"))
    near = report.near(report.cells([f"{W}/out"])) if E("NEAR") else None
    jobs = []
    for alg in ALGS:
        key = {"k": "kem_keygen", "d": "verify"}[alg[0]] + re.sub(r"\D", "", alg)
        have = [l for l in libs(names) if l != "ours" and re.search(f" T {key}\n", out(f"nm -D {W}/so/{l}-0.so"))
                and (near is None or l in near[alg])]
        go = [l for l in have if b"runtime.goexit" in open(f"{W}/so/{l}-0.so", "rb").read()]
        rest = [l for l in have if l not in go]
        groups = [rest[i:i + 14] for i in range(0, len(rest), 14)] + [[l] for l in go]  # one Go runtime per process
        forced = [f"ours@{E('FORCE')}"] if E("FORCE") else []
        jobs += [(alg, m, group + forced) for m in E("MODES", "wcfg") for group in groups or [[]]]

    def one(job):
        (alg, mode, group), core = job, cores.get()
        name = f"{alg}-{mode}-{hashlib.sha256(' '.join(group).encode()).hexdigest()[:6]}-{first}"
        with open(f"{W}/out/{name}.txt", "w") as f:
            for i in range(first, first + int(E("RUNS", "8"))):
                # Fresh copies in each run, since timings can depend on the physical pages that back a file.
                with tempfile.TemporaryDirectory(dir=W) as t:
                    for l in ["ours"] + group:
                        so = f"{W}/so/{l.split('@')[0]}"
                        sh(f"cp --reflink=never {so}-{i % len(glob.glob(so + '-[0-3].so'))}.so {t}/{l}.so", check=True)
                    sh(f"cp --reflink=never {W}/so/{ORACLE}-0.so {t}/.ref.so", check=True)
                    f.write(f"RUN {i}\n")
                    f.flush()
                    r = sh(f"GLIBC_TUNABLES={TLS} REF={t}/.ref.so ORD={i} STK={i * 272 % 4096} ONLY={report.OPS} "
                       f"{'SOLO=1 SOLOMS=10' if intel else ''} taskset -c {core} {W}/bin/pqb "
                       f"{E('REPS', '15')} {E('NMSG', '100')} {mode} {alg} "
                       + " ".join(f"{l}={t}/{l}.so" for l in ["ours"] + group), stdout=f, stderr=sp.STDOUT)
                    failed.extend([f.name] * bool(r.returncode))
        cores.put(core)
        print("timed", alg, mode, *group, flush=True)

    list(ThreadPoolExecutor(cores.qsize()).map(one, jobs))


def table(_):
    print("microseconds, and the other library's time over ours, paired run by run")
    for (_, mode, alg, op), c in report.cells([f"{W}/out"]).items():
        others = sorted((st.median(v), l) for l, v in c["libs"].items())
        print(f"{alg:8}{op:22}{mode:10}{c['us']:9.2f}" + "".join(f"  {l} {x:.2f}" for x, l in others[:int(E("SHOW", "3"))]))


if __name__ == "__main__":
    cmd, *args = sys.argv[1:] or ["help"]
    steps = {"fetch": fetch, "build": build, "check": check, "run": run, "table": table}
    if cmd == "link":
        link(*args)
    elif cmd in steps or cmd == "all":
        for s in steps if cmd == "all" else [cmd]:
            steps[s](args)
        if failed:
            sys.exit("failed: " + " ".join(failed))
    else:
        print(__doc__)
        sys.exit(cmd != "help")
