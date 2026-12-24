"""usage: planted.py OUTDIR PART CRATE
Plants the differences that planted-PART.txt lists, one at a time, and expects replay-PART to refuse each, and to accept the run without it. A line holds, separated
by tabs, the arguments of the example replay_PART of CRATE and then either a file, a text and its replacement,
or the name of a switch in caches.py. The Rust code is changed in a copy, alike for all parties. A Lean file belongs to the Lake
project in the current folder, which is copied too. RUST and LIST name other folders for the Rust code and the list, as note 000008 needs."""
import os, shutil, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); OUT, part, crate = os.path.abspath(sys.argv[1]), *sys.argv[2:4]
RUST, COPY, FILE = os.environ.get("RUST", HERE + "/../../../potluck/rust"), f"{OUT}/planted-{part}", f"{OUT}/planted-{part}.txt"
shutil.copytree(RUST, COPY, dirs_exist_ok=True, ignore=shutil.ignore_patterns("target"), copy_function=shutil.copy)
def refused(args, switch="", program=f"{OUT}/replay-{part}"):
    with open(FILE, "w") as out:
        subprocess.run(["cargo", "run", "-q", "--release", "--target-dir", "target", "-p", crate, "--example", f"replay_{part}", "--", *args.split()],
                       cwd=COPY, stdout=out, stderr=subprocess.DEVNULL, check=True)
    replay = subprocess.run([program, FILE], env=dict(os.environ, MUTANT=switch), capture_output=True, text=True)
    if replay.returncode == 0 and replay.stdout.startswith("ok"): return False
    return replay.returncode == 1 and replay.stdout.startswith("FAIL") or None
controls = set()
for line in open(f"{os.environ.get('LIST', HERE)}/planted-{part}.txt"):
    args, *change = line.rstrip("\n").split("\t")
    if args not in controls:  # the same run without a planted difference
        controls.add(args)
        if refused(args) is not False: sys.exit(f"FAIL    without a planted difference: {args}")
    if len(change) == 1:
        caught, name = refused(args, change[0]), f"Lean, {change[0]}"
    elif change[0].endswith(".lean"):
        path, old, new = change; source = open(path).read(); lean = f"{OUT}/planted-lean"
        assert source.count(old) == 1, old
        shutil.copytree(".", lean, dirs_exist_ok=True, ignore=shutil.ignore_patterns("test"))
        open(f"{lean}/{path}", "w").write(source.replace(old, new))
        subprocess.run(["lake", "-q", "build", f"replay-{part}"], cwd=lean, stdout=subprocess.DEVNULL, check=True)
        caught, name = refused(args, program=f"{lean}/.lake/build/bin/replay-{part}"), f"Lean, {path}: {old} -> {new}"
    else:
        path, old, new = change; path = f"{COPY}/crates/{path}"; source = open(path).read()
        assert source.count(old) == 1, old
        open(path, "w").write(source.replace(old, new))
        try: caught, name = refused(args), f"Rust, {change[0]}: {old} -> {new}"
        finally: open(path, "w").write(source)
    print("refused" if caught else "FAIL   ", name, flush=True)
    if not caught: sys.exit(1)
