#!/usr/bin/env python3
"""reference.py [NAME...]  runs the second programs against the files that the Rust tests read,
and the programs beside specifications that have no crate against their own vectors.

A row of the table gives a name, a kind, the folder of the run, a file and the arguments of python3. The kinds are:
  judges  the program compares the file itself, and exits 0 if all lines agree
  prints  the program prints the file
  writes  the program writes the file again, up to white space
  holds   the program prints values that tests in the file hold as literals: each line must stand there as words in a row
  tests   unit tests, which read no file
All programs run in a copy of the note. As a control, a program that judges runs again with one digit of its file
changed, and of no other file, and must then fail, and so must printed lines with a changed digit. The other files are
compared here, as whole texts. A row may name several files, with commas or with *, and each has its own control.
Where a program forms a part of a file, FILE@WORD keeps the changed digit to lines that begin with WORD.
Left out are common/mldsa/vectors/make.py (needs outside files), glaze/core/tests/precision.py (reads a Rust test's output,
so check.sh runs it with the crate glaze) and most of calc/.
The packages are those of calc/requirements.txt, and code/moulin/unaided/reference needs cc, a hashlib on OpenSSL 3 and 18 GB for the three rows on whole blocks side by side.
The row helped-far runs four processes and needs about 4 GB. The row centred-c needs cc and runs four processes.
The rows on majority Moulin need Go 1.27, and those on Moraine need cargo.
Exit 0: all pass. Exit 1: a row fails. Exit 3: a row could not run.
"""
import os
import queue
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

TABLE = """
sponge          holds  code/common/mldsa/vectors    code/common/mldsa/tests/sponge.rs             sponge.py sponge
sponge-majority holds  code/common/mldsa/vectors    code/moulin/majority-full/src/tests.rs        sponge.py samples
composite       prints commonware/handshake/vectors commonware/handshake/vectors/composite.txt    composite.py
graupel         judges code/graupel/core/reference  code/graupel/core/vectors/*.txt,code/graupel/fhe/vectors/parts.txt,code/graupel/fhe/vectors/readouts.txt all.py --lines FILE
graupel-keygen  judges code/graupel/keygen/reference code/graupel/keygen/vectors/parts.txt        check.py FILE
graupel-reshare judges code/calc/graupel            code/graupel/reshare/vectors/parts.txt        reshare_vectors.py
graupel-row-errors holds code                       code/graupel/keygen/src/draws.rs              tools/calc_values.py row-errors
whiteout-helped     judges specs/reference              specs/reference/whiteout_helped_vectors.txt       whiteout_helped.py
large-engine    judges specs/reference              code/large-engine/vectors/steps.txt         large_engine.py FILE
large-engine-edges judges specs/reference           code/large-engine/vectors/steps-edges.txt   large_engine.py FILE
large-engine-refused judges specs/reference         code/large-engine/vectors/steps-refused.txt large_engine.py FILE
nilas          judges specs/reference              code/nilas/vectors/nilas.txt                nilas.py FILE
flurry          judges specs/reference              specs/reference/flurry_vectors.txt          flurry.py FILE
own-key-timelock judges specs/reference             code/own-key-timelock/vectors/*.txt           own_key_timelock.py FILE
glaze-exact     prints code/calc/variants            code/glaze/core/vectors/exact.txt             glaze_tables.py points
glaze-centred   judges code/glaze/core/reference    specs/glaze-centred.md                        printed.py FILE
centred-c       judges code/glaze/core/reference    specs/glaze-centred.md@C,specs/glaze-centred.md@112,specs/glaze-centred.md@pd check.py FILE
glaze-joined    judges specs/reference              code/glaze/joined/vectors/glaze-joined.txt    glaze_joined.py FILE
glaze-squares   judges specs/reference              code/glaze/joined/vectors/glaze-squares.txt   glaze_squares.py FILE
glaze-joined-bound judges specs/reference           code/glaze/joined/vectors/glaze-joined-bound.txt glaze_joined_bound.py FILE
glaze-joined-late judges specs/reference            code/glaze/joined/vectors/glaze-joined-late.txt glaze_joined_late.py FILE
glaze-wide      judges specs/reference              code/glaze/joined/vectors/glaze-joined-wide.txt glaze_joined.py FILE
glaze-groups    judges specs/reference              code/glaze/groups/vectors/glaze-groups.txt    glaze_groups.py FILE
glaze-tossed    judges specs/reference              code/glaze/joined/vectors/glaze-tossed.txt    glaze_tossed.py FILE
lasting-arithmetic judges code/glaze/lasting/reference code/glaze/lasting/vectors/arithmetic.txt  check.py FILE
lasting-columns judges code/glaze/lasting/reference code/glaze/lasting/vectors/columns.txt        check.py FILE
lasting-session judges code/glaze/lasting/reference code/glaze/lasting/vectors/session.txt        check.py FILE
lasting-coins   judges code/glaze/lasting/reference code/glaze/lasting/vectors/coins.txt          check.py FILE
lasting-transfers judges code/glaze/lasting/reference code/glaze/lasting/vectors/transfers.txt    set_up.py FILE
lasting-setup   judges code/glaze/lasting/reference code/glaze/lasting/vectors/setup.txt          set_up.py FILE
levers-ring     judges code/glaze/lasting-levers/reference code/glaze/lasting-levers/vectors/ring.txt check.py FILE
levers-coins    judges code/glaze/lasting-levers/reference code/glaze/lasting-levers/vectors/coins.txt check.py FILE
samples-arithmetic judges code/glaze/lasting-samples/reference code/glaze/lasting-samples/vectors/arithmetic.txt check.py FILE
samples-samples judges code/glaze/lasting-samples/reference code/glaze/lasting-samples/vectors/samples.txt check.py FILE
samples-setup   judges code/glaze/lasting-samples/reference code/glaze/lasting-samples/vectors/setup.txt stores.py FILE
samples-relation judges code/glaze/lasting-samples/reference code/glaze/lasting-samples/vectors/relation.txt score.py FILE
joined-runs     judges code/glaze/joined/reference  code/glaze/joined/vectors/glaze-joined.txt    runs.py FILE
tossed-runs     judges code/glaze/joined/reference  code/glaze/joined/vectors/glaze-tossed.txt    runs.py FILE
lasting-relation judges code/glaze/lasting/reference code/glaze/lasting/vectors/relation.txt      blocks.py FILE
lasting-signing judges code/glaze/lasting/reference code/glaze/lasting/vectors/signing.txt        blocks.py FILE
levers-session  judges code/glaze/lasting-levers/reference code/glaze/lasting-levers/vectors/session.txt runs.py FILE
levers-signing  judges code/glaze/lasting-levers/reference code/glaze/lasting-levers/vectors/signing.txt runs.py FILE
glaze-helped    judges specs/reference              code/glaze/helped/vectors/steps.txt         glaze_helped.py FILE
glaze-ahead     judges specs/reference              code/glaze/helped/vectors/ahead-steps.txt   glaze_helped_ahead.py FILE
helped-runs     judges code/glaze/helped/reference  code/glaze/helped/vectors/runs.txt          check.py FILE
helped-ahead    judges code/glaze/helped/reference  code/glaze/helped/vectors/ahead.txt         check.py FILE
helped-ahead-steps judges code/glaze/helped/reference code/glaze/helped/vectors/ahead-steps.txt check.py FILE
helped-dealt    judges code/glaze/helped/reference  code/glaze/helped/vectors/dealt.txt         check.py FILE
helped-far      judges code/glaze/helped/reference  code/glaze/helped/vectors/far.txt           check.py FILE
shared-engine   judges code/glaze/helped/reference  code/glaze/shared/vectors/engine.txt        check.py FILE
shared-runs     judges code/glaze/shared/reference  code/glaze/shared/vectors/runs.txt          runs.py FILE
shared-bound    judges code/glaze/shared/reference  code/glaze/shared/vectors/bound.txt         runs.py FILE
shared-late     judges code/glaze/shared/reference  code/glaze/shared/vectors/late.txt          runs.py FILE
shared-bound-keys judges code/glaze/shared/reference  code/glaze/shared/vectors/bound-keys.txt    runs.py FILE
shared-far      judges code/glaze/shared/reference  code/glaze/shared/vectors/far.txt           runs.py FILE
seed-engine     judges specs/reference              code/seed-engine/vectors/steps.txt          seed_engine.py FILE
seed-engine-sealed judges specs/reference           code/seed-engine/vectors/steps-sealed.txt   seed_engine.py FILE
seed-engine-whitened judges specs/reference         code/seed-engine/vectors/steps-whitened.txt seed_engine.py FILE
seed-engine-edges judges specs/reference            code/seed-engine/vectors/steps-edges.txt    seed_engine.py FILE
seed-engine-refused judges specs/reference          code/seed-engine/vectors/steps-refused.txt  seed_engine.py FILE
rime            judges code/rime/reference          code/rime/vectors/*.jsonl vectors.py check
rime-tests      tests  code/rime/reference          -                                             -m unittest
rime-narrow     holds  code/rime/reference          code/rime/src/narrow.rs                       pins.py narrow
rime-shaped     holds  code/rime/reference          code/rime/src/shaped/tests.rs                 pins.py shaped
rime-clear      holds  code/rime/reference          code/rime/src/clear/tests.rs                  pins.py clear
gauss-tables    prints code/common/gauss/vectors    code/common/gauss/vectors/tables.txt          make.py tables
gauss-ties      prints code/common/gauss/vectors    code/common/gauss/vectors/ties.txt            make.py ties
gauss-draws     prints code/common/gauss/vectors    code/common/gauss/vectors/draws.txt           make.py draws
rime-capped     judges specs/reference/rime-capped  specs/reference/rime-capped/vectors/*.txt check.py FILE
rime-capped-any judges specs/reference/rime-capped-any specs/reference/rime-capped-any/vectors/*.txt check.py FILE
rime-earned     judges code/rime-earned/reference   code/rime-earned/vectors/*.txt check.py FILE
rime-wider-rows holds code/rime-wider/vectors       code/rime-wider/src/params.rs                 pins.py rows
rime-wider-family holds code/rime-wider/vectors     code/rime-wider/src/tests.rs pins.py family
all-live-rows   holds  code/all-live/vectors        code/all-live/tests/unit/signer.rs            pins.py
ogive      judges code/ogive/reference    code/ogive/vectors/steps.txt             check.py FILE
ogive-keys judges code/ogive/reference    code/ogive/vectors/keys.txt              check.py FILE
ogive-runs judges code/ogive/reference    code/ogive/vectors/runs.txt              check.py FILE
ogive-late judges code/ogive/reference    code/ogive/vectors/late.txt              check.py FILE
ogive-refusals judges code/ogive/reference code/ogive/vectors/refusals.txt         check.py FILE
ogive-rows judges code/ogive/reference    code/ogive/vectors/rows.txt              check.py FILE
ogive-kits judges code/ogive/reference    code/ogive/vectors/kits.txt              check.py FILE
ogive-round judges code/ogive/reference    code/ogive/vectors/round.txt             check.py FILE
ogive-score judges code/ogive/reference   code/ogive/vectors/score.txt             check.py FILE
ogive-tests tests code/ogive/reference    -                                             -m unittest
ogive-kits-script prints code/ogive/reference code/ogive/vectors/kits.txt           pins.py kits
ogive-making holds code/ogive/reference   code/ogive/src/making/tests.rs           pins.py making
quorum-lock     judges code                         code/quorum-lock/vectors/quorum-lock.txt      quorum-lock/reference/lock.py
offset-choice   prints code/moulin/core/vectors      code/moulin/core/vectors/pick.txt              make.py
signs-on-lines  prints code/moulin/lines/vectors     code/moulin/lines/vectors/lines.txt            make.py
moulin-core-pins holds code/moulin/unaided/reference code/moulin/core/src/field/tests.rs,code/moulin/core/src/gauss/tests.rs,code/moulin/core/src/hash/tests.rs,code/moulin/core/src/shamir/tests.rs,code/moulin/core/src/statistic/tests.rs,code/moulin/core/src/hadamard/tests.rs,code/moulin/core/src/ntt/tests.rs,code/moulin/core/src/pick/tests.rs,code/moulin/core/src/params/tests.rs,code/moulin/core/src/gauss/tables.rs pins.py FILE
moulin-layout-pins holds code/moulin/unaided/reference code/moulin/unaided/src/placement/tests.rs,code/moulin/block/vectors/block.txt pins.py FILE
moulin-rate-pins holds code/moulin/unaided/reference code/moulin/block/tests/sign.rs pins.py FILE
moulin-counts   holds code/moulin/majority/reference code/moulin/majority/tests/costs.rs,code/moulin/helped/tests/costs.rs counts.py FILE
moulin-engine   judges code/moulin/unaided/reference      code/moulin/mpc/vectors/engine.txt             check.py FILE
moulin-engine-run judges code/moulin/unaided/reference      code/moulin/mpc/vectors/engine-run.txt         check.py FILE
moulin-engine-long judges code/moulin/unaided/reference      code/moulin/mpc/vectors/engine-run-long.txt    check.py FILE
moulin-engine-carried judges code/moulin/unaided/reference      code/moulin/mpc/vectors/engine-carried.txt     check.py FILE
moulin-layouts  judges code/moulin/unaided/reference      code/moulin/unaided/vectors/layouts.txt             check.py FILE
moulin-programs judges code/moulin/unaided/reference      code/moulin/unaided/vectors/programs.txt            check.py FILE
moulin-sessions judges code/moulin/unaided/reference      code/moulin/unaided/vectors/sessions.txt            check.py FILE
moulin-runs     judges code/moulin/unaided/reference      code/moulin/unaided/vectors/runs.txt                check.py FILE
moulin-varied   judges code/moulin/unaided/reference      code/moulin/unaided/vectors/varied-run.txt          check.py FILE
moulin-lattice  judges code/moulin/unaided/reference      code/moulin/unaided/vectors/lattice-run.txt         check.py FILE
moulin-carried  judges code/moulin/unaided/reference      code/moulin/unaided/vectors/carried-run.txt         check.py FILE
moulin-block    judges code/moulin/unaided/reference      code/moulin/block/vectors/block.txt            check.py FILE
moulin-block-run judges code/moulin/unaided/reference      code/moulin/block/vectors/run.txt              check.py FILE
moulin-block-wide judges code/moulin/unaided/reference      code/moulin/block/vectors/wide-run.txt         check.py FILE
moulin-block-lattice judges code/moulin/unaided/reference      code/moulin/block/vectors/lattice-run.txt      check.py FILE
moraine-flat judges code code/aggregate/flat-verify/vectors/*digest*.txt,code/aggregate/flat-verify/vectors/unrounded.txt,code/aggregate/flat-verify-203/vectors/*.txt,code/aggregate/flat-verify-registered/vectors/*.txt tools/cargo_test.py aggregate-flat-reference vectors
moraine-variants judges code code/aggregate/vectors/data/ring/cases.json,code/aggregate/vectors/data/tree/cases.json,code/aggregate/vectors/data/level3/cases.json,code/aggregate/vectors/data/any-keys/cases.json tools/cargo_test.py aggregate-variants-reference cases
majority-messages judges code/moulin/majority/reference code/moulin/majority/vectors/messages.txt check.py FILE
majority-messages-sealed judges code/moulin/majority/reference code/moulin/majority/vectors/messages-sealed.txt check.py FILE
majority-runs judges code/moulin/majority/reference code/moulin/majority/vectors/runs.txt check.py FILE
majority-sealed judges code/moulin/majority/reference code/moulin/majority/vectors/sealed.txt check.py FILE
majority-refusals judges code/moulin/majority/reference code/moulin/majority/vectors/refusals.txt check.py FILE
majority-ends judges code/moulin/majority/reference code/moulin/majority/vectors/ends.txt check.py FILE
majority-key-file judges code/moulin/majority/reference code/moulin/majority/vectors/key-file.txt check.py FILE
moulin-helped-runs judges code/moulin/majority/reference code/moulin/helped/vectors/runs.txt check.py FILE
moulin-helped-sealed judges code/moulin/majority/reference code/moulin/helped/vectors/sealed.txt check.py FILE
moulin-helped-key-file judges code/moulin/majority/reference code/moulin/helped/vectors/key-file.txt check.py FILE
moulin-helped-wide judges code/moulin/majority/reference code/moulin/helped/vectors/wide.txt check.py FILE
glaze-latent    prints code/glaze/shared            code/glaze/shared/vectors/latent.txt          tests/latent_points.py
glaze-shape     prints code/glaze/shared            code/glaze/shared/vectors/shape.txt           tests/shape_points.py
pingo-rows      holds  specs/reference              code/glaze/shared/src/shape.rs                pingo_sums.py rows
pingo-constants holds  specs/reference              code/glaze/shared/src/relation.rs             pingo_sums.py constants
pingo-claim     holds  code/glaze/shared/reference  code/glaze/shared/src/relation.rs             pins.py claim
pingo-late-claim holds code/glaze/shared/reference  code/glaze/shared/src/relation/late.rs        pins.py late
pingo-squares   holds  code/glaze/shared/reference  code/glaze/shared/src/squares.rs              pins.py squares
serac-tables    prints code/serac/vectors code/serac/src/tables/data.rs       make.py
frazil-tables   prints code/frazil/vectors code/frazil/src/tables/data.rs     make.py
frazil-deeper   prints code/frazil/vectors code/frazil/src/tables/deeper.rs   levers.py
frazil-chains   holds  code                         code/frazil/src/commit.rs                     tools/calc_values.py chains
cores-carries   holds  code                         code/nunatak-cores/src/circuit/tests.rs       tools/calc_values.py carries
cores-attempts  holds  code                         code/nunatak-cores/tests/public.rs            tools/calc_values.py attempts
"""
NOTE = Path(__file__).resolve().parents[2]
OUTSIDE = "Cryptodome|cryptography|mpmath|numba|numpy|scipy|sympy"  # the packages whose lack stops a row
LIMIT = 3600 * max(1, 8 // (os.cpu_count() or 1))  # seconds for one run
WORKERS = max(1, int(os.environ.get("JOBS") or min(8, os.cpu_count() or 1)) // 2)
DONE, SPARE = {}, queue.SimpleQueue()  # runs on the true files by their command, and the free copies for controls


def changed(text, start=""):
    """The text with another last digit in its last long number, outside comments, lines that some programs do not form and
    refused messages, which stay refused when they change."""
    lines = text.split("\n")
    for pattern in (r"[0-9a-f]{8,}", r"[0-9]+"):
        for i in reversed(range(len(lines))):
            found = list(re.finditer(pattern, lines[i]))
            refused = re.search(r' (nothing|ends|complaint:[0-9]+)( |$)|"verdict": "(?!accept)', lines[i])
            if found and not refused and lines[i].startswith(start) and not lines[i].startswith(("#", "//", "transcript", "last view")):
                at = found[-1].end() - 1
                lines[i] = lines[i][:at] + ("1" if lines[i][at] == "0" else "0") + lines[i][at + 1 :]
                return "\n".join(lines)
    raise ValueError("no number to change")


def held(lines, text):
    """Whether each line stands in the text as words in a row, where numbers lose their underscores and keep their signs."""
    words = lambda part: " %s " % " ".join(re.findall(r"-?[0-9A-Za-z]+", part.replace("_", "")))
    return bool(lines.strip()) and all(words(line) in words(text) for line in lines.splitlines())


def run(tree, folder, file, words, cache):
    """Runs a program. A command on the true files runs once, also if it judges several."""
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONHASHSEED="0", OMP_NUM_THREADS="1", NUMBA_CACHE_DIR=cache)
    if folder.startswith("code/calc"):
        env["PYTHONPATH"] = str(tree / "code/calc")  # as calc/run.py sets it
    words = [str(tree / file) if w == "FILE" else w for w in words]
    lock, kept = DONE.setdefault((folder, *words), (threading.Lock(), [])) if tree.name == "true" else (threading.Lock(), [])
    with lock:
        if not kept:
            kept.append(subprocess.run([sys.executable, *words], cwd=tree / folder, env=env, capture_output=True, text=True, timeout=LIMIT))
    return kept[0]


def control(folder, file, start, words, cache):
    """Whether the program fails in a copy in which this file alone is changed."""
    tree, text = SPARE.get(), (NOTE / file).read_text()
    try:
        (tree / file).unlink()  # The copies share their files by hard links.
        (tree / file).write_text(changed(text, start))
        return run(tree, folder, file, words, cache).returncode != 0
    finally:
        (tree / file).write_text(text)
        SPARE.put(tree)


def each_file(name, kind, folder, files, *words):
    """The rows for the single files of a row."""
    listed = [f for x in files.split(",") for f in (sorted(str(y.relative_to(NOTE)) for y in NOTE.glob(x)) if "*" in x else []) or [x]]
    return [[name if len(listed) == 1 else f"{name} {os.path.relpath(f, os.path.commonpath(listed))}", kind, folder, f, *words] for f in listed]


def judge(work, name, kind, folder, file, *words):
    """Gives pass, FAIL or not run, with a reason."""
    file, _, start = file.partition("@")
    if not (NOTE / (folder if kind == "tests" else file)).exists():
        return "not run", "its files are not in this tree"
    kept = (NOTE / file).read_text() if kind != "tests" else ""
    try:
        done = run(work / "true", folder, file, words, str(work / "cache"))
        missing = re.search(r"No module named '(%s)\b.*|cannot import name \S+ from '(%s)\b.*|No such file or directory: '(cc|go|cargo|openssl)'|requires go >= \S+|unsupported hash type KECCAK-KMAC-256" % (OUTSIDE, OUTSIDE), done.stdout + done.stderr)
        if done.returncode != 0 and missing:
            return "not run", missing[0]
        if done.returncode != 0:
            return "FAIL", (done.stdout + done.stderr)[-600:]
        if kind == "tests":
            return ("pass", "") if re.search(r"^Ran [1-9]", done.stderr, re.M) else ("FAIL", "no test ran")
        if kind == "judges":
            seen = control(folder, file, start, words, str(work / "cache"))
            return ("pass", "") if seen else ("FAIL", "the changed digit was not seen")
    except subprocess.TimeoutExpired:
        return "FAIL", f"stopped after {LIMIT} s"
    if kind == "holds":
        if not held(done.stdout, kept):
            return "FAIL", "a printed line does not stand in the file"
        return ("FAIL", "the changed digit was not seen") if held(changed(done.stdout), kept) else ("pass", "")
    made = done.stdout if kind == "prints" else (work / "true" / file).read_text()
    form = (lambda text: text) if kind == "prints" else (lambda text: "".join(text.split()).replace(",]", "]"))
    return ("pass", "") if form(made) == form(kept) else ("FAIL", "the program gives another text")


def main():
    rows = [line.split() for line in TABLE.strip().splitlines()]
    for name in set(sys.argv[1:]) - {row[0] for row in rows}:
        print(f"no row is named {name}")
        return 2
    rows = [one for row in rows if row[0] in sys.argv[1:] or not sys.argv[1:] for one in each_file(*row)]
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        for part in ("code", "commonware", "specs", "proofs"):
            shutil.copytree(NOTE / part, work / "true" / part, ignore=shutil.ignore_patterns("target", "__pycache__"))
        for k in range(min(WORKERS, sum(row[1] == "judges" for row in rows))):
            SPARE.put(shutil.copytree(work / "true", work / f"changed-{k}", copy_function=os.link))
        for _, kind, _, file, *_ in (row for row in rows if (NOTE / row[3]).exists()):
            if kind == "writes":
                (work / "true" / file).unlink()
                (work / "true" / file).write_text("")

        def timed(row):
            start = time.time()
            return (*judge(work, *row), time.time() - start)

        verdicts = []
        with ThreadPoolExecutor(WORKERS) as pool:
            for row, (verdict, why, took) in zip(rows, pool.map(timed, rows)):
                verdicts.append(verdict)
                print(f"{row[0]:18} {verdict:8} {took:5.0f} s", flush=True)
                if why:
                    print("    " + why.replace("\n", "\n    "), flush=True)
    print(f"{verdicts.count('pass')} passed, {verdicts.count('FAIL')} failed, {verdicts.count('not run')} not run")
    return 1 if "FAIL" in verdicts else 3 if "not run" in verdicts else 0


if __name__ == "__main__":
    sys.exit(main())
