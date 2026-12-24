#!/usr/bin/env python3
"""machine-code.py [--write] [--keep FOLDER]  tells whether tests against faults stand in the machine code, on x86-64.

It serves the remarks on compilers in README.md and ../security/README.md. Five tests in two crates read a value again
behind the barrier black_box, and a toy forms one value twice. For each pair below the script builds the library in two
forms of its source (release profile, default features, the flags of .cargo/config.toml) in four ways: by default, with
one codegen unit, and with lto = "fat" into a static library, where the crate is the last one or stands under an empty
one. The static library keeps the tested function and the one that reads its fault flag alone. The script compares the
objects function by function: bytes, names that they call and contents of constants that they read, but for the lines
and columns of panics and the numbers of copies. "same" means that all functions are equal, so that the compiler gives
both forms one program and the test is not in it. "differs" means that a function of the tested module moves. A change
can also move the split into units, and with it other functions.
It needs x86-64 Linux and binutils, and takes about ten minutes on four cores. It compares all but the indented lines
with machine-code.out. The exit code is 1 if a control fails, if a test behind its barrier is gone or, without --write,
if a line differs, and 2 if a change does not apply or does not build."""
import argparse
import concurrent.futures
import difflib
import hashlib
import os
import platform
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

if platform.machine() != "x86_64":
    print("not run: this script needs x86-64", file=sys.stderr)
    sys.exit(3)

# The crate, the file, its module, and the functions that a static library keeps.
CLEAR = "fn() -> Result<(), End> = crate::guard::clear"
LINK = ("moulin-majority-full", "moulin/majority-full/src/link.rs", "moulin_majority_full::link::",
        ["fn(&mut Link) -> Result<(), End> = Link::close", "fn(&mut Link) -> Result<Vec<u8>, End> = Link::commit_last", CLEAR])
SIGNING = ("moulin-majority-full", "moulin/majority-full/src/signing.rs", "moulin_majority_full::signing::",
           ["fn(&mut Attempts, bool, &[u8], &[u8]) -> Result<Signing, End> = Attempts::take", CLEAR])
PROCESS = ("rime-earned", "rime-earned/src/process.rs", "rime_earned::process::",
           ["for<'a> fn(&'a Process, &[u8; SEAT], &Digest, &Account) -> Result<&'a Signer, Abort> = Process::home"])
TOY = ("toy", "experiments/toy/src/lib.rs", "toy::", ["fn(&[u32; 256]) -> Option<u32> = twice"])
TWICE = """use core::hint::black_box;

#[inline(never)]
fn form(a: &[u32; 256]) -> u32 {
    a.iter().fold(0, |sum: u32, x| sum.wrapping_mul(31).wrapping_add(*x) % 8380417)
}

pub fn twice(a: &[u32; 256]) -> Option<u32> {
    let first = form(a);
    let again = black_box(a);
    if first == form(again) { Some(first) } else { None }
}
"""
FAT = {"CARGO_PROFILE_RELEASE_LTO": "fat"}
BUILDS = {"default": {}, "one unit": {"CARGO_PROFILE_RELEASE_CODEGEN_UNITS": "1"}, "fat lto, last crate": FAT, "fat lto, under another crate": FAT}
# The file, the test, the value behind its barrier, and the change that removes the test and keeps the barrier.
TESTS = [
    (LINK, "the closed mode read back", "&*self", ("committed.mode == CLOSED", "true")),
    (LINK, "the empty list of run keys read back", "&*self", ("committed.run_keys.is_empty()", "true")),
    (LINK, "the empty list of seeds read back", "&*self", ("committed.seeds.is_empty()", "true")),
    (SIGNING, "the marks of attempts read back", "&self.attempts",
     ("cleared = cleared && (number >= marks.len() || marks[number].is_none());", "cleared = cleared && number < 256;")),
    (PROCESS, "the name of a key read again", "&s.g.gid",
     ("if *black_box(&s.g.gid) == *gid {", "let _ = black_box(&s.g.gid); if true {")),
    (TOY, "a second forming", "a", ("first == form(again)", "true")),
]
FLAG = ("FOUND.set(true);", "", "moulin/majority-full/src/guard.rs")
# The file, what the forms are, the changes that make each from the source, and the verdict that the pair must give, if any.
# A change names its file if it is another one.
PAIRS = [
    (LINK, "as it is / a comment changed (control)", [], [("/// The party's last message, which has no reply.", "/// The last message.")], "same"),
    (LINK, "as it is / one letter of a string changed (control)", [], [("one entry for each field", "one entry for each fielt")], "differs"),
    (LINK, "as it is / the fault flag never set (control)", [], [FLAG], "differs"),
    (SIGNING, "as it is / the fault flag never set (control)", [], [FLAG], "differs"),
    (PROCESS, "as it is / a comment changed (control)", [], [("/// The seat of a held key, which each of its states keeps.", "/// The seat.")], "same"),
]
for place, what, value, removed in TESTS:
    bare = ("black_box(%s)" % value, "(%s)" % value)
    PAIRS.append((place, what + ": as it is / test removed", [], [removed], "differs"))
    PAIRS.append((place, what + ": barrier removed / barrier and test removed", [bare], [removed, bare], None))

given = argparse.ArgumentParser()
given.add_argument("--write", action="store_true")
given.add_argument("--keep")
args = given.parse_args()
code = Path(__file__).resolve().parents[1]
if args.keep:
    work = Path(args.keep).resolve()
else:
    # Cargo obeys .cargo/config.toml in each folder above a build, so the work lies where no other user can write.
    cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "threshold-ml-dsa"
    cache.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="machine-code-", dir=cache))


def text_at(data, at):
    return data[at : data.index(0, at)].decode()


class Object:
    """The sections, symbols and relocations of one ELF object."""

    def __init__(self, data):
        (table,), (count, names) = struct.unpack_from("<Q", data, 0x28), struct.unpack_from("<HH", data, 0x3C)
        assert count > 0
        heads = [struct.unpack_from("<IIQQQQIIQQ", data, table + 64 * i) for i in range(count)]
        self.body = [bytes(h[5]) if h[1] == 8 else data[h[4] : h[4] + h[5]] for h in heads]
        self.name = [text_at(self.body[names], h[0]) for h in heads]
        self.flags, self.entry = [h[2] for h in heads], [h[9] for h in heads]
        self.symbols, self.moves = [], {}
        for h, body in zip(heads, self.body):
            if h[1] == 2:
                self.symbols = [(text_at(self.body[h[6]], s[0]), s[3], s[4]) for s in struct.iter_unpack("<IBBHQQ", body)]
            if h[1] == 4:
                self.moves[h[7]] = list(struct.iter_unpack("<QIIq", body))


def plain(name):
    """The name of a function, without the kind of its section and the suffixes that number its unit or its copy."""
    return re.sub(r"^\.text\.(unlikely\.|startup\.)?|(?<=\w)(\.llvm)?\.\d+$", "", name)


def functions(library):
    """Maps each function of a library to the digests and sizes of its copies."""
    data, at, objects = library.read_bytes(), 8, []
    while at < len(data):
        size = int(data[at + 48 : at + 58])
        if data[at + 60 : at + 64] == b"\x7fELF":
            objects.append(Object(data[at + 60 : at + 60 + size]))
        at += 60 + size + size % 2
    home = {s[0]: (o, s) for o in objects for s in o.symbols if s[0] and 0 < s[1] < len(o.name) and not s[0].startswith(".L")}

    def target(o, symbol, kind, more, above):
        if symbol[1] == 0 and symbol[0] in home:
            o, symbol = home[symbol[0]]
        name, section, value = symbol
        if not 0 < section < len(o.name):
            return plain(name), more
        if o.flags[section] & 4:
            return plain(o.name[section]), value + more
        if o.flags[section] & 0x10:
            # Constants of many functions share such a section, so the entry alone counts.
            if not name:
                assert kind == 1, "a section of merged constants is named with no entry"
                value, more = more, 0
            end = o.body[section].index(0, value) if o.flags[section] & 0x20 else value + o.entry[section]
            return o.body[section][value:end], more
        return digest(o, section, above), value + more

    def digest(o, section, above=()):
        if (o, section) in above:
            return "itself"
        body, moves = o.body[section], o.moves.get(section, [])
        moves = [(at, kind, target(o, o.symbols[s], kind, more, (*above, (o, section)))) for at, kind, s, more in moves]
        # The place of a panic is the name of a file, its length, a line and a column.
        if len(body) == 24 and len(moves) == 1 and moves[0][2][0][-3:] == b".rs":
            body = body[:16]
        return hashlib.sha256(body + repr(moves).encode()).hexdigest()

    found = {}
    for o in objects:
        for i, name in enumerate(o.name):
            if o.flags[i] & 4 and o.body[i]:
                found.setdefault(plain(name), set()).add((digest(o, i), len(o.body[i])))
    return found


def readable(name):
    text = subprocess.run(["c++filt", plain(name)], capture_output=True, text=True, check=True).stdout
    return re.sub(r"\[[0-9a-f]+\]", "", text.strip())


def lay(top, crate, needs):
    """Lays the manifest of a small crate among the experiments, and gives the path of its source."""
    home = top / "code/experiments" / crate
    (home / "src").mkdir(parents=True, exist_ok=True)
    (home / "Cargo.toml").write_text('[package]\nname = "%s"\nedition = "2024"\n[dependencies]\n%s\n' % (crate, needs))
    return home / "src/lib.rs"


def builds(way):
    """The functions of each form in this way of building."""
    top = work / re.sub(r"\W+", "-", way)
    shutil.rmtree(top / "code", ignore_errors=True)
    shutil.copytree(code, top / "code", ignore=shutil.ignore_patterns("target", "calc", ".git"))
    env = {k: v for k, v in os.environ.items() if not re.match("RUSTFLAGS|CARGO_(ENCODED_RUSTFLAGS|PROFILE_RELEASE|TERM_QUIET)", k)}
    env.update(BUILDS[way], CARGO_TARGET_DIR=str(top / "target"), CARGO_BUILD_BUILD_DIR=str(top / "target"))
    linked = "CARGO_PROFILE_RELEASE_LTO" in env
    found = {}
    for (crate, file, _, kept), _, *forms, _ in PAIRS:
        for form in map(tuple, forms):
            if (file, form) in found:
                continue
            texts = {file: TWICE if crate == "toy" else (code / file).read_text()}
            for old, new, *other in form:
                name = other[0] if other else file
                text = texts.get(name) or (code / name).read_text()
                if text.count(old) != 1:
                    return "the change does not apply to %s: %s" % (name, old)
                texts[name] = text.replace(old, new)
            texts[file] += "".join("#[used]\nstatic UNDER_TEST_%d: %s;\n" % x for x in enumerate(kept)) * linked
            if crate == "toy":
                lay(top, "toy", "")
            for name, text in texts.items():
                (top / "code" / name).write_text(text)
            last, line = crate, ["--locked"] * (crate != "toy")
            if "another" in way:
                last, line = "above", []
                lay(top, last, '%s = { path = "../../%s" }' % (crate, file.split("/src/")[0])).write_text("use %s as _;\n" % crate.replace("-", "_"))
            line = ["cargo", "rustc", *line, "--release", "--lib", "-p", last, *["--crate-type=staticlib"] * linked]
            run = subprocess.run(line, cwd=top / "code", env=env, capture_output=True, text=True)
            if run.returncode or "Compiling " + crate not in run.stderr:
                return "no new build of %s\n%s" % (crate, run.stderr[-2000:])
            library = top / "target/release" / ("lib%s.%s" % (last.replace("-", "_"), "a" if linked else "rlib"))
            found[file, form] = functions(library)
            for name in texts.keys() - {TOY[1]}:
                shutil.copyfile(code / name, top / "code" / name)
    return found


with concurrent.futures.ThreadPoolExecutor(4) as pool:
    built = dict(zip(BUILDS, pool.map(builds, BUILDS)))
if not args.keep:
    shutil.rmtree(work)
if failed := [b for b in built.values() if isinstance(b, str)]:
    print(*failed, sep="\n", file=sys.stderr)
    sys.exit(2)
version = subprocess.run(["rustc", "-V"], cwd=code, capture_output=True, text=True).stdout.split()[1]
out, bad = ["python3 tools/machine-code.py", "rustc %s, x86-64" % version], False
for (crate, file, module, _), what, one, two, must in PAIRS:
    out.append("%s, %s" % ("the toy of this script" if crate == "toy" else file, what))
    for way, found in built.items():
        a, b = found[file, tuple(one)], found[file, tuple(two)]
        moved = {readable(name): name for name in sorted(a.keys() | b.keys()) if a.get(name) != b.get(name)}
        near = [name for name in moved if module in name]
        verdict = "differs" if near else "differs in other modules alone" if moved else "same"
        bad |= must not in (None, verdict)
        out.append("  %s: %s%s" % (way, verdict, "" if must in (None, verdict) else ", which FAILS"))
        out.append("      %d functions, %d move in other modules" % (len(a), len(moved) - len(near)))
        for name in near:
            sizes = [" ".join(map(str, sorted(size for _, size in x.get(moved[name], [])))) or "none" for x in (a, b)]
            out.append("      %s, bytes %s / %s" % (name, *sizes))
print("\n".join(out))
stored = code / "tools/machine-code.out"
old = stored.read_text().splitlines() if stored.is_file() else []
compared = [[line for line in x if not line.startswith("      ")] for x in (old, out)]
if compared[0] != compared[1]:
    print(*difflib.unified_diff(*compared, "expected", "printed", lineterm="", n=1), sep="\n")
if args.write and not bad:
    stored.write_text("\n".join(out) + "\n")
sys.exit(1 if bad or compared[0] != compared[1] and not args.write else 0)
