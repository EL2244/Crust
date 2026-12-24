#!/usr/bin/env python3
"""mutants-short.py [--jobs J] [--width W] [--memory GB] [--only PATTERN] [--check] [CRATE...]  runs the lists of mutants.py in a shorter way, and keeps the verdicts.

Each row of tools/mutant-lists.tsv names a crate, one or more top modules, a list, and the count and seed of seeded edits
(CRATE:MODULE draws these from the files of one translation). The mutants come from mutants.py, and so do the verdicts
killed (a proof under one of the tops fails), survived, void, same and stopped (a proof ends at a limit: 900 s,
12 GB, or Lean's own on steps and depth). A mutant
that breaks no proof under its tops is tried on the other modules that TOPS.txt names in the folders of the crate's tops,
and a failure there has the verdict further. The verdicts go to runs/mutants.txt of each crate, with the module that fails
and a mark of what the verdict read: the mutant, the version of Lean, and the Lean text of this note, without comments, that
the proofs see. If a module fails, these are its own text and, below it, all but the theorems with no attribute, of which
the mark holds the statements of those that a module names in itself or below. If none fails, each module between the crate's translations and
these tops is read in this way, and the translations alone for the verdicts same and void. A verdict whose mark stands is kept. --check runs nothing. It counts the verdicts, names the wrong
ones, and counts by list those that are missing or do not stand. A seeded edit may end as further, and as survived if
tools/mutants-survived.tsv names it with the reason; a row of that file that no such verdict meets is wrong. The marks read no Rust source, so they count for a crate
on which translate.sh --check passes.

Charon reads each mutant whole, for each translation of the crate. A translation whose file from Charon moved only in the
places and quoted texts of its items keeps the output of Aeneas. From here there are two ways, and both end at the first
error. The long way gives Aeneas the whole file, and builds each module under the tops that imports a changed one. The
short way serves mutants marked kill, and gives the verdict killed, stopped at a limit of Lean, or none.
 1. If no type or signature moves, Aeneas gets the bodies of the changed functions alone, where the same cut of the
    unchanged file gives the text of the whole translation.
 2. The changed modules are built, then the module that the last report names, then the proofs that name a constant that
    moved, up to 40 builds. A module between keeps its compiled file, unless it declares a name under a constant that
    moved or names one whose type moved. A failure that speaks of files or of the kernel does not count.
One mutant in 50, drawn by a hash of its name, goes the long way in any case, with Aeneas on all translations and first
under the module that failed. The way is printed as differs if this overturns a verdict killed. Two controls must pass in the same
set-up, or the verdict is unjudged: the translations of the unchanged crate are those of the tree, and the module that is
named as failing builds unchanged.

On the long way a job builds W modules at a time. All jobs together plan with GB of memory. Lake builds the tops and names the compiled files. If LEAN_PATH is set, the
files that it names are taken to be those of the tree. LEAN_TIES names the folder lean/ties, LEAN, CHARON and AENEAS the
programs, and MUTANTS_WORK a folder for the work. If CHARON_DRIVER names charon-driver, cargo calls it as charon does, but
builds the crates below only once."""
import argparse
import collections
import concurrent.futures
import contextlib
import fcntl
import functools
import hashlib
import importlib.util
import io
import json
import marshal
import multiprocessing
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import traceback
from pathlib import Path

sys.dont_write_bytecode = True
TOOLS = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("translate", TOOLS / "translate.py")
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)
TIES, PLAIN, READER = T.TIES, T.run, str(TOOLS / "mutants-short.lean")
SECONDS, MB, SAMPLE, LARGE, MET = 900, 12000, 50, 12e6, ("killed", "stopped")
ODD = re.compile(r"unknown constant|\(kernel\)|already contains|object file|failed to read|incompatible header|unknown module|no such file|uncaught", re.I)
LACK = re.compile(r"signal: 9|SIGKILL|cannot allocate|out of memory|failed to create thread|No space left", re.I)
LIMIT = re.compile(r"\(deterministic\) timeout|maximum recursion depth")
mark = lambda *x: hashlib.sha256(json.dumps(x).encode()).hexdigest()[:12]
file_of = lambda m, kind: m.replace(".", "/") + "." + kind
tied = lambda m: m.startswith(("Rust.", "Refine."))
IMPORTS, TEXTS, HOMES = {}, {}, collections.defaultdict(list)
INERT = set("import open namespace section end variable omit include universe set_option example private protected noncomputable nonrec".split())
COMMANDS = INERT | set("""theorem lemma def abbrev instance structure class inductive opaque axiom attribute @[ export notation infix infixl infixr prefix postfix
    macro macro_rules syntax elab elab_rules declare_syntax_cat simproc dsimproc local scoped partial unsafe mutual deriving seal unseal initialize run_cmd #eval""".split())


def parts(words):
    """The statements of the theorems with no attribute, by the last part of their names, the other text without the proofs of theorems, and whether this
    declares anything. A proof starts at the first := outside brackets that no let or have takes, and ends at a word that can start a
    command or that starts a line (an empty word stands before it). Quoted syntax starts no command."""
    claims, rest, state, heads, quoted = collections.defaultdict(list), [], "other", {""}, 0
    for last, w in zip(["", *words], words):
        if not w:
            continue
        quoted += (w == "`(" or quoted and w == "(") - (quoted and w == ")")
        if not quoted and (w in COMMANDS or state == "proof" and not last):
            plain = w in ("theorem", "lemma") and state != "marked"
            state = "claim" if w in ("theorem", "lemma") else "marked" if w == "@[" or state == "marked" and w in INERT | {"local", "scoped"} else "other"
            into, depth, owed = None if plain else rest, 0, 0
            heads |= set() if plain else {w}
            if plain:
                continue
        into = claims[w.split(".")[-1]] if into is None else into
        if state != "proof":
            into.append(w)
        if state == "claim":
            depth += (w[-1] in "([{⟨⦃") - (w in ")]}⟩⦄")
            owed += (w in ("let", "have", "letI", "haveI") and not depth) - (w == ":=" and not depth)
            state = "other" if w == "do" and not depth else "proof" if owed < 0 else state
    return claims, rest, not heads <= INERT | {""}


def scan(m):
    """The imports of a module that lie in this tree, and its text without comments: a mark and the names of the whole, and the same for what a module above sees."""
    place = lambda x: (TIES if tied(x) else TIES.parent) / file_of(x, "lean")
    text = place(m).read_text()
    words = [w for i, p in enumerate(T.pieces(text)) for w in ([p] * (p[0] not in "/-") if i % 2 else re.findall(r"(?<=\n)(?=\S)|«.*?»|'\\?.'|#?[\w.'!?]+|:=|@\[|`\(|\S", p))]
    claims, rest, declares = parts(words)
    imports, names = re.findall(r"(?m)^import (\S+)", text), lambda ws: " ".join({x for w in ws for x in w.split(".")})
    seen = mark([w for w in rest if w not in ["import", "private", "protected", *imports]])
    return m, [x for x in imports if place(x).exists()], {"whole": (mark(words), names(words)), "seen": (seen, names(rest)) if declares else None,
                                                          "outside": [x for x in imports if not place(x).exists()], "claims": {n: mark(seen, c) for n, c in claims.items()}}


def under(goals, imports=IMPORTS.__getitem__):
    """The modules under the goals, each after its imports."""
    out, seen, stack = [], set(), [(g, False) for g in reversed(goals)]
    while stack:
        m, done = stack.pop()
        if done:
            out.append(m)
        elif m not in seen:
            seen.add(m)
            stack += [(m, True)] + [(x, False) for x in reversed(imports(m))]
    return out


def above(start, order, imports=IMPORTS.__getitem__):
    """The modules of order that are in start or import such a module, at any depth."""
    found = set()
    for m in order:
        if m in start or any(x in found for x in imports(m)):
            found.add(m)
    return [m for m in order if m in found]


@contextlib.contextmanager
def room(mb):
    """Waits until the plan of memory has room."""
    with FREE_CHANGED:
        FREE_CHANGED.wait_for(lambda: FREE.value >= mb or FREE.value == BUDGET)
        FREE.value -= mb
    try:
        yield
    finally:
        with FREE_CHANGED:
            FREE.value += mb
            FREE_CHANGED.notify_all()


def once(path, make):
    """The content of a file that the first job to ask writes."""
    with open(f"{path}.lock", "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not path.exists():
            Path(f"{path}.new").write_bytes(marshal.dumps(make()))
            os.replace(f"{path}.new", path)
    return marshal.loads(path.read_bytes())


class Copy:
    """Stands for shutil in translate.py. The copy of a workspace stays between runs, and files that moved are laid again."""

    copy, ignore_patterns = staticmethod(shutil.copy), staticmethod(shutil.ignore_patterns)

    def __init__(self):
        self.clean, self.last, self.laid, self.edit = {}, {}, set(), None

    def files(self, top):
        found, stack = {}, [str(top)]
        while stack:
            for x in os.scandir(stack.pop()):
                found[x.path] = None if x.is_dir(follow_symlinks=False) else (x.stat().st_size, x.stat().st_mtime_ns)
                stack += [x.path] * (found[x.path] is None)
        return found

    def rmtree(self, path, **more):
        if path not in self.clean:
            shutil.rmtree(path, **more)

    def copytree(self, space, to, **more):
        if to not in self.clean:
            shutil.copytree(space, to, **more)
            self.clean[to] = self.files(to)
        clean, now = self.clean[to], self.files(to)
        for f in sorted(now.keys() - clean.keys(), reverse=True):
            (os.unlink if now[f] else os.rmdir)(f)
        for f, stamp in clean.items():
            if stamp is None:
                os.makedirs(f, exist_ok=True)
            elif now.get(f) != stamp:
                shutil.copy(space / os.path.relpath(f, to), f)
                clean[f] = (os.stat(f).st_size, os.stat(f).st_mtime_ns)
                self.laid.add(f)
        if self.edit and (path := to.parent / self.edit[0]).is_relative_to(to):
            _, n, old, new = self.edit
            lines = path.read_text().split("\n")
            path.write_text("\n".join(lines[: n - 1] + ["\n".join(lines[n - 1 :]).replace(old, new, 1)]))
            clean[str(path)] = 0, 0

    def settle(self):
        """A file with the text of the last run takes the time of the last run, so that cargo does not build its crate again.
        The root of the crate to translate, which holds the reserved names, keeps its new time."""
        seen = {}
        for to, clean in self.clean.items():
            for f, stamp in self.files(to).items():
                if stamp and (f in self.laid or clean.get(f) != stamp) and T.RESERVED.encode() not in (text := Path(f).read_bytes()):
                    text = hashlib.sha256(text).digest()
                    seen[f] = self.last[f] if self.last.get(f, [0])[0] == text else (text, stamp[1])
                    os.utime(f, ns=(seen[f][1], seen[f][1]))
        self.last, self.laid = seen, set()


# Charon's file, written with no shared parts.
KINDS = ("item_names", "type_decls", "fun_decls", "global_decls", "trait_decls", "trait_impls", "ordered_decls")
PLACES = re.compile(r'"beg":\{"line":\d+,"col":\d+\},"end":\{"line":\d+,"col":\d+\}|(?<=\}\},)"id":\d+,(?="(?:statements|kind|content))|"source_text":(?:null|"[^"\\]*(?:\\.[^"\\]*)*")')
OPTIONS = {k: [] for k in "targets start_from_if_exists start_from_attribute lift_associated_types".split()}
OPTIONS |= {k: None for k in "mir monomorphize_mut consts dest_dir format".split()} | {"sysroot": "default", "preset": "Aeneas"}
OPTIONS |= {k: False for k in """ullbc precise_drops monomorphize start_from_pub extract_opaque_bodies translate_all_methods duplicate_defaulted_methods hide_marker_traits
    hide_allocator remove_unused_clauses remove_unused_self_clauses remove_adt_clauses desugar_drops ops_to_function_calls index_to_function_calls treat_box_as_builtin
    no_gen_tuple_structs raw_consts unsized_strings reconstruct_fallible_operations reconstruct_asserts reconstruct_matches deallocate_all_locals unbind_item_vars
    print_original_ullbc print_ullbc print_built_llbc print_llbc no_serialize skip_borrowck no_typecheck no_normalize no_reorder_decls abort_on_error error_on_warnings""".split()}
named = lambda x: "::".join(f"{e['Ident'][0]}#{e['Ident'][1]}" if "Ident" in e else "_" for e in x["item_meta"]["name"])
constant = lambda x: "Global" in json.dumps(x["src"])[:30]


def items(text):
    """The items of the file by kind, each with its place in the text. Bodies are left out."""
    reader, found, at = json.JSONDecoder(), {}, 0
    for kind in KINDS:
        at, found[kind] = text.index(f'"{kind}":[', at) + len(kind) + 4, []
        while text[at] != "]":
            x, end = reader.raw_decode(text, at)
            if kind == "fun_decls" and x and isinstance(x["body"], dict):
                x["body"] = list(x["body"])
            found[kind].append((x if kind in ("fun_decls", "ordered_decls") else x and kind != "item_names" and {"item_meta": x["item_meta"]}, at, end))
            at = end + (text[end] == ",")
    return found


def marks(text, found):
    """A mark of each item without its places, and the source texts of the crate's items by name."""
    out = {kind: [mark(PLACES.sub("", text[a:b])) for _, a, b in found[kind]] for kind in KINDS}
    out["texts"] = {}
    for kind in KINDS[1:6]:
        for x, _, _ in found[kind]:
            if x and x["item_meta"]["is_local"]:
                out["texts"].setdefault(f"{kind} {named(x)}", []).append(x["item_meta"].get("source_text") or "")
    out["largest"] = max([b - a for _, a, b in found["fun_decls"]] + [0])
    return out


def cut(text, found, names):
    """The file with the bodies of the named functions, of those that call them in a circle, and of constants alone."""
    keep, out, at, order = {x["def_id"] for x, _, _ in found["fun_decls"] if x and named(x) in names}, [], 0, []
    groups = [(kind, form, ids) for g, _, _ in found["ordered_decls"] for kind, v in g.items() for form, ids in v.items()]
    for kind, form, ids in groups:
        if kind == "Fun" and form == "Rec" and keep & set(ids):
            keep |= set(ids)
        if kind == "Mixed":
            keep |= {i["Fun"] for i in (ids if isinstance(ids, list) else [ids]) if "Fun" in i}
    for x, a, b in found["fun_decls"]:
        if x and x["body"] == ["Structured"] and x["def_id"] not in keep and not constant(x) and T.RESERVED not in named(x):
            out += [text[at:a], json.dumps(dict(x, body="Opaque", item_meta=dict(x["item_meta"], opacity="Opaque")))]
            at = b
    for kind, form, ids in groups:
        order += [{"Fun": {"NonRec": i}} for i in ids] if kind == "Fun" and form == "Rec" and not keep & set(ids) else [{kind: {form: ids}}]
    out += [text[at : found["ordered_decls"][0][1]], json.dumps(order)[1:-1], text[found["ordered_decls"][-1][2] :]]
    return "".join(out), max([b - a for x, a, b in found["fun_decls"] if x and x["def_id"] in keep] + [0])


def blocks(text):
    """The head of a file that Aeneas wrote, and its declarations by the path of their Rust item."""
    found = {}
    for b in T.blocks_of(text):
        path = re.search(r"/-- (?:[\w ]+: )?(\[.*\])", b.split("\n")[b.startswith("mutual")])
        found.setdefault(path[1] if path else b.split("\n")[0], []).append(b)
    return re.split(r"\n\n(?=/--|end |mutual\n)", text)[0], found


plain = lambda group: [re.sub(r"Source: '[^']*', lines [\d:-]+", "", b) for b in group]


class Whole(Exception):
    """The cut does not serve."""


class Same(Exception):
    """Nothing that the translation reads has moved."""


def joined(whole, part, space):
    """The output of Aeneas on the whole unchanged file, with the declarations of a part in their places."""
    (head, old), new, end = blocks(whole["Funs.lean"]), blocks(part.get("Funs.lean", ""))[1], [f"end {space}\n"]
    if any(k in old and plain(v)[-1].split(":=")[0] != plain(old[k])[-1].split(":=")[0] for k, v in new.items()):
        raise Whole("a signature moved")
    fresh, out = [b for k, v in new.items() if k not in old for b in v], []
    for k, v in old.items():
        if k in new and plain(new[k]) != plain(v):
            out, fresh = out + fresh, []
        out += new.get(k, v)
    files = {"Funs.lean": "\n\n".join([head] + out + fresh + end)}
    held = set(re.findall(r"(?m)^/-- (?:[\w ]+: )?(\[.*\])", whole["Funs.lean"])) | set(old)
    for f in ("Types.lean", "TypesExternal_Template.lean", "FunsExternal_Template.lean"):
        (head, was), (other, now) = blocks(whole.get(f, "")), blocks(part.get(f, ""))
        if any(k in was and plain(v) != plain(was[k]) for k, v in now.items()):
            raise Whole("an item outside the functions moved")
        if head or other:
            files[f] = "\n\n".join([head or other] + [b for k, v in was.items() if k not in new for b in v] + [b for k, v in now.items() if k not in was and k not in held for b in v] + end)
    return files


class Job:
    """One job, with its own copy of the workspaces, of the translations that it changes and of the compiled files."""

    def __init__(self):
        self.home = Path(tempfile.mkdtemp(prefix="job-", dir=WORK))
        self.ties, self.built, self.copy, self.way, self.mine, self.put, self.crate = self.home / "ties", self.home / "built", Copy(), "plain", set(), set(), None
        for folder, source in ((self.ties / "Rust", TIES / "Rust"), (self.built / "Rust", BUILT / "Rust"), (self.built / "Refine", BUILT / "Refine")):
            folder.mkdir(parents=True)
            for x in source.iterdir():
                (folder / x.name).symlink_to(x)
        T.TIES, T.WORK, T.shutil, T.run = self.ties, self.home / "work", self.copy, self.run
        T.WORK.mkdir()

    def run(self, command, cwd, log):
        """Stands for run of translate.py."""
        if command[0] == "cargo":
            self.copy.settle()
            return PLAIN(command, cwd, log)
        if command[0] == "charon":
            file, self.kept = Path(command[command.index("--dest-file") + 1]), None
            with room(3000):
                done = self.charon(command[:2] + ["--no-dedup-serialized-ast"] * (self.way != "plain") + command[2:], cwd, log)
                if self.way != "plain" and not done.returncode and file.exists():
                    self.shorten(file)
            return done
        out, space = Path(command[3]), command[7]
        if self.way == "plain":
            return self.aeneas(command, cwd, log, self.largest)
        whole = {f: x.replace("@WORK@", str(T.WORK)) for f, x in self.base["output"].items()}
        if self.kept:
            if not once(WORK / f"cut-{self.unit}-{mark(self.kept)}", lambda: self.serves(command, whole)):
                raise Whole("the cut changes the unchanged code")
            if self.aeneas(command, cwd, log, self.largest).returncode:
                raise Whole("Aeneas refuses the part")
            whole = joined(whole, {f.name: f.read_text() for f in out.iterdir()}, space)
        out.mkdir(exist_ok=True)
        for f, x in whole.items():
            (out / f).write_text(x)
        return subprocess.CompletedProcess(command, 0, "")

    def charon(self, command, cwd, log):
        if "CHARON_DRIVER" not in os.environ:
            return PLAIN([os.environ.get("CHARON", "charon")] + command[1:], cwd, log)
        k = command.index("--")
        given = lambda x: [a.split("=", 1)[1] for a in command[:k] if a.startswith(f"--{x}=")]
        options = OPTIONS | {"rustc_args": given("rustc-arg"), "start_from": given("start-from"), "dest_file": command[command.index("--dest-file") + 1],
                             "no_dedup_serialized_ast": self.way != "plain"} | {x: given(x) for x in ("include", "opaque", "exclude")}
        return PLAIN(["env", "CHARON_USING_CARGO=1", f"CHARON_ARGS={json.dumps(options, ensure_ascii=False)}", f"RUSTC_WRAPPER={os.environ['CHARON_DRIVER']}",
                      "RUSTC_WORKSPACE_WRAPPER=charon-dont-cache-this-1-1", "cargo", "build"] + command[k + 1 :], cwd, log)

    def aeneas(self, command, cwd, log, largest):
        with room(11000 if largest > LARGE else 2500):
            return PLAIN([os.environ.get("AENEAS", "aeneas")] + command[1:], cwd, log)

    def shorten(self, file):
        """Leaves in Charon's file the bodies of the functions that moved, and notes their names."""
        text = file.read_text()
        found = items(text)
        new = marks(text, found)
        if self.way == "control":
            shutil.copy(file, WORK / f"unchanged-{self.unit}.llbc")
            raise Whole(new)
        old, functions = self.base["marks"], [x for x, _, _ in found["fun_decls"]]
        if all(new[k] == old[k] for k in KINDS):
            if not self.moved & set(under([f"Rust.{self.unit}.Funs"])):
                raise Same()
            return file.write_text('{"translated": {"fun_decls": []}}')
        if self.way != "cut":
            raise Whole("only a mutant marked kill is cut")
        if new["item_names"] == old["item_names"] and all(len(new[k]) == len(old[k]) for k in KINDS):
            moved = {named(x) for x, a, b in zip(functions, new["fun_decls"], old["fun_decls"]) if x and a != b}
            served = all(new[k] == old[k] for k in ("type_decls", "trait_decls", "trait_impls"))
        else:  # The numbers of the items moved, so their texts are compared.
            texts = {k for k in new["texts"] if new["texts"][k] != old["texts"].get(k)}
            moved = {k.split()[1] for k in texts if k.startswith("fun_decls")}
            served = not any(k in old["texts"] for k in texts if not k.startswith(("fun_decls", "trait_impls"))) and not any(x and named(x) in moved and constant(x) for x in functions)
            served &= not any("const fn" in x for k in texts if k.startswith("fun_decls") for x in new["texts"][k])
        if not served or not moved or len(moved) > 0.4 * len(functions):
            raise Whole("a type, a constant or much of the code moved")
        self.kept = sorted(moved)
        text, self.largest = cut(text, found, moved)
        file.write_text(text)

    def serves(self, command, whole):
        """Tells if the same cut of the unchanged file gives the declarations of the whole translation."""
        folder, text = self.home / "control", (WORK / f"unchanged-{self.unit}.llbc").read_text()
        shutil.rmtree(folder, ignore_errors=True)
        folder.mkdir()
        text, largest = cut(text, items(text), set(self.kept))
        (folder / "crate.llbc").write_text(text)
        done = self.aeneas([command[0], str(folder / "crate.llbc"), "-dest", str(folder / "lean")] + command[4:], folder, folder / "aeneas.log", largest)
        old, new = blocks(whole["Funs.lean"])[1], {} if done.returncode else blocks((folder / "lean" / "Funs.lean").read_text())[1]
        place = lambda group: [b.replace(self.base["work"], str(T.WORK)) for b in plain(group)]
        return not done.returncode and all(k in old and place(v) == plain(old[k]) for k, v in new.items())

    def translate(self, crate, unit, way):
        """Translates one unit into the job's copy. Gives the first words of the refusal, if there is one."""
        if unit not in self.mine:
            (self.ties / "Rust" / unit).unlink()
            shutil.copytree(TIES / "Rust" / unit, self.ties / "Rust" / unit)
            self.mine.add(unit)
        for attempt in range(4):
            self.way, self.unit = way, unit
            try:
                with contextlib.redirect_stdout(io.StringIO()):
                    T.main([f"{crate}:{unit}"], False)
                return None
            except Same:
                return None
            except Whole as why:
                if way == "control":
                    return why.args[0]
                way, self.largest = "plain", self.base["marks"]["largest"]
            except subprocess.CalledProcessError:
                return "the script prepare fails"
            except FileNotFoundError as fault:
                if way != "control":
                    raise
                return str(fault)
            except T.Stop as stop:
                if not LACK.search(str(stop)) and ("Aeneas left" not in str(stop) or "Error" in (self.folder(crate, unit) / "aeneas.log").read_text(errors="replace")):
                    return " ".join([str(stop).split("\n")[0]] + re.findall(r"(?m)^error[^\n]*", str(stop))[:1])
                time.sleep(30)
        raise MemoryError(f"the machine ends the translation of {unit}")

    def folder(self, crate, unit):
        return T.WORK / next(s["work"] for s in [T.settings(crate)] + T.settings(crate)["more"] if s["module"] == unit)

    @functools.lru_cache(2)
    def unchanged(self, crate, unit):
        """The control on a unit: the marks of Charon's file, and the output of Aeneas or what differs from the tree."""

        def make():
            edit, self.copy.edit = self.copy.edit, None
            found = self.translate(crate, unit, "control")
            self.largest = found["largest"] if isinstance(found, dict) else 0
            refused = self.translate(crate, unit, "plain") or " ".join(self.changed(unit)) if isinstance(found, dict) else found
            output = refused or {f.name: f.read_text().replace(str(T.WORK), "@WORK@") for f in (self.folder(crate, unit) / "lean").iterdir()}
            self.clear()
            self.copy.edit = edit
            return {"marks": found, "output": output, "work": str(T.WORK)}

        return once(WORK / f"unchanged-{unit}", make)

    @functools.cache
    def differs(self, crate, unit):
        """What fails in the control on a unit."""
        return once(WORK / f"differs-{unit}", lambda: x if isinstance(x := self.unchanged(crate, unit)["output"], str) else "")

    def changed(self, unit):
        """The modules of a unit whose text differs from that of the tree."""
        old, new = ({f.relative_to(root): f.read_bytes() for f in (root / "Rust" / unit).rglob("*.lean")} for root in (TIES, self.ties))
        return {".".join(f.with_suffix("").parts) for f in old.keys() | new.keys() if old.get(f) != new.get(f)}

    def clear(self):
        for unit in self.mine:
            shutil.rmtree(self.ties / "Rust" / unit)
            (self.ties / "Rust" / unit).symlink_to(TIES / "Rust" / unit)
        for folder in set(T.WORK.iterdir()) - set(self.copy.clean) - {T.WORK / "target"}:
            shutil.rmtree(folder)
        self.mine = set()
        self.restore()
        T.plain_names.cache_clear()

    def enter(self, crate):
        if crate != self.crate and sum(f.stat().st_size for f in (T.WORK / "target").rglob("*") if f.is_file()) > 6e8:
            shutil.rmtree(T.WORK / "target")
        self.crate = crate

    def restore(self):
        for m in self.put:
            (self.built / file_of(m, "olean")).unlink()
            if (BUILT / file_of(m, "olean")).exists():
                (self.built / file_of(m, "olean")).symlink_to(BUILT / file_of(m, "olean"))
        self.put = set()

    def lay(self, m, compiled):
        """Puts a new compiled file in the place of the link to the old one."""
        with LAYING:
            folder = self.built
            for part in m.split(".")[:-1]:
                folder = folder / part
                if folder.is_symlink():
                    source = folder.readlink()
                    folder.unlink()
                    folder.mkdir()
                    for x in source.iterdir():
                        (folder / x.name).symlink_to(x)
                folder.mkdir(exist_ok=True)
            os.replace(compiled, self.built / file_of(m, "olean"))
            self.put.add(m)

    def lean(self, m, end=None):
        """Builds a module. Gives None, or stopped or failed with the first error."""
        cwd, out = self.ties if m.startswith("Rust.") and m.split(".")[1] in self.mine else TIES, self.home / f"{m}.olean"
        if not (cwd / file_of(m, "lean")).exists():
            return "failed", "no such file"
        for attempt in range(4):
            with room(1500), subprocess.Popen([LEAN, "-j2", "-o", out, file_of(m, "lean")], cwd=cwd, env=dict(os.environ, LEAN_PATH=f"{self.built}:{PATHS}"),
                                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace") as run:
                start, errors, last, stopped, done = time.time(), [], "", [], threading.Event()

                def watch():
                    with contextlib.suppress(OSError):
                        while not done.wait(1):
                            held = re.search(r"RssAnon:\s*(\d+)", Path(f"/proc/{run.pid}/status").read_text())
                            if end and end.is_set() or time.time() - start > SECONDS or held and int(held[1]) > MB * 1024:
                                stopped.append(run.kill())

                threading.Thread(target=watch).start()
                for last in run.stdout:
                    if errors or re.match(r"\S+[.]lean:\d+:\d+: error", last):
                        if not errors:
                            threading.Timer(0.7, run.kill).start()
                        errors.append(last.strip())
                done.set()
            words = " ".join(errors[:4])[:300] or f"uncaught end {run.returncode}: {last}"
            if not run.returncode and not errors:
                self.lay(m, out)
                return None
            if LIMIT.search(words):
                return "stopped", words
            if not LACK.search(words) and (errors or stopped or run.returncode != -9):
                return ("stopped", "") if stopped and not errors else ("failed", words)
            time.sleep(30)
        raise MemoryError(f"the machine ends the build of {m}")

    @functools.lru_cache(3)
    def facts(self, crate, unit):
        """What the compiled files above a unit declare and name."""

        def make():
            order = [m for m in under(GOALS[crate]) if tied(m)]
            modules = above({m for m in order if m.startswith(f"Rust.{unit}.")}, order)
            (self.home / "list").write_text("".join(f"{BUILT / file_of(m, 'olean')}\n" for m in modules))
            said = subprocess.run([LEAN, "--run", READER, "facts", self.home / "list"], capture_output=True, text=True, check=True).stdout
            found, lines = {k: collections.defaultdict(list) for k in ("owner", "under", "names", "proves")}, [list(map(sys.intern, x.split("\t"))) for x in said.split("\n")]
            known = {public(n) for declared in lines[::3] for n in declared}
            for m, declared, proved, others in zip(modules, lines[::3], lines[1::3], lines[2::3]):
                below = {x for n in declared for x in T.prefixes(public(n))} & known
                for kind, names in (("owner", declared), ("under", below), ("proves", proved), ("names", {*proved, *others})):
                    for n in names:
                        found[kind][n].append(m)
            return {k: dict(v) for k, v in found.items()}

        return once(WORK / f"facts-{crate}-{unit}", make)

    def order(self, goals, changed):
        """The modules under the goals that are changed, lack a compiled file or import such a module, and their imports."""

        def imports(m):
            if m in IMPORTS and m not in changed:
                return [x for x in IMPORTS[m] if tied(x)]
            source = self.ties / file_of(m, "lean")
            return [x for x in re.findall(r"(?m)^import (\S+)", source.read_text()) if tied(x)] if source.exists() else []

        every = under(goals, imports)
        return above(changed | {m for m in every if m not in IMPORTS and not (BUILT / file_of(m, "olean")).exists()}, every, imports), imports

    def short(self, crate, tops, changed, hint):
        """Gives the first module that fails among those tried, with the kind of failure and its words."""
        facts = [self.facts(crate, unit) for unit in sorted({m.split(".")[1] for m in changed})]
        of = lambda kind, names: {x for f in facts for n in names for x in f[kind].get(n, ())}
        order, built, flags, moved = self.order(tops, changed)[0], {}, [], set()

        def build(goal):
            for m in self.order([goal], changed)[0]:
                if any(m in x for x in flags[built.get(m, 0) :]) or m not in built and (m == goal or m in changed or m not in IMPORTS):
                    if failure := self.lean(m):
                        return m, *failure
                    if m in IMPORTS:
                        said = subprocess.run([LEAN, "--run", READER, "diff", BUILT / file_of(m, "olean"), self.built / file_of(m, "olean")], capture_output=True, text=True, check=True)
                        lines = [line.split(" ", 1) for line in said.stdout.splitlines()]
                        moved.update(n for _, n in lines)
                        flags.append(of("under", [public(n) for _, n in lines]) | of("names", [n for k, n in lines if k in "TR"]) | of("owner", [n for k, n in lines if k == "A"]))
                    built[m] = len(flags)

        for m in [m for m in order if m in changed]:
            if failure := build(m):
                return failure
        near = of("under", moved) | of("proves", moved)
        for m in [hint] * (hint in order) + [m for m in order if m in near and m.startswith("Refine.")]:
            if (failure := build(m)) or len(built) > 40 + len(changed):
                return failure

    def long(self, goals, changed):
        """Builds each module under the goals that imports a changed one, and gives the first that fails."""
        (todo, imports), running, failure, end = self.order(goals, changed), {}, None, threading.Event()
        todo = [m for m in todo if m not in self.put]
        waiting = set(todo)
        with concurrent.futures.ThreadPoolExecutor(args.width) as pool:
            while (todo or running) and not end.is_set():
                for m in [m for m in todo if not waiting & set(imports(m))][: args.width - len(running)]:
                    todo.remove(m)
                    running[pool.submit(self.lean, m, end)] = m
                if not running:
                    break
                for run in concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED).done:
                    m = running.pop(run)
                    if not run.result():
                        waiting.remove(m)
                    elif not end.is_set() and (not failure or run.result()[0] == "failed"):
                        failure = m, *run.result()
                        if failure[1] == "failed":
                            end.set()
        return failure

    def attempt(self, run, row, way, hint):
        """Gives the verdict, the module that fails and the words of the failure. way is cut for the short way, keep or plain."""
        crate, self.moved = run["crate"], set()
        self.clear()
        self.copy.edit = row["path"], row["line"], row["old"], row["new"]
        for unit in run["units"]:
            self.base = self.unchanged(crate, unit)
            self.largest = self.base["marks"]["largest"]
            if refused := self.translate(crate, unit, way):
                return "void", "-", refused
            self.moved |= self.changed(unit)
        if not self.moved:
            return "same", "-", ""
        if way == "cut":
            failure = self.short(crate, run["tops"], self.moved, hint)
        else:
            failure = next(filter(None, (self.long(goals, self.moved) for goals in ([hint] * bool(hint), run["tops"], run["further"]))), None)
        if not failure:
            return "survived", "-", ""
        module, kind, words = failure
        outside = module in IMPORTS and module not in inside(*run["tops"])
        return "void" if module.startswith("Rust.") and not outside else "stopped" if kind != "failed" else "further" if outside else "killed", module, words

    def judge(self, run, row):
        """Gives the verdict, the module that fails, the way and the words of the failure."""
        if failing := "".join(self.differs(run["crate"], unit) for unit in run["units"]):
            return "unjudged", "-", "long", f"the unchanged crate differs from the tree: {failing}"
        first = self.attempt(run, row, "cut", row["hint"]) if row["want"] == "kill" else ("none", "-", "")
        killed = (first[0] == "killed" or LIMIT.search(first[2])) and first[0] in MET and not ODD.search(first[2])
        if killed and not row["drawn"] or re.search(r"^Charon .* error\[E\d+\]", first[2]):
            found = *first[:2], "short" if killed else "long", first[2]
        else:
            again = self.attempt(run, row, "plain" if row["drawn"] else "keep", first[1] if killed or first[0] == "killed" else None)
            found = *again[:2], "differs" if killed and again[0] not in MET else "long", again[2]
        self.clear()
        self.copy.edit = None
        if found[1] in IMPORTS:

            def control():
                start = time.time()
                failure = self.lean(found[1])
                self.restore()
                return None if failure else time.time() - start

            took = once(WORK / f"passes-{found[1]}", control)
            if took is None or not found[3] and 3 * took > SECONDS or re.search("object file|no such file|failed to read|uncaught", found[3], re.I):
                found = "unjudged", *found[1:]
        return found


public = lambda n: re.sub(r"^_private[.].*?[.]0[.]", "", n)
inside = functools.cache(lambda *tops: set(under(tops)))


def block(task):
    """Runs the control on a unit, or some rows of a list."""
    global JOB
    JOB = JOB or Job()
    run, rows, out = *task, []
    JOB.enter(run if isinstance(run, str) else run["crate"])
    if isinstance(run, str):
        JOB.unchanged(run, rows)
    for row in rows if isinstance(run, dict) else []:
        start = time.time()
        try:
            found = JOB.judge(run, row)
        except Exception:
            found = "unjudged", "-", "short", traceback.format_exc()[-300:]
            shutil.rmtree(JOB.home)
            JOB = Job()
        out.append((run["name"], row["id"], found, round(time.time() - start)))
    return out


def listed(line):
    """A row of the table, with the mutants that mutants.py gives for it."""
    name, tops, file, auto, seed = line.split("\t")
    crate = name.partition(":")[0]
    said = subprocess.run([sys.executable, "-B", TOOLS / "mutants.py", name, "-", "--list", file, "--auto", auto, "--seed", seed, "--rows"], capture_output=True, text=True)
    rows = [dict(zip(("id", "path", "line", "old", "new", "want"), x), drawn=int(mark(name, file, x[0]), 16) % SAMPLE == 0) for x in json.loads(said.stdout or sys.exit(said.stderr))]
    units = [s["module"] for s in [T.settings(crate)] + T.settings(crate)["more"]]
    return {"name": " ".join(line.split()), "crate": crate, "units": units, "tops": tops.split(","), "rows": rows}


@functools.cache
def reads(m, kind):
    """A mark of the text of a module, whole or as seen from above, with the statements below that it names."""
    text, names = TEXTS[m][kind]
    return mark(m, text, sorted(TEXTS[x]["claims"][n] for n in names.split() for x in HOMES.get(n, ()) if BELOW[m] >> PLACE[x] & 1))


@functools.cache
def read(units, *goals):
    """A mark of what the proofs of the goals, and of the modules between them and the translations named, read."""
    every = under([m for m in goals if m in IMPORTS])
    built = set(above({m for m in every if m.startswith(units)}, every))
    kinds = {m: "whole" if m in goals or m in built else "seen" for m in every}
    return mark(VERSION, sorted({x for m in kinds for x in TEXTS[m]["outside"]}), sorted(reads(m, kind) for m, kind in kinds.items() if TEXTS[m][kind]))


def marked(run, row, verdict, module):
    """The mark of what a verdict read."""
    units = tuple(f"Rust.{unit}." for unit in run["units"])
    goals = [module] if verdict in MET else (run["tops"] + run["further"]) * (verdict not in ("same", "void")) + [x + "Funs" for x in units]
    return mark(row["path"], row["old"], row["new"], row["want"], verdict, module in inside(*run["tops"]), read(units * (verdict not in MET), *goals))


def report(crate):
    return Path(T.PACKAGES[crate]["manifest_path"]).parent / "runs" / "mutants.txt"


def write(crate, runs, kept):
    lines = [f"$ python3 tools/mutants-short.py {crate}", "# id, mark in the list, verdict, module that fails, way, mark of what the verdict read, and a seeded edit"]
    for run in [run for run in runs if run["crate"] == crate]:
        lines.append(f"# {run['name']}")
        for row in [row for row in run["rows"] if (run["name"], row["id"]) in kept]:
            edit = [f"{row['path']}:{row['line']} [{' '.join(row['old'].split())}] -> [{' '.join(row['new'].split())}]"] * row["id"].startswith("auto-")
            lines.append("\t".join([row["id"], row["want"], *kept[run["name"], row["id"]], *edit]))
    report(crate).parent.mkdir(exist_ok=True)
    report(crate).write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    given = argparse.ArgumentParser()
    given.add_argument("crates", nargs="*")
    given.add_argument("--jobs", type=int, default=2)
    given.add_argument("--width", type=int, default=4)
    given.add_argument("--memory", type=int, default=12)
    given.add_argument("--only", default="")
    given.add_argument("--check", action="store_true")
    args = given.parse_args()
    T.PACKAGES, fork = T.packages(), multiprocessing.get_context("fork")
    table = [x for x in (TOOLS / "mutant-lists.tsv").read_text().splitlines() if x and x[0] != "#" and (not args.crates or re.split("[:\t]", x)[0] in args.crates)]
    with fork.Pool(args.jobs) as pool:
        runs, GOALS = pool.map(listed, table), collections.defaultdict(list)
        for run in runs:
            folders = {top.split(".")[1] for other in runs if other["crate"] == run["crate"] for top in other["tops"]}
            named_there = {line.split()[1] for x in folders for f in (TIES / "Refine" / x).rglob("TOPS.txt") for line in f.read_text().splitlines() if line.strip() and line[0] != "#"}
            run["further"] = sorted(named_there - set(run["tops"]))
            GOALS[run["crate"]] += run["tops"] + run["further"]
        todo = (wanted := {m for run in runs for m in GOALS[run["crate"]] + [f"Rust.{unit}.Funs" for unit in run["units"]]})
        while todo:
            for m, imports, text in pool.map(scan, todo, 50):
                IMPORTS[m], TEXTS[m] = imports, text
            todo = {x for m in todo for x in IMPORTS[m]} - IMPORTS.keys()
    PLACE, BELOW, VERSION = {}, {}, (TIES.parent / "lean-toolchain").read_text()
    for m in under(list(IMPORTS)):
        PLACE[m], BELOW[m] = len(PLACE), functools.reduce(lambda bits, x: bits | BELOW[x], IMPORTS[m], 1 << len(PLACE))
        for n in TEXTS[m]["claims"]:
            HOMES[n].append(m)
    kept, name = {}, None
    for line in [line for crate in GOALS if report(crate).exists() for line in report(crate).read_text().splitlines()[2:]]:
        if line[0] == "#":
            name = line[2:]
        else:
            kept[name, line.split("\t")[0]] = line.split("\t")[2:6]
    stands = lambda run, row: (x := kept.get((run["name"], row["id"]))) and x[0] != "unjudged" and (x[2] != "short" or not row["drawn"]) and x[3] == marked(run, row, *x[:2])
    if not args.check:
        cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "threshold-ml-dsa"  # cargo obeys each folder above a build
        cache.mkdir(parents=True, exist_ok=True)
        WORK = Path(tempfile.mkdtemp(prefix="mutants-short-", dir=os.environ.get("MUTANTS_WORK") or cache)).resolve()
        LEAN = os.environ.get("LEAN") or subprocess.run(["lean", "--print-prefix"], cwd=TIES, capture_output=True, text=True, check=True).stdout.strip() + "/bin/lean"
        if "LEAN_PATH" not in os.environ:
            subprocess.run(["lake", "build", *sorted(wanted)], cwd=TIES, check=True)
        PATHS = os.environ.get("LEAN_PATH") or subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=TIES, capture_output=True, text=True, check=True).stdout.strip()
        BUILT = next(Path(x) for x in PATHS.split(":") if (Path(x) / "Refine").is_dir())
        BUDGET, JOB, LAYING = 1000 * args.memory, None, threading.Lock()
        FREE, FREE_CHANGED = fork.Value("i", BUDGET, lock=False), fork.Condition()
        size = lambda unit: sum(f.stat().st_size for f in (TIES / "Rust" / unit).rglob("*.lean"))
        tasks, by_name = [], {run["name"]: run for run in runs}
        step = min(8, 1 + sum(bool(re.search(args.only, row["id"])) and not stands(run, row) for run in runs for row in run["rows"]) // (2 * args.jobs))
        for run in runs:
            rows = [dict(row, hint=kept.get((run["name"], row["id"]), "--")[1]) for row in run["rows"] if re.search(args.only, row["id"]) and not stands(run, row)]
            slow = [row for row in rows if row["drawn"] or row["want"] != "kill"]
            rows = [row for row in rows if row not in slow]
            tasks += [(dict(run, rows=None), x) for x in [[row] for row in slow] + [rows[i : i + step] for i in range(0, len(rows), step)]]
        tasks.sort(key=lambda task: (max(map(size, task[0]["units"])) > 1e6, len(task[1]) > 1))
        controls = sorted({(run["crate"], unit) for run, _ in tasks for unit in run["units"]}, key=lambda x: -size(x[1]))
        with fork.Pool(args.jobs) as pool:
            for out in pool.imap_unordered(block, controls + tasks):
                for name, i, (verdict, module, way, words), seconds in out:
                    row = next(row for row in by_name[name]["rows"] if row["id"] == i)
                    module = kept.get((name, i), "--")[1] if verdict == "unjudged" and module == "-" else module
                    kept[name, i] = [verdict, module, way, marked(by_name[name], row, verdict, module)]
                    print(name.split()[0], name.split()[2], i, row["want"], verdict, module, way, f"{seconds} s", " ".join(words.split())[:200], flush=True)
                if out:
                    write(by_name[name]["crate"], runs, kept)
        shutil.rmtree(WORK)
    counts, wrong = collections.Counter(), []
    named = [x.split("	") for x in (TOOLS / "mutants-survived.tsv").read_text().splitlines() if x and x[0] != "#"]
    excused = {tuple(x[:3]): 0 for x in named if x[0] in GOALS}
    for run in runs:
        for row in run["rows"]:
            kind = "seeded" if row["id"].startswith("auto-") else row["want"]
            verdict, module, way, _ = stands(run, row) and kept[run["name"], row["id"]] or ("with no verdict that stands", "", "none", "")
            if (kind, verdict) == ("seeded", "survived") and (key := (run["crate"], row["path"], " ".join(row["new"].split()))) in excused:
                excused[key], verdict = 1, "survived, with a reason"
            counts[f"{kind} {verdict}"] += 1
            counts[f"drawn, way {way}"] += row["drawn"]
            if module and (verdict not in {"kill": ("killed", "stopped"), "pass": ("survived", "same"), "seeded": ("killed", "stopped", "further", "void", "same", "survived, with a reason")}[kind] or way == "differs"):
                wrong.append(f"{run['name'].split()[0]} {run['name'].split()[2]} {row['id']}: {kind}, {verdict} {module} {way}")
        if left := sum(not stands(run, row) for row in run["rows"]):
            wrong.append(f"{run['name']}: {left} with no verdict that stands")
    wrong += [f"mutants-survived.tsv: no such verdict: {' '.join(key)}" for key, met in excused.items() if not met]
    print(f"{len(GOALS)} crates, {len(runs)} runs", *(f"{k}: {v}" for k, v in sorted(counts.items()) if v), *wrong, sep="\n")
    sys.exit(bool(wrong))
