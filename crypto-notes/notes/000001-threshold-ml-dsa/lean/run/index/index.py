#!/usr/bin/env python3
"""Writes the indexes of theorems, and mends links and counts on other pages after the Lean files have changed.

    python3 run/index/index.py             writes all pages THEOREMS.md, and mends links and counts
    python3 run/index/index.py --check     changes nothing, names the files that would change and the theorems with no row in claims.tsv,
                                           and exits with 1 if there are any
    python3 run/index/index.py --titles    also gives each link that has no name to follow a title, the name declared at its line
    python3 run/index/index.py --count [--jobs N] [FOLDER...]
                                           first reads claims and counts from the compiled files, after check.sh on these folders

The indexes have three sources. The files TOPS.txt give each theorem, its module and its sentence. claims.tsv gives the proposition
that its type names, the module of that proposition, and the number of lines that its statement reaches, as check/Reach.lean reads
them. Only --count renews this table, which is due when a statement or one of its comments changes. folders.tsv gives the order of
the top folders and the topic of each, where {Title} links the section of the guide with that title. Both tables lose the rows of
theorems and folders that are gone.

On all other pages of the note, a link FILE.lean#Ln moves to the line that declares the first name of its title, or else the name
that its text shows as code. A link with no such name stays where it is, so --titles has to run before lines move, and never after. In README.md the cells under
"Lines to read" and the table of targets are counted again. If a fault is found, no page changes."""
import argparse
import functools
import os
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent.parent
NOTE = LEAN.parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(LEAN / "check"))
import check  # noqa: E402

CONTENTS = """# Index of theorems

Each folder below has its own index, in which each row is a theorem that ~check.sh~ checks: a link to the theorem, a link to the \
definition that its claim names (none if the theorem states the claim in place), one sentence, and the number of lines of definitions that its statement reaches, doc comments \
included. Those are the lines to read in order to know what the theorem says. [GUIDE.md](GUIDE.md) is the guide to the main ones. The other top folders of Lean files hold definitions and lemmas that these import.

A full name in a sentence is a name in Lean, and its namespace need not be the path of its file. The files TOPS.txt give the module of each listed theorem.

*Parts* counts the files TOPS.txt under a folder, each of which has a table of its own. A large index leads to one for each subfolder.

| Folder | Design or topic | Theorems | Parts |
|-|-|-|-|
""".replace("~", "\x60")
TITLE = "# Theorems of this folder"
ABOUT = ("Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. "
         "A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their "
         "full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. "
         "The last column counts the lines of definitions that the statement reaches.")
# Added on pages with a row whose primitives never fail.
NEVER = (" A KEM that never fails is a stand-in. ML-KEM-1024 is expected to fail on some keys and coins (FIPS 203 gives the rate "
         "2^-174.8), so a row that asks for such a KEM, alone or among primitives that never fail, is not expected to cover it.")
UNFAILING = re.compile(r"(KEM|primitives|schemes)[^.;|]{0,120}(never (to )?fail|that does not fail|and no failure)")
# Past this many bytes a page leads to one page for each subfolder, since GitHub shows larger files as plain text.
MOST = 400000
KINDS = "theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque"
DECLARES = re.compile(r"\s*(?:(?:open|set_option|attribute|omit|include)\b.*?\bin\s+)?(?:@\[[^\]]*\]\s*)?"
                      r"(?:(?:private|protected|noncomputable|nonrec|partial|scoped|local)\s+)*(%s)\s+([^\s:({\[]+)" % KINDS)
LINK = re.compile(r'\[([^\[\]]*)\]\((?!https?:)([^) ]*\.lean)#L(\d+)(?: "([^"]*)")?\)')
faults, notes, unnamed = [], [], []
code = lambda text: "\x60" + text + "\x60"
read = lambda path: path.read_bytes().decode().replace("\r\n", "\n")
plain = lambda name: name.replace("«", "").replace("»", "")
rows_of = lambda claims: "".join("\t".join([name] + claims[name]) + "\n" for name in sorted(claims))
slug = lambda title: re.sub(r"[^\w\- ]", "", title.lower()).replace(" ", "-")


def uncommented(text):
    """Lean source with each comment cut down to its line breaks."""
    out, at = [], 0
    for_code, for_comment = re.compile(r"""'\\?"'|"(?:[^"\\]|\\.)*"|--[^\n]*|/-""", re.S), re.compile("/-|-/")
    while m := for_code.search(text, at):
        end, depth = m.end(), m[0] == "/-"
        while depth and (mark := for_comment.search(text, end)):
            end, depth = mark.end(), depth + (1 if mark[0] == "/-" else -1)
        out += [text[at:m.start()], "\n" * text.count("\n", m.start(), end) + " " if m[0][:2] in ("--", "/-") else m[0]]
        at = end
    return "".join(out) + text[at:]


@functools.cache
def declared(path):
    """The full names that a file declares, each with its kind and line."""
    found, open_ = {}, []
    for number, line in enumerate(uncommented(read(path)).split("\n") if path.is_file() else [], 1):
        if m := re.match(r"\s*namespace\s+(\S+)", line):
            open_ += plain(m[1]).split(".")
        elif m := re.match(r"\s*(?:noncomputable\s+|public\s+)?section\b\s*(\S*)", line):
            open_ += [None] * len(m[1].split("."))
        elif re.match(r"\s*mutual\b", line):
            open_.append(None)
        elif m := re.match(r"end\b\s*(\S*)\s*$", line):
            del open_[max(0, len(open_) - len(m[1].split("."))):]
        elif m := DECLARES.match(line):
            name = plain(m[2]).rstrip(".")
            name = name[7:] if name.startswith("_root_.") else ".".join([x for x in open_ if x] + [name])
            found.setdefault(name, (m[1], number))
    return found


def line_of(name, path, kinds=KINDS.split("|")):
    kind, number = declared(path).get(plain(name), (None, 0))
    return number if kind in kinds else 0


@functools.cache
def file_of(module):
    path = module.replace(".", "/") + ".lean"
    return next((at / path for at in (LEAN / "ties", Path(check.lint.STANDARDS), Path(check.lint.THEOREMS)) if (at / path).exists()), LEAN / path)


def table(name, cells):
    rows = [row.split("\t") for row in read(HERE / name).split("\n") if row]
    faults.extend(f"{name}: the row of {row[0]} does not have {cells} cells" for row in rows if len(row) != cells)
    return [row for row in rows if len(row) == cells]


def listed():
    """The rows of each TOPS.txt, by its folder."""
    tops = {}
    for base in (LEAN, LEAN / "ties"):
        for folder in check.lint.folders(base):
            for path in check.walk(base, folder, lambda name: name == "TOPS.txt"):
                rows = [row.strip() for row in read(Path(path)).split("\n")]
                tops[os.path.relpath(os.path.dirname(path), LEAN)] = [
                    (row.split(None, 2) + ["", ""])[:3] for row in rows if row and not row.startswith("#")]
    names = Counter(row[0] for rows in tops.values() for row in rows)
    faults.extend(f"{name}: the files TOPS.txt list it {n} times" for name, n in names.items() if n > 1)
    return tops


def count(tops, claims, folders, jobs):
    """Reads the claim and the count of lines of each theorem under the folders from the compiled files."""
    @functools.cache
    def lake(project):
        ask = lambda name: subprocess.run(["lake", "env", "printenv", name], cwd=project, stdout=subprocess.PIPE, text=True,
                                          check=True).stdout.strip().split("\n")[-1]
        root = ask("LEAN_SYSROOT")
        return root + "/bin/lean", dict(os.environ, LEAN_SYSROOT=root, LEAN_PATH=ask("LEAN_PATH"))

    def ask(job):
        (lean, env), rows = job
        modules = sorted({row[1] for row in rows})
        done = subprocess.run([lean, "--run", LEAN / "check/Reach.lean", "-t", ",".join(modules)] + [row[0] for row in rows],
                              env=env, capture_output=True, text=True)
        if done.returncode and len(modules) > 1:  # two modules may declare one name, and then they load one at a time
            return [found for module in modules for found in ask(((lean, env), [row for row in rows if row[1] == module]))]
        if done.returncode:
            faults.append(f"{modules[0]}: Lean says: " + (done.stdout + done.stderr).strip().split("\n")[-1][:200])
        return [row.split("\t") for row in done.stdout.split("\n") if row.count("\t") == 3]

    under = lambda at, folder: (at.removeprefix("ties/") + "/").startswith(folder.removeprefix("ties/").rstrip("/") + "/")
    if empty := [folder for folder in folders if not any(under(at, folder) for at in tops)]:
        sys.exit("no TOPS.txt lies under " + ", ".join(empty))
    chosen = [at for at in tops if not folders or any(under(at, folder) for folder in folders)]
    todo = [(lake(LEAN / "ties" if at.startswith("ties/") else LEAN), tops[at]) for at in chosen]
    with ThreadPoolExecutor(jobs) as pool:
        claims.update((row[0], row[1:]) for rows in pool.map(ask, todo) for row in rows)
    for row in claims.values():  # a field of a structure has no line of its own
        if row[0] and not line_of(row[0], file_of(row[1])):
            row[:2] = "", ""


def shortest(name, names):
    """The shortest end of a name that no other of the names shares."""
    parts = name.split(".")
    for k in range(1, len(parts) + 1):
        end = ".".join(parts[-k:])
        if not any(other != name and (other == end or other.endswith("." + end)) for other in names):
            return end
    return name


def indexes(tops, claims):
    """The text of each page THEOREMS.md, by its path."""
    pages = {}

    def table_of(base, at):
        out = ["## " + (at[len(base) + 1:] or "Main results"), "", "| Theorem | Claim | What it says | Lines to read |", "|-|-|-|-|"]
        names = [row[0] for row in tops[at]]
        link = lambda text, path, number: f"[{code(text)}]({os.path.relpath(path, LEAN / base)}" + (f"#L{number})" if number else ")")
        for name, module, sentence in tops[at]:
            number = line_of(name, file_of(module), ("theorem", "lemma"))
            claim, home, reach = claims.get(name, ["", "", ""])
            place = claim and line_of(claim, file_of(home))
            notes.extend([f"{name}: claims.tsv has no row, which --count adds"] * (name not in claims))
            faults.extend([f"{name}: {module} declares no such theorem"] * (not number)
                          + [f"{name}: {home} does not declare its claim {claim}"] * bool(claim and not place))
            out.append(f"| {link(shortest(name, names), file_of(module), number)} | "
                       + (link(claim.split(".")[-1], file_of(home), place) if place else "")
                       + f" | {sentence.replace('|', '&#124;')} | {reach} |")
        return out + [""]

    def page(base, parts):
        about = lambda ats: ABOUT + NEVER * any(UNFAILING.search(row[2]) for at in ats for row in tops[at])
        out = [TITLE, "", about(parts), ""] + [row for at in parts for row in table_of(base, at)]
        below = [at.split("/") for at in parts if at != base]
        if len("\n".join(out).encode()) > MOST and below:
            depth = base.count("/") + 2
            while len({tuple(at[:depth]) for at in below}) == 1 and all(len(at) > depth for at in below):
                depth += 1
            groups = {}
            for at in below:
                groups.setdefault("/".join(at[:depth]), []).append("/".join(at))
            out = [TITLE, "", "The folders below have an index each.", ""] + ([about([base]), ""] + table_of(base, base) if base in parts else [])
            for group, members in groups.items():
                page(group, members)
                n = sum(len(tops[at]) for at in members)
                name = group[len(base) + 1:]
                out += ["## " + name, "", f"[{n} theorem{'s' * (n != 1)}]({name}/THEOREMS.md)", ""]
        topic = re.sub(r"[{}]|\[([^\]]*)\]\([^)]*\)", lambda m: m[1] or "", topics.get(base.split("/")[0], ""))
        pages[LEAN / base / "THEOREMS.md"] = "\n".join(out[:2] + [f"Design or topic: {topic}.", ""] * bool(topic) + out[2:])

    guide = {slug(line[3:]): path.name for path in sorted(LEAN.glob("GUIDE*.md")) for line in read(path).split("\n")
             if line.startswith("## ")}

    def section(m):
        if slug(m[1]) not in guide:
            faults.append(f"folders.tsv: the guide has no section {m[1]}")
        return f"[{m[1]}]({guide.get(slug(m[1]), 'GUIDE.md')}#{slug(m[1])})"

    topics, under = dict(table("folders.tsv", 2)), {}
    for at in sorted(tops, key=lambda at: at.split("/")):
        under.setdefault(at.split("/")[0], []).append(at)
    faults.extend(f"folders.tsv: no row for {folder}" for folder in under if folder not in topics)
    text = CONTENTS
    for folder in [x for x in topics if x in under] + [x for x in under if x not in topics]:
        page(folder, under[folder])
        text += (f"| [{code(folder)}]({folder}/THEOREMS.md) | {re.sub('{([^}]+)}', section, topics.get(folder, ''))} | "
                 f"{sum(len(tops[at]) for at in under[folder])} | {len(under[folder])} |\n")
    pages[LEAN / "THEOREMS.md"] = text
    return pages, "".join(f"{folder}\t{topic}\n" for folder, topic in topics.items() if folder in under)


def mended(path, titles, checked):
    """The text of a page with its links to lines of Lean at the lines that declare their names."""
    page = path.relative_to(NOTE)

    def mend(m):
        text, target, number, title = m.groups()
        file = Path(os.path.normpath(path.parent / target))
        names = declared(file)
        here = [name for name, (_, at) in names.items() if at == int(number)]
        ending = lambda end: [name for name in names if ("." + name).endswith("." + end)]
        first = re.split(",| and ", title or "")[0].strip()
        shown = re.fullmatch(r"\**\x60([^\x60 ]+)\x60\**", text)
        found = [first] if first in names else first and ending(first) or shown and ending(shown[1]) or []
        if len(found) != 1:
            found = here
            if here and first.split(".")[-1] == here[0].split(".")[-1]:
                title = title.replace(first, here[0], 1)
            elif here and titles:
                title = here[0] + (", " + title if title else "")
            elif here:
                unnamed.append(page)
        elif first and first not in names and first.split(".")[-1] == found[0].split(".")[-1]:
            title = title.replace(first, found[0], 1)
        if not found:
            lost = not file.is_file() or first and first not in checked or shown and not ending(shown[1])
            (faults if lost else notes).append(f"{page}: {m[0]} leads to no " + ("declaration" if file.is_file() else "file"))
            return m[0]
        if names[found[0]][0] in ("theorem", "lemma") and found[0] not in checked and "/Proof/" not in target and file.is_relative_to(LEAN):
            faults.append(f"{page}: {m[0]} leads to a theorem outside Proof/ that no TOPS.txt lists")
        return f"[{text}]({target}#L{names[found[0]][1]}" + (f' "{title}")' if title else ")")

    text = read(path)
    faults.extend(f"{page}: {m[0]} is in a form of link that this program does not read"
                  for m in re.finditer(r"(?<![^\s(<\"])(?!https?:)[^\s(<\"]+\.lean#L\d+\S*", LINK.sub("", text)))
    return LINK.sub(mend, text)


def counted(text, claims):
    """README.md with its figures counted again."""
    tree = check.Tree([str(LEAN), check.lint.STANDARDS, check.lint.THEOREMS, str(LEAN / "ties")])
    size = {module: Path(path).read_bytes().count(b"\n") for module, path in tree.path.items()}

    def target(row):
        m = re.fullmatch(r"(\|[^|]+\| \x60(?:--ties )?([\w/]+)\x60 \| )[\d,]+ \| [\d,]+ \|", row)
        reached = m and tree.closure(module for module in size if (module + ".").startswith(m[2].replace("/", ".") + "."))
        return reached and f"{m[1]}{len(reached):,} | {round(sum(size[module] for module in reached), -3):,} |"

    def reach(row):
        if not (link := LINK.search(row)):
            return row
        names = [name for name, (_, at) in declared(LEAN / link[2]).items() if at == int(link[3]) and name in claims]
        return names and re.sub(r"[^|]*\|$", f" {claims[names[0]][2]} |", row)

    for head, renew in (("Modules | Lines", target), ("Lines to read", reach)):
        def rows(m):
            new = [renew(row) for row in m[2].split("\n")[:-1]]
            faults.extend(f"lean/README.md: no count for the row {row[:60]}" for row, x in zip(m[2].split("\n"), new) if not x)
            return m[1] + "".join(f"{x or row}\n" for row, x in zip(m[2].split("\n"), new))
        text, tables = re.subn(r"(?m)^(\|.* %s \|\n\|[-|]+\n)((?:\|.*\n)+)" % re.escape(head), rows, text)
        faults.extend([f"lean/README.md: no table has a head that ends in {head}"] * (not tables))
    return text


def main():
    parser = argparse.ArgumentParser(usage=__doc__)
    for flag in ("--check", "--titles", "--count"):
        parser.add_argument(flag, action="store_true")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("folders", nargs="*")
    args = parser.parse_args()
    if args.folders and not args.count:
        parser.error("folders are named only with --count")
    tops, claims = listed(), {row[0]: row[1:] for row in table("claims.tsv", 4)}
    if args.count:
        count(tops, claims, args.folders, args.jobs)
        if not args.check:  # what was counted is kept, also if a page has a fault
            (HERE / "claims.tsv").write_bytes(rows_of(claims).encode())
    names = {row[0] for rows in tops.values() for row in rows}
    claims = {name: row for name, row in claims.items() if name in names}
    files, topics = indexes(tops, claims)
    stale = []
    for folder, below, found in os.walk(NOTE):
        below[:] = [x for x in below if not x.startswith(".") and x not in ("target", "node_modules")]
        for path in (Path(folder, x) for x in found if x.endswith(".md")):
            if path.name != "THEOREMS.md":
                files[path] = mended(path, args.titles, names)
            elif path not in files and read(path).startswith(TITLE + "\n"):
                stale.append(path)
    files[LEAN / "README.md"] = counted(files[LEAN / "README.md"], claims)
    files[HERE / "folders.tsv"] = topics
    files[HERE / "claims.tsv"] = rows_of(claims)
    if faults:
        sys.exit("\n".join(["fault: " + fault for fault in dict.fromkeys(faults)] + ["no page changed"]))
    changed = sorted(path for path, text in files.items() if not path.exists() or path.read_bytes() != text.encode())
    for path in changed + stale:
        print("differs:" if args.check else "removed:" if path in stale else "written:", path.relative_to(NOTE))
        if not args.check:
            path.unlink() if path in stale else path.write_bytes(files[path].encode())
    if unnamed:
        notes.append(f"{len(unnamed)} links on {len(set(unnamed))} pages have no name to follow (see --titles)")
    for note in dict.fromkeys(notes):
        print("note:", note)
    return args.check and bool(changed + stale or names - claims.keys())


if __name__ == "__main__":
    sys.exit(main())
