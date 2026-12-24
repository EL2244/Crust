"""Writes the tables of README.md and the pages in designs/ from rows/, by the key in designs.toml."""
import functools
import json
import re
import sys
import tomllib
from pathlib import Path
from statistics import median

from rows import HERE, SHARED, anchor, command, load, packages, plain, slug

CELLS = [(2, 3), (3, 5), (7, 10), (9, 25), (17, 25), (67, 100)]
KINDS = {"yardstick": "Published yardsticks", "main": "Main designs", "variant": "Forms"}
HEAD = ["Corrupt", "Sent", "Sent online", "First signature", "Rounds online", "Path online", "Party time",
        "Coordinator time", "Stored", "Key generation: sent, rounds", "Verifier reads"]
START, END = "<!-- tables -->", "<!-- end of tables -->"
# Past this many bytes of settings a page may be split, but only between cells. HOME names the part of each moved setting.
MOST, HOME = 360_000, {}


@functools.cache
def warn(text):
    print(f"designs.toml: {text}", file=sys.stderr)


def shown(row, scale=1):
    if row is None:
        return ""
    value, scales = row["value"] * scale, {"B": ["B", "kB", "MB", "GB"], "ms": ["ms", "s"]}.get(row["unit"], [""])
    if row["unit"] == "ms" and 0 < value < 1:
        value, scales = value * 1000, ["µs"]
    step = 0
    while value >= 999.5 and step + 1 < len(scales):
        value, step = value / 1000, step + 1
    return f"{value:.3g} {scales[step]}".strip() if value < 999.5 else f"{value:,.0f} {scales[step]}".strip()


def markdown(head, lines):
    return "\n".join("| " + " | ".join(line) + " |" for line in [head, ["-"] + ["-:"] * (len(head) - 1)] + lines)


class Rows:
    """The rows by design, cell and the rest of the setting."""

    def __init__(self, rows, free):
        self.groups, self.free = {}, free
        for row in rows:
            group = self.groups.setdefault((row["design"], row["crate"], json.dumps(row["setting"])), {})
            group[row["what"]] = row

    def at(self, design, cell, crate=None):
        for (name, maker, setting), group in self.groups.items():
            setting = json.loads(setting)
            size = ("t", "n") if "t" in setting else ("signers", "keys")
            if name == design and tuple(map(setting.get, size)) == tuple(cell) and crate in (None, maker):
                yield {k: v for k, v in setting.items() if k not in (*size, "f", *self.free[name])}, group

    def every(self, design, cell, when, crate=None):
        wanted = {k: dict(zip("tn", cell)).get(v, v) for k, v in when.items()}
        return [g for rest, g in self.at(design, cell, crate) if rest == wanted]

    def find(self, design, cell, when, cost=None, crate=None):
        found = [g for g in self.every(design, cell, when, crate) if cost is None or cost in g]
        # Where a cell was measured both ways, the sealed and the packed form count.
        form = lambda group: [next(iter(group.values()))["setting"].get(k, 0) for k in ("sealed", "pack")]
        return max(found, key=form, default=None)


def link(design, entry, group):
    setting = next(iter(group.values()))["setting"]
    label = entry.get("label", "").format(**setting)
    at = slug(setting) or "all"
    name = f"[{design['name']}](designs/{HOME.get((design['id'], at), design['id'])}.md#{at})"
    return name + (f", {label}" if label else "") + (f" ({design['tag']})" if "tag" in design else "")


def exact(entry, cell):
    return entry.get("rate_at", {}).get(str(cell[0]), entry.get("rate"))


def factors(entry, group, cell):
    """What takes the luck of the runs out of costs ahead of the message, and out of online costs."""
    rate = exact(entry, cell)
    ahead = group["accept"]["value"] / rate if rate else 1
    if not (rate and "void" in entry and "void" in group):
        return ahead, ahead
    # A void attempt is prepared and meets no message, so online costs follow the rate among the other attempts.
    return ahead, ahead * (1 - entry["void"]) / (1 - group["void"]["value"])


def pooled(group, runs, once):
    """The rows with times at the mean bytes of all signatures, since bytes and the pass rate are such means and a time
    is a median over runs. Median and quartiles give the times of two or three runs. Two runs are weighed by all their
    bytes, since the slower one can send less online. Three are taken to rise with their bytes."""
    part, moved = lambda stem: group.get(f"{stem}-{once}", {"value": 0})["value"], {}
    online = "-later" if runs == 2 and "bytes-later" in group else "-online"
    for of_time, of_bytes in (("", "-later"), ("-online", online)) if runs in (2, 3) else ():
        for cost in ("cpu-party", "cpu-party-mean", "cpu-coordinator", "wall"):
            time, sent = group.get(cost + of_time), group.get("bytes" + of_bytes)
            if time and sent and part("bytes") < sent["low"] < sent["high"]:
                low, mean, high = (sent[end] - part("bytes") for end in ("low", "value", "high"))
                middle = time["value"] - part(cost)
                least, most = (middle + 2 * (time[end] - time["value"]) for end in ("low", "high"))
                value = least + (most - least) * (mean - low) / (high - low)
                if runs == 3:
                    # The bytes of the middle run follow from the mean if all runs send alike in total.
                    between = min(max(3 / mean - 1 / low - 1 / high, 1 / high), 1 / low)
                    value = median([least / low, middle * between, most / high]) * mean
                moved[cost + of_time] = time | {"value": value + part(cost)}
    return group | moved


def signing_line(rows, design, entry, cell):
    need = "bytes-keygen" if "signs" in entry else "bytes-later"
    found = (rows.find(design["id"], cell, when, need) for when in entry["when"])
    group = next((g for g in found if g), None)
    if group is None:
        return None
    setting = group[need]["setting"]
    if "signs" in entry:
        group = group | {k: v for k, v in rows.find(entry["signs"], cell, {}).items() if k not in group}
    # Costs that do not depend on the setting may stand under a shorter one, or under the design that shares the keys.
    bears = lambda g: next(iter(g.values()))["setting"].get("f", setting["f"]) == setting["f"]
    near = [g for rest, g in rows.at(design["id"], cell) if rest.items() <= setting.items() and bears(g)]
    near += [g for when in entry.get("more", []) for g in rows.every(design["id"], cell, when)]
    near += [g for rest, g in rows.at(entry.get("keys"), cell) if "variant" not in rest and "faults" not in rest]
    get = lambda cost: next((g[cost] for g in [group] + near if cost in g), None)
    first = rows.find(design["id"], cell, entry["first"], "bytes-first") if "first" in entry else None
    if "once" in entry and "bytes-" + entry["once"] not in group:
        print(f"designs.toml: no row bytes-{entry['once']} of {design['id']} at {cell}, so the line is not scaled", file=sys.stderr)
        entry = {k: v for k, v in entry.items() if k not in ("rate", "rate_at", "once")}
    ahead, online = factors(entry, group, cell)
    if exact(entry, cell) and "per_batch" not in entry:
        group, *near = (pooled(g, (get("store") or {}).get("runs"), entry.get("once")) for g in [group] + near)
    if "once" in entry:
        # A part that no refused attempt repeats has rows of its own and is not scaled. Where parties take turns, its mean
        # over the parties stands for the part of the busiest, which holds the luck of its turns.
        for cost in list(group):
            stem = re.sub("-later$|-online$", "", cost)
            if part := group.get(f"{stem}-{entry['once']}"):
                kept = group.get(f"{stem}-mean-{entry['once']}", part)
                group = group | {cost: group[cost] | {"value": group[cost]["value"] - part["value"] + kept["value"] / online}}

    rate, ends = exact(entry, cell), entry.get("per_batch", {}).get(str(cell[0]))

    def live(part):
        """An online cost and its factor. A row on one request of one attempt takes the attempts that a signature needs."""
        one = ends and get(part.replace("-online", "-request"))
        return (one, (1 - entry.get("void", 0)) / rate) if one else (get(part), online)

    def batches(row, signed, part):
        """The mean cost from the row on one batch, which gives this many signatures unless it ends early."""
        runs = 1 / ((1 - ends[str(row["setting"]["batch"])]) * signed(row["setting"]["batch"]))
        # The most bytes over the repeats are those of whole batches.
        whole = row["high"] if row["unit"] == "B" else row["value"]
        return shown(row | {"value": whole * runs + live(part)[0]["value"] * live(part)[1]})

    def both(cost, part, *whole):
        """A cost of both phases, whose online part takes its own factor."""
        if ends:
            return batches(next(filter(None, map(get, whole))), lambda size: size * rate, part)
        if ahead == online or not get(cost):
            return shown(get(cost), ahead)
        return shown(get(cost) | {"value": get(cost)["value"] * ahead + get(part)["value"] * (online - ahead)})

    mark = "†" if "rate" in entry else ""
    busiest = design.get("party") == "busiest"
    party = "cpu-party" if busiest or not get("cpu-party-mean") else "cpu-party-mean"
    beside = design.get("stored_with", [])
    stored = " + ".join(shown(row) for row in map(get, ["store", *([beside] if isinstance(beside, str) else beside)]) if row)
    said = design.get("tag", "") + design.get("remark", "")
    if "store-pool" in beside and get("store-pool") and re.search("not (counted )?under Stored", said):
        warn(f"{design['id']} shows store-pool under Stored, against its tag or remark")
    if "void" in entry and "void" not in group:
        warn(f"{design['id']} names void, and a setting has no such row")
    # A design with no relay shows the rows that count each copy of a message to all.
    sent = lambda cost: cost + "-copies" if design.get("copies") else cost
    at_first, keys = shown((first or group).get(sent("bytes-first"))), [get(sent("bytes-keygen")), get("rounds-keygen")]
    if ends and not first:
        warn(f"{design['id']} has no row on a first signature at {cell[0]} of {cell[1]}")
        at_first, keys = "", [None, None]
    elif ends:
        at_first = batches(first["bytes-batch"], lambda size: 1 - (1 - rate) ** size, "bytes-online")
        # The least mean over the repeats is that of one whole run only if no try ended early, since such a try lowers it.
        keys = [row | {"value": row["low"] / (1 - ends["key"])} for row in (first["bytes-keygen"], first["rounds-keygen"])]
    before = [get(f"{cost}-{design.get('keys_with')}") for cost in ("bytes", "rounds")]
    keygen = ", ".join(" + ".join(map(shown, filter(None, pair))) for pair in zip(keys, before) if pair[0])
    dealt = entry.get("dealt", design.get("dealt")) or not keygen and setting.get("keygen") == "dealt"
    keygen = "dealer" if dealt else keygen
    return [link(design, entry, group) + mark, str(setting["f"]),
            both(design.get("sent", sent("bytes-later")), sent("bytes-online"), "bytes-batch"),
            shown(*live(sent("bytes-online"))), at_first,
            shown(get("rounds-online"), online), shown(*live("wall-online")),
            both(party, party + "-online", party + "-batch", "cpu-party-batch"),
            both("cpu-coordinator", "cpu-coordinator-online", "cpu-coordinator-batch"), stored, keygen,
            shown(get("verify-bytes"))]


def signing_tables(rows, designs):
    used = set()
    for cell in CELLS:
        lines = []
        for kind, title in KINDS.items():
            entries = [(d, i, e) for d in designs.values() for i, e in enumerate(d.get("show", []))
                       if e.get("kind", d["kind"]) == kind]
            found = [(d["id"], i, line) for d, i, e in entries if (line := signing_line(rows, d, e, cell))]
            used |= {(name, i) for name, i, _ in found}
            if found:
                lines += [[f"**{title}**"] + [""] * len(HEAD)] + [line for _, _, line in found]
        yield f"### Signing, {cell[0]} of {cell[1]}\n\n" + markdown(["Design"] + HEAD, lines)
    measured = {name for name, _, _ in rows.groups}
    for design in designs.values():
        for i in range(len(design.get("show", []))):
            if design["id"] in measured and (design["id"], i) not in used:
                print(f"designs.toml: no row matches entry {i} of {design['id']}", file=sys.stderr)


def other_table(rows, designs, table):
    lines = []
    for cell in table["cells"]:
        for entry in table["rows"]:
            found = [g for w in entry["when"] if (g := rows.find(entry["design"], cell, w, None, entry.get("crate")))]
            # A column names its cost, its title, and the costs that stand in where a row has none of that name.
            # An entry may name another cost for a column.
            costs = [[entry.get("costs", {}).get(col[0], col[0])] + col[2:] for col in table["columns"]]
            values = [next((g[c] for g in found for c in names if c in g), None) for names in costs]
            if any(values):
                name = link(designs[entry["design"]], entry, found[0])
                lines.append([name, f"{cell[0]:,} of {cell[1]:,}"] + [shown(value) for value in values])
    kept = [i for i in range(len(table["columns"])) if any(line[2 + i] for line in lines)]
    head = ["Design", "T of N"] + [table["columns"][i][1] for i in kept]
    lines = [line[:2] + [line[2 + i] for i in kept] for line in lines]
    return f"### {table['title']}\n\n{table['text']}\n\n" + markdown(head, lines) if lines else ""


def places(design, crates, up):
    """Links to the note, the specification and the crates of a design."""
    links = [f"[{word}]({up}{design[field]})" for field, word in (("note", "page"), ("spec", "specification"))
             if field in design]
    return links + [f"[{name}]({up}{folder})" for name, folder in crates]


def about(design):
    suite = design["suite"][0].upper() + design["suite"][1:] + ". " if "suite" in design else ""
    return (suite + design.get("remark", "")).strip()


def page(design, rows, crates):
    words = [f"*{word}*: {meaning}" for word, meaning in design.get("words", {}).items()]
    text = [f"# Measured costs: {design['name']}",
            (about(design).replace("](../", "](../../") + " See the " + ", ".join(places(design, crates, "../../")) + ".").strip(),
            "[The rules of counting](../README.md) hold for all rows, which show raw values"
            + (" unless the remark above says otherwise" if "remark" in design else "") + ". The column Samples counts"
            " signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High"
            " span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat."
            + (" A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the"
               " 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean"
               " where fewer than a tenth of the signatures take much longer than the rest."
               if any(row["what"] == "wall-online-p90" for row in rows) else "")
            + (" Rows of whole validators follow [the rules of chain-sim](../../commonware/sim/README.md) instead."
               if any(row["crate"] == "chain-sim" for row in rows) else "")]
    text += ["Words in the settings: " + "; ".join(words) + "."] if words else []
    costs = [f"*{cost}*: {meaning}" for cost, meaning in design.get("costs", {}).items()]
    text += ["Costs of this design: " + "; ".join(costs) + "."] if costs else []
    made = {"measured": "measured", "computed": "computed from the counts of a run"}
    head, sections, listed = text, [], {}
    for setting in dict.fromkeys(json.dumps(row["setting"]) for row in rows):
        group = [row for row in rows if json.dumps(row["setting"]) == setting]
        title = ", ".join(f"{k} = {v}" for k, v in group[0]["setting"].items()) or "One setting"
        at, cell = slug(group[0]["setting"]) or "all", [group[0]["setting"].get(k) for k in "tn"]
        text = [f'<a id="{at}"></a>\n\n## {title}']
        # The rows of each run stand under its number, and a table gives its command.
        runs, used = {}, set()
        for row in group:
            runs.setdefault(json.dumps([row.get(k) for k in ["crate"] + SHARED], sort_keys=True), []).append(row)
        for run in runs.values():
            one = run[0]
            facts = (f"\x60{command(one)}\x60", f"{made[one['how']]}, {one['machine']['cores']}", f"\x60{one['flags']}\x60",
                     f"\x60{one['source']}\x60" + " (changed since)" * ("changed" in one), f"\x60{one['inputs']}\x60" if "inputs" in one else "")
            number = listed.setdefault(facts, len(listed) + 1)
            used.add(number)
            text.append(f"[Run {number}](#run-{number})")
            lines = [[f'<a id="{anchor(row)}"></a>{row["what"]}']
                     + [shown(row | {"value": row[end]}) for end in ("value", "low", "high")]
                     + [row["stat"], str(row["runs"])] for row in run]
            text.append(markdown(["Cost", "Value", "Low", "High", "Statistic", "Samples"], lines))
        sections.append((at, title, cell, "\n\n".join(text), used))
    return in_parts(design["id"], head, sections, listed)


def run_table(listed, used):
    """The runs behind a part of a page. Flags that all share stand once."""
    runs = [(number, facts) for facts, number in listed.items() if number in used]
    flags, reads = {facts[2] for _, facts in runs}, any(facts[4] for _, facts in runs)
    keep = [0, 1] + [2] * (len(flags) > 1) + [3] + [4] * reads
    names = ["Command", "How, on cores", "Flags", "Digest of the source", "Digest of stored files that it can read"]
    lines = [[f'<a id="run-{number}"></a>{number}'] + [facts[k] for k in keep] for number, facts in runs]
    return ("The rows come from these runs" + (f", built with the flags {flags.pop()}." if len(flags) == 1 else ".")
            + "\n\n" + markdown(["Run"] + [names[k] for k in keep], lines))


def in_parts(name, head, sections, listed):
    """The files of a page. A part ends where a cell ends, and the first lists the settings of the others."""
    size = lambda part: sum(len(section[3].encode()) for section in part)
    count, parts = -(-size(sections) // MOST), [[]]
    for section in sections:
        full = size(parts[-1]) + size([section]) / 2 > 0.94 * size(sections) / count
        if full and len(parts) < count and parts[-1][-1][2] != section[2]:
            parts.append([])
        parts[-1].append(section)
    names = [name] + [f"{name}-{i + 2}" for i in range(len(parts) - 1)]
    HOME.update({(name, section[0]): names[i] for i in range(1, len(parts)) for section in parts[i]})
    files = {}
    for i, part in enumerate(parts):
        text = list(head)
        if len(parts) > 1:
            links = [str(j + 1) if i == j else f"[{j + 1}]({other}.md)" for j, other in enumerate(names)]
            text.append("This page has parts: " + ", ".join(links) + ".")
        text.append(run_table(listed, set().union(*(section[4] for section in part))))
        text += [section[3] for section in part]
        if i == 0 and len(parts) > 1:
            moved = [section for other in parts[1:] for section in other]
            text.append("## Settings in the other parts\n\n" + "\n".join(
                f'- <a id="{at}"></a>[{title}]({HOME[name, at]}.md#{at})' for at, title, *_ in moved))
        files[names[i]] = "\n\n".join(text) + "\n"
    return files


def render():
    stored = load()
    plain(stored)
    if bare := sorted({row["crate"] for row in stored if "call" not in row}):
        sys.exit("rows with no record of their call: " + ", ".join(bare))
    key = tomllib.loads((HERE / "designs.toml").read_text())
    designs = {design["id"]: design for design in key["design"]}
    for name in sorted({row["design"] for row in stored} - designs.keys()):
        print(f"designs.toml: no entry for {name}", file=sys.stderr)
        designs[name] = {"id": name, "name": name, "kind": "part"}
    paths = {d[f] for d in designs.values() for f in ("note", "spec") if f in d}
    for path in sorted(paths.union(key["inputs"], *key["inputs"].values())):
        if not any(HERE.parent.glob(path)):
            print(f"designs.toml: no file {path}", file=sys.stderr)
    folders = {name: Path(package["manifest_path"]).parent.relative_to(HERE.parent)
               for workspace in ("code", "commonware") for name, package in packages(HERE.parent / workspace).items()}
    index, pages = [], {}
    for name, design in designs.items():
        mine = [row for row in stored if row["design"] == name]
        if mine:
            shared = {cost: meaning for cost, meaning in key["costs"].items() if any(row["what"] == cost for row in mine)}
            design["costs"] = design.get("costs", {}) | shared
            crates = [(c, folders[c]) for c in dict.fromkeys(row["crate"] for row in mine) if c in folders]
            pages |= page(design, mine, crates)
            index.append([f"[{design['name']}](designs/{name}.md)", design["kind"],
                          ", ".join(places(design, crates, "../")), about(design)])
    rows = Rows(stored, {name: key["free"] + design.get("free", []) for name, design in designs.items()})
    machines = sorted({f"{row['machine']['processor']} with {row['rustc']}" for row in stored})
    changed = sorted({row["crate"] for row in stored if "changed" in row})
    parts = ["All rows were measured on " + ", and on ".join(machines) + ". Each page names the cores and flags of its runs."
             + (f" The files of {', '.join(changed)} have changed since some of their runs, and the pages mark these." if changed else ""),
             *signing_tables(rows, designs), *(other_table(rows, designs, table) for table in key["table"]),
             "### All designs\n\n" + markdown(["Design", "Kind", "Where", "Remark"], index).replace("-:", "-")]
    text = (HERE / "README.md").read_text()
    head, tail = text.split(START)[0], text.split(END)[1]
    for old in (HERE / "designs").glob("*.md"):
        if old.stem != "moulin-quorum":  # written by hand, from runs of the programs in machine/
            old.unlink()
    for file, text in pages.items():
        (HERE / "designs" / f"{file}.md").write_text(text)
    (HERE / "README.md").write_text(head + START + "\n\n" + "\n\n".join(p for p in parts if p) + "\n\n" + END + tail)
