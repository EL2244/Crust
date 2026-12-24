"""Maps the call stacks that a run of scripts/taint.sh reported to lines of source, and compares them with
public.txt and with results/taint.tsv."""
import functools, os, pathlib, re, subprocess, sys

tool, cpu, profile, work = *sys.argv[1:4], pathlib.Path(sys.argv[4])
here = pathlib.Path(__file__).parent


def stacks():
    """Each call stack as a list of "file:line", with the innermost frame first and inlined calls unfolded."""
    for path in (work / "run/sites").iterdir():
        if tool == "memcheck":
            for error in re.findall(r"<error>.*?</error>", path.read_text(), re.S):
                # These kinds concern the names of files, and memory that is still in use at the end.
                if not re.search("<kind>(SyscallParam|Leak)", error):
                    frames = re.findall(r"<frame>.*?</frame>", error.split("</stack>")[0], re.S)
                    part = lambda name, frame: "".join(re.findall(f"<{name}>(.*)</{name}>", frame))
                    stack = [f"{part('dir', f)}/{part('file', f) or part('fn', f)}:{part('line', f)}" for f in frames]
                    # The instruction, with the calls that are inlined at it.
                    inlined = sum(part("ip", f) == part("ip", frames[0]) for f in frames)
                    yield stack, (part("obj", frames[0]), part("fn", frames[inlined - 1]), *stack[:inlined]), part("ip", frames[0])
            continue
        found = [line.split() for line in set(path.read_text().splitlines())]
        addresses = sorted({address for stack in found for address in stack})
        program = work / "target/x86_64-unknown-linux-gnu" / profile / path.name
        listing = subprocess.run(["addr2line", "--addresses", "--inlines", "--exe", program],
                                 input="\n".join(addresses), capture_output=True, text=True, check=True).stdout
        lines = dict(zip(addresses, re.split(r"^0x\w+\n", listing, flags=re.M)[1:], strict=True))
        for compares, *stack in found:
            yield ["/memcmp:"] * int(compares, 16) + re.findall(r"^\S+", "".join(map(lines.get, stack)), re.M), 0, 0


@functools.cache
def source(frame):
    """The file, function and text of a line in the workspace. The body of a guarded function has its name."""
    found = re.search(r"crates/((?:faest|tf-\w+)/\S+):([1-9]\d*)", frame)
    if found:
        lines = (work / "crates" / found[1]).read_text().splitlines()[:int(found[2])]
        return found[1], ["", *re.findall(r"\bfn (\w+?)(?:_inner)?\b", "\n".join(lines))][-1], lines[-1].strip()


# What these do with a value is charged to the line that calls them. So is derived code, which has the line of
# its attribute or of a field.
HELPERS = r"tf-core/src/(alloc|bits|bits/product|ct|gf128)\.rs|tf-net/src/error\.rs|tf-mpc/src/shared\.rs" \
          r"|tf-threshold/src/codec\.rs|tf-cli/src/main\.rs|.*:(leaf_node|find_or_push|hex|sample_by_rejection)$" \
          r"|tf-core/src/mlkem/mod.rs:expand"
is_helper = lambda file, function, text: re.match(HELPERS, f"{file}:{function}") \
    or re.match(r"#\[derive|static ALLOCATOR|(pub )?\w+: [\w\[\]; ]+,$", text)

sites, early, jumps = set(), set(), {}
for stack, place, address in stacks():
    lines = list(filter(None, map(source, stack)))
    caller = next((line for line in lines if not is_helper(*line)), lines[0] if lines else (stack[0], "", ""))
    site = "{}:{}: {}".format(*caller)
    sites.add(site)
    # A comparison that may stop early: memcmp, a branch inside the loop of ct::eq, or two jumps for one test.
    inside = [frame for frame in stack if "/tf-core/src/ct.rs" in frame]
    if re.search("/(bcmp|memcmp):", stack[0]) or inside and inside != stack[:1] \
            or jumps.setdefault(place, address) != address:
        early.add(site)

planted = {site.split(":")[1] for site in sites if "/bin/library/" in site and "planted" in site.split(":")[1]}
column = f"{tool} {cpu} {profile}" + " divisions" * ("planted_division" in planted)
expected = {"lookup", "branch", "comparison", "after_a_file", "top_of_mask",
            *["selection", "top_of_product"] * (tool == "memcheck")}
faults = [f"the control planted_{name} was not seen" for name in expected if f"planted_{name}" not in planted]
sites = {site for site in sites if site.split(":")[1] not in planted}

outcomes, values = (here / "public.txt").read_text().split("\n# Values\n")
outcomes, values = ({line for line in part.splitlines() if line[:1] not in "#"} for part in (outcomes, values))
faults += [f"not in public.txt: {site}" for site in sites - outcomes - values]
faults += [f"a comparison may stop early: {site}" for site in early & outcomes]

# In the table, 1 stands for a line that every stored run of a column saw, and ~ for one that some saw.
table = here.parent.parent / "results/taint.tsv"
header, *rows = [line.split("\t") for line in table.read_text().splitlines()] if table.exists() else [["site"]]
stored = {name: {row[0]: row[i] for row in rows if row[i] != "0"} for i, name in enumerate(header) if i}
if os.environ.get("STORE") and not faults:
    before = stored.get(column, dict.fromkeys(sites, "1"))
    stored[column] = {site: before.get(site, "~") if site in sites else "~" for site in sites | before.keys()}
    rows = [[site, *(seen.get(site, "0") for seen in stored.values())] for site in sorted(set().union(*stored.values()))]
    table.write_text("".join("\t".join(row) + "\n" for row in [["site", *stored], *rows]))
elif not os.environ.get("STORE"):
    faults += [f"in public.txt, but in no stored run: {site}" for site in (outcomes | values) - {row[0] for row in rows}]
    always = {site for site, mark in stored.get(column, {}).items() if mark == "1"}
    faults += [f"seen by the stored runs, but not now: {site}" for site in always - sites]
    if column not in stored:
        print(f"results/taint.tsv has no column '{column}'")
print(*sorted(faults), sep="\n")
print(f"{column}: {len(sites)} lines depend on marked values, {len(planted)} controls seen, {len(faults)} faults")
sys.exit(bool(faults))
