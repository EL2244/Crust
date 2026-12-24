"""brief.py [cleared]: shortens the output of a taint tool; accepted reports are counted by place. Fails if the tool does, or if an
operation has more accepted branches than the crate has declassified tests in it. With cleared, fails if anything is left in registers or
on the stack, or more on the heap than the public key takes after key generation and than none after the other operations."""
import collections, re, sys

accepted, bad, last, public, branches = collections.Counter(), False, "", 0, 0
for line in sys.stdin:
    last = line
    if m := re.match(r"\s+accepted ([^:]+): (.*)", line):
        places = re.findall(r"\b(?:kem|product|codec|hash)\.rs:\d+", m[2])[-1:] or re.findall(r"\bmod\.rs:\d+", m[2]) or re.findall(r"\w+\.rs:\d+", m[2])
        accepted[m[1], places[0] if places else re.sub(r"^\d+ bytes.*: | \d+ times.*", "", m[2])] += 1
        if m[1] == "branch":  # each runs once in each of three runs
            times, more = re.search(r" (\d+) times(?:, and (\d+) more)?", m[2]).groups()
            branches -= 1 + int(more or 0)
            if branches < 0 or int(times) > 3:
                print("     FAIL: a branch too many:", m[2])
                bad = True
    elif not line.startswith("not used"):
        print(re.sub(r", input \d+ reread.*", "", line), end="", flush=True)
    if m := re.match(r"(?:ok|FAIL) +\S+ e?(\d+)-(\w+) ([\w-]+)", line):
        n = int(m[1])
        sec, d = {640: (16, 15), 976: (24, 16), 1344: (32, 16)}[n]
        public = (m[3] in ("generate", "seed")) * (16 + d * n + 16 * n + sec + 16 + 176 * (m[2] == "AES"))  # pk, B^T, pkh, seedA, its key schedule
        branches = 1 if m[3] in ("seed", "refuse-seed") else 2
    left = dict(re.findall(r"(stack|heap|elsewhere|registers):? (\d+)", line)) if re.search("left|accepted heap", line) and "accepted left" not in line else {}
    if sys.argv[1:] and any(int(x) > public * (where == "heap") for where, x in left.items()):
        print("     FAIL: more is left than the public key")
        bad = True
for (kind, place), n in sorted(accepted.items()):
    print(f"accepted {kind} at {place}: {n} reports")
sys.exit(bad or not re.search(r"^[1-9]\d* operations.* 0 with reports", last))
