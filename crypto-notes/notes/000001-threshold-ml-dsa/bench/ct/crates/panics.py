"""panics.py FILE [ACCEPT]: a line for --accept that names the jumps to or over a panic, such as checks of overflow, where no call panics.
With ACCEPT it is for Valgrind on a copy without line tables, which shows addresses, and the branches of ACCEPT are named by address too."""
import re, subprocess, sys
run = lambda *command: subprocess.run([*command, sys.argv[1]], capture_output=True, text=True).stdout
code = re.findall(r"^ *([0-9a-f]+):\t(\S+)[ \t]*(.*)$", run("objdump", "-d", "--no-show-raw-insn"), re.M)
at = {a: i for i, (a, _, _) in enumerate(code)}
panic = set(re.findall(r"^0*(\w+) . .*(?:panic|_fail)", run("nm"), re.M))
slots = {slot for slot, to in re.findall(r"^0*(\w+) .*RELATIVE +(\w+)$", run("readelf", "-rW"), re.M) if to in panic}
target = lambda x: x.split(" <")[0].split()[-1]


def panics(i):  # a few instructions, then a call of a panic, directly or through a table
    i += next(k for k in range(9) if k == 8 or re.match(r"j|call|ret|b$|b\.|bl|br|[ct]bn?z", code[i + k][1]))
    return code[i][1] in ("call", "bl") and target(code[i][2]) in panic | slots


jumps = {a: x for a, op, x in code if re.match(r"j(?!mp)|b\.|[ct]bn?z", op)}
checks = [a for a, x in jumps.items() if panics(at.get(target(x), 0)) or panics(at[a] + 1)]
if len(sys.argv) == 2:
    print(r": branch: .*\[0x(" + "|".join(checks) + ") ")
else:
    lines = subprocess.run(["addr2line", "-afipsCe", sys.argv[1], *jumps], capture_output=True, text=True).stdout
    places = dict(re.findall(r"^0x0*(\w+): (.*(?:\n .*)*)", lines, re.M))
    rules = re.findall(r"^(.*): branch: (.*?) +#", open(sys.argv[2]).read(), re.M)
    for call, found in [("", checks)] + [(call, [a for a in places if re.search(place, places[a])]) for call, place in rules]:
        print(call + r": branch: [^?]* \?:0x(" + "|".join(found).upper() + r")\b")
