#!/bin/bash
# lists-vectors.sh: compares each value in the first part of Refine/Chain/Witness/Vectors/Data.lean with the line of the same
# name in commonware/core/vectors/lists.txt. The file must hold nothing but values, and those of that part must bear the names that
# the script lists. Then it changes the Lean text, by one digit of each value in turn and by six other forms, and each change must be seen.
# VECTORS names the file if it lies elsewhere. Exit 0 is a pass.
set -euo pipefail
ties=$(dirname "$(cd "$(dirname "$0")" && pwd)")
python3 - "$ties/Refine/Chain/Witness/Vectors/Data.lean" "${VECTORS:-$ties/../../commonware/core/vectors/lists.txt}" <<'END'
import re, sys
text = open(sys.argv[1], encoding="utf-8").read()
lines = dict(l.strip().split(" = ") for l in open(sys.argv[2]) if not l.startswith("#"))
HEAD = r"import Fips204[.]Witness[.]Vectors\n/-! #(?:[^/]|(?<!-)/(?!-))*-/\nnamespace Refine[.]Chain[.]Witness[.]Vectors\nopen Fips204 \(Bytes\)\nopen Fips204[.]Witness \(hex\)\n\n"
VALUE = r"/-- ([\w ,.]+) -/\ndef (\w+) : Bytes := hex (\d+) 0x([0-9a-f]+)\n"
NAMES = dict(x.strip().split(": ") for x in """seedA0: seed of member 0 in term a; seedA1: seed of member 1 in term a; seedA2: seed of member 2 in term a;
seedA3: seed of member 3 in term a; seedB2: seed of member 2 in term b; seedB3: seed of member 3 in term b;
seedB4: seed of member 4 in term b; seedB5: seed of member 5 in term b; id0: identity 0; sumA: committee a, encoded;
digestB: committee b; header0: header 0, encoded; digest0: header 0; header9: header 9, encoded; digest9: header 9;
header10: header 10, encoded; digest10: header 10; nullifyText: nullify, message of member 2; sumNullify: nullify, signature;
finalizeText: finalize, message of member 2; attestText: attest, message of member 2;
sumFinal9: finalization of header 9 by members 0, 2 and 3; sumAttest9: attestations of header 9 by members 0, 1 and 2""".split(";"))
def differ(text):
    part = re.fullmatch(rf"{HEAD}/-! ## Lines of the file -/\n\n((?:{VALUE})+)\n/-! ## Values written out -/\n\n(?:{VALUE})+\nend Refine[.]Chain[.]Witness[.]Vectors\n", text)
    rows = re.findall(VALUE, part[1]) if part else []
    names = [n for n, _, _, _ in rows]
    return names, [n for n, d, k, v in rows if lines.get(n) != v or len(v) != 2 * int(k) or NAMES.get(d) != n or names.count(n) > 1] if part else ["the form"]
names, wrong = differ(text)
turned = lambda m: m[0][:-1] + "%x" % (int(m[0][-1], 16) ^ 1)
changes = [(n, re.sub(rf"(?<=/-- {n} -/\n).*", turned, text, count=1)) for n in names]
at = text.index("/-! ## Values written out")
changes += [(x, text[:at] + x + "\n" + text[at:]) for x in ("abbrev x : Bytes := hex 1 0x00", "private def x : Bytes := hex 1 0x00", "@[simp] def x : Bytes := hex 1 0x00")]
changes += [("a comment", text.replace("/-- ", "/-\n/-- ", 1).replace("/-! ## Values written out", "-/\n/-! ## Values written out", 1))]
changes += [("a namespace", text.replace("namespace Refine", "namespace Other.Refine")), ("a name", text.replace("def seedA0", "def seedA9"))]
unseen = [n for n, changed in changes if not differ(changed)[1]]
print("values", len(names), "differ", wrong, "changes not seen", unseen)
sys.exit(0 if len(names) == len(NAMES) == 23 and not wrong and not unseen else 1)
END
echo pass
