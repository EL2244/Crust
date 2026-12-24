#!/usr/bin/env python3
"""forms.py < OUTPUT: what works on secrets in the output of STEPTAINT_KINDS=1 STEPTAINT_LOADS=plain taint.sh steptaint.

First the instructions of the crate and the adapter that read a secret in some configuration, and those of them that Intel does not
list, with their operands and operations. Then the plain loads of secret words in the configuration icx: place, operations, number of instructions.
Fails unless all 756 operations of the first run pass."""
import collections, re, sys, textwrap

# The instructions met here that are on Intel's list of instructions with data-independent timing (10 May 2022).
LISTED = """add and andn cmp dec imul lea mov movzx neg or pop push sar sbb setne shl shlx shr shrx sub test vaesenc vaesenclast vbroadcasti128
vbroadcasti32x4 vextracti128 vextracti32x4 vinserti128 vmovd vmovdqa vmovdqa64 vmovdqu vmovdqu64 vmovq vpackuswb vpaddd vpaddq vpaddw
vpand vpandn vpblendd vpblendw vpcmpgtw vperm2i128 vpermi2w vpermq vpextrb vpextrq vpinsrb vpinsrq vpinsrw vpmovdw vpmovzxwd vpmullw vpor
vprolq vprolvq vpshufb vpshufd vpslld vpsllq vpsllvd vpsllvq vpsllw vpsraw vpsrld vpsrlq vpsrlvd vpsrlvq vpsrlw vpsubw vpternlogq
vpunpckhdq vpunpckhqdq vpunpckhwd vpunpckldq vpunpcklqdq vpunpcklwd vpxor vpxorq vshufi64x2 xor""".split()
INNER = re.compile(r"(load_le64|store_lanes|bytes_eq|copy_\w+)\b")  # a load is placed at the caller of these

met, loads, count = collections.defaultdict(set), collections.defaultdict(lambda: (set(), set())), 0
for line in sys.stdin:
    if m := re.match(r"== (\w+): (\w+)", line):
        configuration, first = m[1], m[2] == "keys"  # the run in which public inputs are public
    elif m := re.match(r"ok +\S+ \S+ ([\w-]+):", line):
        operation, count = m[1].removesuffix("-with"), count + first
    elif first and (m := re.match(r" +kind (?:E?VEX_)?(\w+) on secrets", line)):
        met[m[1].lower()].add(operation)
    elif first and configuration == "icx" and (m := re.match(r" +plain load: (.*) \[(0x\w+) ", line)):
        frames = [re.sub(r"<.*>| at \S+\.S:\d+", "", f) for f in re.split(" in | called from ", m[1])]
        place = " in ".join([f for f in frames[:1] if f.startswith("__")] + [f for f in frames if not INNER.match(f) and f[:2] != "__"][:1])
        loads[place][0].add(operation)
        loads[place][1].add(m[2])
print(textwrap.fill("on secrets: " + " ".join(sorted({m.split("_")[0] for m in met})), 120, subsequent_indent="    "))
print("\nnot on Intel's list")
for form, operations in sorted(met.items()):
    if form.split("_")[0] not in LISTED:
        print(form, " ".join(sorted(operations)), sep=" | ")
print("\nplain loads")
for place, (operations, addresses) in sorted(loads.items()):
    print(place, " ".join(sorted(operations)), len(addresses), sep=" | ")
print("PASS" if count == 756 else "FAIL")
sys.exit(count != 756)
