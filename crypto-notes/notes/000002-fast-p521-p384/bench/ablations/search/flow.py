"""What instructions read and write, and which of them may move."""
import re
from asm import Ins, effects, is_call, is_jump, is_ret, parse_line

FLAGS = "COZ"                                       # carry, overflow, all others
_ALL = re.compile(r"(add|adc|sub|sbb|and|andn|or|xor|neg|cmp|test|bt|bzhi|bextr|bls.|blsmsk|tzcnt|lzcnt|popcnt|i?mul|sh[lr]d?|sa[lr]|r[oc][lr])[bwlq]?$"
                  r"|v?ptest$|vtestp|kortest|ktest|v?u?comis|v?pcmp[ei]str")
_FIXED = re.compile(r"push|pop[wlqf]*$|leave|.fence|vzero|v?ldmxcsr|v?stmxcsr|endbr|ud2|stos|movs[bwlq]$|cpuid|rd")
_NONE = re.compile(r"(mov|movabs|mov[sz][bwl]|movbe|lea|mulx|sh[lr]x|sarx|rorx|pdep|pext|not|bswap|xchg)[bwlq]?$|cqto$|cltq$|nop|prefetch"
                   r"|[vk]|p[a-z]+$|movdq[au]$|mov[au]p[sd]$|mov[hl]p[sd]$|movd$")                 # leave the flags alone
_CONDITION = dict.fromkeys("s ns e ne z nz".split(), "Z") | dict.fromkeys("b c ae nc nb nae".split(), "C") | \
    dict.fromkeys("o no p np pe po a na be nbe l nl ge nge g ng le nle".split(), FLAGS)


class Refused(Exception):
    pass


def require(holds, why):
    if not holds: raise Refused(why)


def is_nop(i):
    return i.op.startswith("nop") or i.op in ("wait", "fwait") or i.op.startswith("xchg") and i.ops[0] == i.ops[1] == "%ax"


def flags(i):
    """flags read, flags written; None for a mnemonic that is not known. A flag that may pass through counts as read and written."""
    op = i.op
    if re.match("adcx[lq]?$", op): return "C", "C"
    if re.match("adox[lq]?$", op): return "O", "O"
    if re.match("(clc|stc)$", op): return "", "C"
    if op == "cmc": return "C", "C"
    if re.match("(inc|dec)[bwlq]?$", op): return "", "OZ"
    if m := re.match(r"(cmov|set)(\w+)$", op):
        c = _CONDITION.get(m[2]) or m[1] == "cmov" and m[2][-1] in "wlq" and _CONDITION.get(m[2][:-1])
        return (c, "") if c else None
    if _ALL.match(op):
        if re.match("r[oc][lr]", op): return FLAGS, FLAGS
        if re.match("bt[wlq]?$", op): return "OZ", FLAGS
        if re.match("sh|sa", op) and len(i.ops) > 1 and not (i.ops[0][0] == "$" and int(i.ops[0][1:], 0) % 32): return FLAGS, FLAGS     # a count of 0 leaves them
        return "C" * bool(re.match("adc|sbb", op)), FLAGS
    return ("", "") if _NONE.match(op) or op in ("wait", "fwait") else None


def registers(i):
    """registers read, registers written"""
    if is_nop(i): return set(), set()
    rd, wr = map(set, effects(i))
    if i.op[0] != "v": rd |= {r for r in wr if r[0] == "v"}       # the older encoding keeps the upper part
    return rd, wr


def movable(i):
    return isinstance(i, Ins) and flags(i) is not None and not (is_call(i.op) or is_ret(i.op) or is_jump(i.op) or _FIXED.match(i.op) or i.pre.startswith(("rep", "lock"))
                                       or "rsp" in registers(i)[1] or "(%rip)" in i.ops[-1:][0:1] or "%rip" in "".join(i.ops) and "$" in i.ops[0] and i.op[0] != "v")


def code(text):
    """[(line number, item)] of the instructions, labels and directives of a kernel file"""
    out, inside = [], False
    for n, l in enumerate(text.split("\n")):
        if l.startswith("#@ code"): inside = True
        elif l.startswith("#@ data"): break
        if inside and (it := parse_line(l)): out.append((n, it))
    return out
