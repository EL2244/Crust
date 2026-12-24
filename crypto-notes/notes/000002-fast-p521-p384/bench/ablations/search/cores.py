"""Models of cores for model.c: pipes and latencies by class (forms.CLASSES), and the sizes that bound the window.
The numbers are readings of small probes on each processor; where none was made, a neighbour's."""
import re
import forms
# class: pipes, latency, the same at 512 bits, cycles that a 512-bit operation holds its pipe.  AMD: pipes 0 to 3, of which 0, 2 and 1, 3 share a scheduler.
M, S, P, A = 0b0011, 0b1100, 0b0110, 0b1111
scalar = dict(none=0, ialu=1, imul=3, icarry=1, kalu=1, ishift=1)
zen = lambda cost, **t: {k: (0, v, 0, v, 1) for k, v in scalar.items()} | {k: (p, a, p, b, cost) for k, (p, a, b) in t.items()}
common = dict(alu=(A, 1, 1), shift=(S, 1, 1), madd=(M, 4, 4), fma=(M, 4, 4), fmul=(M, 3, 3), mulu=(M, 3, 3), shrd=(M, 2, 2), mshift=(M, 3, 3), shufb=(P, 2, 2), perm=(P, 4, 4), permv=(P, 4, 5),
              perm2b=(P, 4, 5), reduce=(S, 6, 6), tok=(M, 3, 3), fromk=(A, 1, 1), togpr=(0, 3, 3), fromgpr=(0, 3, 3), blendv=(M, 1, 1), rot=(M, 2, 2), gf=(M, 3, 3), insert=(P, 1, 1), splat=(P, 1, 1), dup=(P, 2, 2))
ZEN4 = zen(2, **common, fadd=(S, 3, 3), shufd=(0b1110, 1, 1), align=(P, 3, 4), shufi=(P, 3, 4))
ZEN5 = zen(1, **common, fadd=(S, 2, 2), shufd=(A, 1, 1), align=(P, 3, 5), shufi=(P, 3, 5))
ZEN3 = zen(1, **dict(common, mulu=(0b1001, 3, 3), shift=(P, 1, 1), shufb=(P, 1, 1), perm=(0b0010, 6, 6), permv=(0b0010, 8, 8)), fadd=(S, 3, 3), shufd=(P, 1, 1), align=(P, 1, 1), shufi=(0b0010, 3, 3))
# Intel: ports 0, 1, 5 as bits 0, 1, 2; port 1 is closed in code with 512-bit operations
intel = lambda **t: {k: (0, v, 0, v, 1) for k, v in scalar.items()} | {k: (p, a, z, a, 1) for k, (p, z, a) in t.items()}
base = dict(alu=(7, 5, 1), shift=(3, 1, 1), madd=(3, 5, 4), fma=(3, 5, 4), fmul=(3, 5, 4), mulu=(3, 5, 5), shrd=(3, 1, 1), mshift=(4, 4, 3), shufb=(6, 4, 1), shufd=(6, 4, 1), perm=(4, 4, 3), permv=(4, 4, 3),
            align=(4, 4, 3), shufi=(4, 4, 3), perm2b=(4, 4, 5), insert=(4, 4, 3), splat=(4, 4, 3), reduce=(3, 5, 8), tok=(4, 4, 3), fromk=(7, 5, 1), togpr=(1, 1, 3), fromgpr=(4, 4, 3), blendv=(7, 5, 2), rot=(3, 1, 1), gf=(3, 5, 5), dup=(0, 0, 0))
ICX, GLC = intel(**base, fadd=(3, 5, 4)), intel(**dict(base, reduce=(3, 5, 4)), fadd=(6, 5, 2))
# dispatch width, reorder buffer, schedulers and their entries, the queue before them, vector loads a cycle and cycles for two stores (up to 256 bits, 512 bits),
# latency of a load and from a stored value to its load, extra cycles behind a multiply-add, younger entries from which a one-cycle result comes a cycle late,
# Intel's rule for ports, free vector registers, difference of pending counts below which pipes are taken in turn, a fused product on pipe 1 blocks the store,
# one result a cycle from a pipe, pipes bound at dispatch, each set of pipes has a turn of its own, age of the counts, instructions a cycle into the queue,
# operations, loads and stores together in 100 cycles (256 bits; a broadcast counts half)
CORES = dict(zen3=(ZEN3, 6, 256, 2, 32, 64, 2, 1, 2, 2, 7, 10, 12, 0, 0, 0, 0, 128, 4, 1, 0, 1, 1, 2, 6, 0), zen4=(ZEN4, 6, 320, 2, 32, 64, 2, 1, 2, 4, 7, 10, 12, 0, 0, 0, 0, 128, 4, 0, 0, 1, 1, 2, 6, 0),
             zen5=(ZEN5, 6, 448, 2, 38, 96, 2, 2, 1, 2, 7, 10, 12, 0, 0, 10, 0, 352, 4, 0, 0, 0, 1, 2, 8, 0), skx=(ICX, 4, 224, 1, 97, 4, 2, 2, 2, 2, 7, 7, 7, 1, 2, 0, 1, 136, 1, 0, 0, 0, 0, 1, 4, 0),
             icx=(ICX, 5, 352, 1, 160, 5, 2, 2, 2, 2, 7, 8, 7, 1, 2, 0, 1, 192, 1, 0, 0, 0, 0, 1, 5, 0), glc=(GLC, 6, 512, 1, 97, 6, 3, 2, 1, 2, 7, 7, 7, 1, 2, 0, 1, 300, 1, 0, 0, 0, 0, 1, 6, 425))
# Intel's clock falls when a weighted count of operations a cycle reaches a threshold.  For IFMA kernels at 256 bits, after the fits of bench/clock (weights.txt, rounded; fits.txt):
# the threshold; a multiplication, addition, shift, permutation; a load, memory operand, broadcast, store; a scalar instruction.
# Not fitted or not settled: a memory operand on Ice Lake counts as a load, a permutation on Granite Rapids and a ternary logic operation as an addition.
HEAT = dict(icx=(2.20, 1, 0, 0, 0, 0.35, 0.35, 0, 0.7, 0), spr=(3.30, 1.26, 0.99, 0.94, 0.74, 1, 0.70, 0.62, 0.89, 0.39), gnr=(3.54, 1.07, 0.95, 0.87, 0.95, 1, 0.86, 0.65, 0.96, 0.5))
KINDS = ["madd fma fmul mulu gf reduce", "alu fadd blendv fromk", "shift shrd rot"]


def heat(spec):
    """for NAME or NAME:SHARE: the count a cycle to stay under, the weights of memory and scalar work, and a weight for each class"""
    if not spec: return [0] * (6 + len(forms.CLASSES))
    name, _, share = spec.partition(":")
    threshold, *w = HEAT[name]
    kind = lambda c: next((w[i] for i, k in enumerate(KINDS) if c in k.split()), 0 if c == "none" else w[8] if c in scalar else w[3])
    return [threshold * float(share or 1)] + w[4:] + [kind(c) for c in forms.CLASSES]


def here():
    cpu = open("/proc/cpuinfo").read()
    family, model = (int(re.search(k + r"\s*: (\d+)", cpu)[1]) for k in ("cpu family", "model"))
    return "zen5" if family == 26 else ("zen4" if model >= 16 and model not in range(0x20, 0x60) else "zen3") if family == 25 else "skx" if model == 85 else "icx" if model in (106, 108, 125, 126) else "glc"


def numbers(core):
    table, *sizes = CORES[core]
    return sizes + [len(forms.CLASSES)] + [x for k in forms.CLASSES for x in table[k]]
