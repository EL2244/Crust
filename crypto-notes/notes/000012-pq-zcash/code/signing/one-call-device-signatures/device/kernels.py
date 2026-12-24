# Writes build/kernels.s (Thumb-2) and build/tables.h: field products, the bitsliced transform and the constants of the
# signer.
#
# Run as `python3 kernels.py`. It writes both files into build/ and prints the total weights of DUAL and BASIS and
# how many lines some of the kernels have.
#
# The field K is GF(2^64) with modulus x^64 + x^4 + x^3 + x + 1. The points of the transform are omega(x), sums of
# elements of a Cantor basis. An element is bitsliced into 64 words, one per coordinate in BASIS, and bit r of a word
# belongs to row r. BASIS is built from the Cantor basis so that a twiddle in GF(2^8) is one 8 x 8 matrix repeated
# on every run of 8 coordinates, and the product becomes XORs between registers. Changes of basis are compiled by a
# search over groupings of the inputs. Carry-less products use integer products of words with holes (T. Pornin's method).
# tables.h holds the source lists for squaring and the dual basis, the conjugates of KAPPA, the fixed keys of the
# standard mode and known-answer values.
import os, random, itertools
from collections import deque
from functools import reduce
from operator import xor

# x^64 + x^4 + x^3 + x + 1
POLY = 1 << 64 | 27


def mul(a, b):
    """The product a b in K, by shift and add."""
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> 64:
            a ^= POLY
    return r


def frob(a, n=1):
    """a^(2^n) in K."""
    for _ in range(n):
        a = mul(a, a)
    return a


def inv(a):
    """1/a in K, as a^(2 + 4 + ... + 2^63) = a^(2^64 - 2)."""
    r = 1
    for _ in range(63):
        a = mul(a, a)
        r = mul(r, a)
    return r


def tr(a):
    """The trace of a from K to GF(2): the sum of its 64 conjugates."""
    s = 0
    for _ in range(64):
        s ^= a
        a = mul(a, a)
    return s


def solver(cols):
    """Coordinates of a vector over the independent vectors cols, or None.

    Returns the solving function and the rank of cols. A coordinate vector is a bit mask: bit i is the
    coefficient of cols[i].
    """
    # pivots[bit length] = (reduced vector, mask of the cols that sum to it)
    pivots = {}
    for i, v in enumerate(cols):
        p = 1 << i
        while v:
            t = v.bit_length()
            if t not in pivots:
                pivots[t] = (v, p)
                break
            v ^= pivots[t][0]
            p ^= pivots[t][1]

    def coords(v):
        p = 0
        while v:
            if v.bit_length() not in pivots:
                return None
            w, q = pivots[v.bit_length()]
            v ^= w
            p ^= q
        return p

    return coords, len(pivots)


# AS(y): an x with x^2 + x = y, or None. Cantor basis: CANTOR[i+1]^2 + CANTOR[i+1] = CANTOR[i], taking the root
# with bit 0 clear (the two roots differ by 1).
AS = solver([mul(1 << i, 1 << i) ^ 1 << i for i in range(64)])[0]
CANTOR = [1]
for i in range(15):
    CANTOR.append(AS(CANTOR[-1]) & ~1)


def omega(x):
    """The point with index x < 2^16: the sum of CANTOR[i] over the bits i of x."""
    r = 0
    for i in range(16):
        if x >> i & 1:
            r ^= CANTOR[i]
    return r


KAPPA = inv(5)
# G solves against the matrix of the form Tr(kappa xi^i xi^j), so DUAL[j] is the dual basis of the powers of xi.
G = solver([sum(tr(mul(mul(KAPPA, 1 << i), 1 << j)) << i for i in range(64)) for j in range(64)])[0]
DUAL = [G(1 << i) for i in range(64)]  # Tr(kappa xi^i DUAL[j]) = [i = j]
# The sliced basis: K over GF(2^16) over GF(2^8). A twiddle in GF(2^8) acts alike on each run of 8 coordinates.
# SUB: the 16 products of subsets of CANTOR[1], CANTOR[2], CANTOR[4], CANTOR[8], with the subset given by the index
# bits.
SUB = [1]
for b in (1, 2, 4, 8):
    SUB += [mul(x, CANTOR[b]) for x in SUB]
# BASIS[16 l + s] = xi^l SUB[s]; COORD gives coordinates over BASIS as a 64-bit mask.
LAM = [1, 2, 4, 8]
BASIS = [mul(l, x) for l in LAM for x in SUB]
COORD, rank = solver(BASIS)
assert rank == 64


def matrix(c, n):
    """cols[j]: the coordinates of c times basis element j, for j < n.

    None if some product leaves the span of the first n basis elements.
    """
    m = [COORD(mul(c, x)) for x in BASIS[:n]]
    return m if all(x >> n == 0 for x in m) else None


# Number of set bits.
wt = lambda x: bin(x).count('1')
# A Thumb function named n in its own section, with body b; ';' separates the instructions of b.
fn = lambda n, b: (
    '.section .text.%s,"ax"\n' '.global %s\n' '.type %s,%%function\n' '.thumb_func\n' '%s:\n' '%s\n' '.size %s,.-%s\n'
) % (n, n, n, n, b.replace(';', '\n'), n, n)


def thin(cols, price):
    """XORs among the source registers that thin the matrix: after s_a ^= s_b, column b becomes b + a.

    Greedy: take the pair that removes the most set bits, while that gain is above price (the cost of the XOR,
    and of undoing it where the sources are reused). Returns the thinned columns and the pairs (a, b) in order.
    """
    cols = list(cols)
    ops = []
    while True:
        g, a, b = max((wt(cols[b]) - wt(cols[a] ^ cols[b]), a, b) for a in range(8) for b in range(8) if a != b)
        if g <= price:
            return cols, ops
        cols[b] ^= cols[a]
        ops.append((a, b))


# S: eight source words (one run of 8 coordinates of src) in r2-r9. T: four destination words in r10-r12, lr.
S = ['r%d' % i for i in range(2, 10)]
T = ['r10', 'r11', 'r12', 'lr']
SL = '{r2-r9}'
TL = '{r10-r12,lr}'


def quads(cols, n):
    """Adds the sources S into n destination words at r0, four at a time.

    Output q + i gets S[j] where bit q + i of cols[j] is set. r0 advances by 4 n bytes.
    """
    b = ''
    for q in range(0, n, 4):
        b += (
            'ldm r0,%s;' % TL
            + ''.join('eor %s,%s;' % (T[i], S[j]) for i in range(4) for j in range(8) if cols[j] >> q + i & 1)
            + 'stm r0!,%s;' % TL
        )
    return b


def twiddle(c, fly):
    """f(dst, src, n): dst += c src on n elements of 256 bytes; a butterfly then adds dst to src.

    r0 = dst and r1 = src walk through the elements; n is kept at [sp] (the pushed r2) and counts down. The inner
    loop handles one run of coordinates at a time until r0 reaches a 256-byte boundary.
    If c lies in GF(2^8) a run is 8 coordinates; otherwise (not a butterfly) c is taken as a 16 x 16 matrix on runs
    of 16 coordinates.
    """
    m = matrix(c, 8)
    b = 'push {r2,r4-r11,lr};1:'
    if fly and c == 0:
        # dst is unchanged; src += dst, eight words at a time.
        b += (
            'ldm r1,%s;' % SL
            + ''.join('ldm r0!,%s;' % TL + ''.join('eor %s,%s;' % (S[q + i], T[i]) for i in range(4)) for q in (0, 4))
            + 'stm r1!,%s;' % SL
        )
    elif fly:
        # Thin the sources, add them into dst, undo the thinning in reverse order to get src back.
        m, ops = thin(m, 2)
        b += (
            'ldm r1,%s;' % SL
            + ''.join('eor %s,%s;' % (S[a], S[x]) for a, x in ops)
            + quads(m, 8)
            + ''.join('eor %s,%s;' % (S[a], S[x]) for a, x in ops[::-1])
        )
        # T still holds new dst words 4-7; reload words 0-3 from r0 - 32, then store src + dst.
        b += (
            ''.join('eor %s,%s;' % (S[4 + i], T[i]) for i in range(4))
            + ''.join('ldr %s,[r0,#%d];' % (T[i], 4 * i - 32) for i in range(4))
            + ''.join('eor %s,%s;' % (S[i], T[i]) for i in range(4))
            + 'stm r1!,%s;' % SL
        )
    else:
        n = 8 if m else 16
        m = matrix(c, n)
        # For 16 coordinates: each half of the sources goes into all 16 dst words, rewinding r0 before the second.
        for h in range(0, n, 8):
            x, ops = thin(m[h : h + 8], 1)
            b += (
                'sub r0,#64;' * (h > 0)
                + 'ldm r1!,%s;' % SL
                + ''.join('eor %s,%s;' % (S[a], S[y]) for a, y in ops)
                + quads(x, n)
            )
    return b + (
        'tst r0,#255;bne 1b;'  # next run in this element
        'ldr r2,[sp];subs r2,#1;str r2,[sp];bne 1b;'  # next element
        'pop {r2,r4-r11,pc}'
    )


# A 64 x 64 map on sliced words: ten outputs stay in registers, and three inputs at a time pass through the sums that
# are needed.
def walks():
    """For each set n of nonzero sums of three inputs (bit v of n for the sum with mask v), a shortest list of
    XORs (a, b), register a ^= register b, after which every sum in n has been in some register.

    Breadth-first search over (register contents, sums seen so far), starting from the inputs 1, 2, 4.
    """
    best = {}
    queue = deque([((1, 2, 4), 1 << 1 | 1 << 2 | 1 << 4, ())])
    seen = {queue[0][:2]}
    while queue:
        r, s, p = queue.popleft()
        best.setdefault(s, p)
        for a, b in itertools.permutations(range(3), 2):
            x = list(r)
            x[a] ^= x[b]
            k = (tuple(x), s | 1 << x[a])
            if k not in seen:
                seen.add(k)
                queue.append(k + (p + ((a, b),),))
    return {n: min((p for s, p in best.items() if s & n == n), key=len) for n in range(0, 256, 2)}


WALK = walks()


def linear(cols, seed=1, tries=4000):
    """f(dst, src): dst[i] is the XOR of the src[j] with bit i set in cols[j].

    The 64 outputs go in 7 groups of 9 or 10, held in A = r4-r12, lr and stored at the end of the group. The
    sources of a group are loaded three at a time into I = r0, r2, r3, so dst is saved at [sp]. A random local
    search (seed, tries swaps) orders the sources so that the triples need short walks and few moves.
    """
    R = random.Random(seed)
    b = 'push {r0,r4-r11,lr};'
    I = ['r0', 'r2', 'r3']
    A = ['r%d' % i for i in range(4, 13)] + ['lr']
    for o in [range(64 * k // 7, 64 * (k + 1) // 7) for k in range(7)]:
        # sel(t): for each output i in o, the mask of the sources in triple t that it needs.
        sel = lambda t: [sum((cols[j] >> i & 1) << k for k, j in enumerate(t)) for i in o]

        def cost(t):
            # Walk XORs plus one mov or eor per output touched.
            s = sel(t)
            return len(WALK[sum({1 << x for x in s if x})]) + sum(map(bool, s))

        L = [j for j in range(64) if any(cols[j] >> i & 1 for i in o)]
        R.shuffle(L)
        # Swap two sources in different triples; undo the swap if the cost grows.
        for _ in range(tries):
            x, y = R.randrange(len(L)), R.randrange(len(L))
            if x // 3 == y // 3:
                continue
            c = lambda: cost(L[x // 3 * 3 : x // 3 * 3 + 3]) + cost(L[y // 3 * 3 : y // 3 * 3 + 3])
            c0 = c()
            L[x], L[y] = L[y], L[x]
            if c() > c0:
                L[x], L[y] = L[y], L[x]
        # used: outputs already written in this group (eor rather than mov).
        used = set()
        for g in range(0, len(L), 3):
            # r[k]: the mask of sources now in I[k]; s[i] is cleared once output i has its share.
            t = L[g : g + 3]
            s = sel(t)
            r = [1, 2, 4]
            b += ''.join('ldr %s,[r1,#%d];' % (I[k], 4 * j) for k, j in enumerate(t))

            def out(k):
                # Add I[k] into every output that needs exactly its current sum.
                z = ''
                for i, x in enumerate(s):
                    if x == r[k]:
                        z += ('eor' if i in used else 'mov') + ' %s,%s;' % (A[i], I[k])
                        used.add(i)
                        s[i] = 0
                return z

            w = WALK[sum({1 << x for x in s if x})]
            b += ''.join(out(k) for k in range(3))
            for x, y in w:
                r[x] ^= r[y]
                b += 'eor %s,%s;' % (I[x], I[y]) + out(x)
            assert not any(s)
        b += 'ldr r0,[sp];' + ''.join('str %s,[r0,#%d];' % (A[i], 4 * j) for i, j in enumerate(o))
    return b + 'pop {r0,r4-r11,pc}'


def transpose(slicing, rows):
    """slice(words, elements) and unslice(elements, words): bit r of word m is bit m of element r.
    unslice overwrites its input.

    slicing: 1 emits slice, 0 emits unslice. rows: the number of elements that unslice writes.
    The words are 32-bit, at r0 for slice and at r1 for unslice; half h holds 32 of them, word m at 128 h + 4 m.
    The elements are 64-bit, at r1 for slice and at r0 for unslice; half h of element r is the word at 8 r + 4 h.
    Each half is a 32 x 32 bit transpose by swap-moves on r2-r9, with r10 as the temporary. A first pass
    swaps blocks of 16, 8 and 4 bits among rows j, j + 4, ..., j + 28 and writes them to the words. A second
    pass swaps blocks of 2 and 1 bits among 8 adjacent words.
    """
    asm = 'push {r4-r11,lr};'

    def stage(R, t, s, d):
        """Swap-moves between R[k] and R[k + d] for each k with bit d clear, with t as the temporary.

        The low s bits of each 2 s-bit block of R[k + d] are exchanged with the high s bits of the same
        block of R[k]. Returns the code and the temporary register after the stage.
        """
        out = ''
        for k in range(8):
            if k & d:
                continue
            a, c = R[k], R[k + d]
            if s == 16:
                # Halfword packs write the new R[k] into the temporary; the old register of R[k]
                # becomes the temporary, so no move is needed.
                out += f'pkhbt {t},{a},{c},lsl #16;pkhtb {c},{c},{a},asr #16;'
                R[k], t = t, a
            else:
                # The mask selects the low s bits of each 2 s-bit block: 0x00ff00ff, 0x0f0f0f0f, ...
                out += (
                    f'eor {t},{c},{a},lsr #{s};'
                    f'and {t},{t},#{0xffffffff//((1<<s)+1):#x};'
                    f'eor {c},{t};eor {a},{a},{t},lsl #{s};'
                )
        return out, t

    for half in range(2):
        word = lambda m: '[%s,#%d]' % ('r0' if slicing else 'r1', 128 * half + 4 * m)
        elem = lambda r: '[%s,#%d]' % ('r1' if slicing else 'r0', 8 * r + 4 * half)
        # First pass: rows j + 4 k for k < 8 in r2-r9; the result goes to the words, in place for unslice.
        for j in range(4):
            regs = ['r%d' % i for i in range(2, 10)]
            tmp = 'r10'
            asm += ''.join('ldr %s,%s;' % (regs[k], (elem if slicing else word)(j + 4 * k)) for k in range(8))
            for shift in (16, 8, 4):
                code, tmp = stage(regs, tmp, shift, shift // 4)
                asm += code
            asm += ''.join('str %s,%s;' % (regs[k], word(j + 4 * k)) for k in range(8))
        # Second pass: words j to j + 7. For unslice only n rows are written; with four or fewer, only r2-r5
        # are loaded and the first eight instructions of each stage, which touch only r2-r5, are kept.
        for j in range(0, 32, 8):
            regs = ['r%d' % i for i in range(2, 10)]
            n = 8 if slicing else min(8, rows - j)
            asm += ''.join('ldr %s,%s;' % (regs[k], word(j + k)) for k in range(8 if n > 4 else 4))
            for shift in (2, 1):
                code = stage(regs, 'r10', shift, shift)[0].split(';')[:-1]
                asm += ';'.join(code if n > 4 else code[:8]) + ';'
            asm += ''.join('str %s,%s;' % (regs[k], (word if slicing else elem)(j + k)) for k in range(n))
    return asm + 'pop {r4-r11,pc}'


# Carry-less products by integer products of words with holes. Two products share an accumulator where their counts stay
# below 16.
# M[i] selects the bits i mod 4 of a word.
M = ['#0x11111111', '#0x22222222', '#0x44444444', '#0x88888888']


def clmul(at):
    """Carry-less product of the two words at sp + at and sp + at + 4, written back there as one 64-bit product.

    The words are loaded into r3 and r7 and split by the masks M into parts with holes: a_i in r0-r3,
    b_j in r4-r7. Bits k mod 4 of the product are the integer sum of the a_i b_j with i + j = k mod 4,
    masked by M[k]. The first group of products accumulates in r10:r11, the others in r8:r9 and are added in.
    The product is gathered in r12 (low word) and lr (high word).
    """
    asm = f'ldr r3,[sp,#{at}];ldr r7,[sp,#{at+4}];' + ''.join(
        f'and r{i},r3,{M[i]};and r{4+i},r7,{M[i]};' for i in range(4)
    )
    # For each k, groups of pairs (i, j) with i + j = k mod 4; a group of two pairs is one umull and one umlal.
    for k, groups in enumerate(
        [
            [(0, 0, 2, 2), (1, 3), (3, 1)],
            [(0, 1, 2, 3), (1, 0, 3, 2)],
            [(0, 2, 3, 3), (1, 1), (2, 0)],
            [(0, 3), (1, 2), (2, 1), (3, 0)],
        ]
    ):
        for n, grp in enumerate(groups):
            acc = 'r8,r9' if n else 'r10,r11'
            asm += (
                f'umull {acc},r{grp[0]},r{4+grp[1]};'
                + (f'umlal {acc},r{grp[2]},r{4+grp[3]};' if len(grp) > 2 else '')
                + 'eor r10,r8;eor r11,r9;' * (n > 0)
            )
        asm += (
            f'and r10,r10,{M[k]};and r11,r11,{M[k]};orr r12,r10;orr lr,r11;'
            if k
            else f'and r12,r10,{M[0]};and lr,r11,{M[0]};'
        )
    return asm + f'str r12,[sp,#{at}];str lr,[sp,#{at+4}];'


# red(a, b, c, d): reduces the 128-bit value in the words a, b, c, d (a lowest) modulo POLY = x^64 + x^4 + x^3 + x + 1
# and leaves the result in a, b. The top word d is folded into b and c, then c into a and b.
red = (
    lambda a, b, c, d: ''.join(
        f'eor {lo},{x};'
        + ''.join(f'eor {lo},{lo},{x},lsl #{s};' for s in (1, 3, 4))
        + ''.join(f'eor {hi},{hi},{y},lsr #{32-s};' for s in (1, 3, 4))
        for lo, hi, x, y in [(b, c, d, d)]
    )
    + f'eor {a},{c};'
    + ''.join(f'eor {a},{a},{c},lsl #{s};eor {b},{b},{c},lsr #{32-s};' for s in (1, 3, 4))
)


def join(at, R):
    """The three word products at sp + at, joined into the four registers R[0], R[4], R[5], R[3].

    The six words at sp + at are the products of the low words (R[0], R[1]), of the high words (R[2], R[3])
    and of their sums (R[4], R[5]). Karatsuba: the 128-bit product is low + (low + high + sums) x^32 + high x^64.
    """
    return ''.join(f'ldr {R[i]},[sp,#{at+4*i}];' for i in range(6)) + (
        f'eor {R[1]},{R[2]};' f'eor {R[4]},{R[0]};eor {R[4]},{R[1]};' f'eor {R[5]},{R[3]};eor {R[5]},{R[1]};'
    )


# timesW(d, a, b): adds x^61 times the 64-bit value in the words a, b (a low) to the 128-bit value in the words d[0..3].
timesW = lambda d, a, b: (
    f'eor {d[1]},{d[1]},{a},lsl #29;eor {d[2]},{d[2]},{a},lsr #3;'
    f'eor {d[2]},{d[2]},{b},lsl #29;eor {d[3]},{d[3]},{b},lsr #3;'
)


def product(na, nb, prods, outs):
    """f(o, a, b, c): o = a b + c. prods: pairs of sums of long words of a and b; outs: the products in each long word
    of o, or 'E'.

    na, nb: the number of 64-bit long words of a and b. Each entry of prods holds, for a and for b, a tuple of
    one or two long-word indices whose sum is a factor. outs[w] lists the prods added into long word w of o.
    Stack: 24 bytes per product from sp; above them the saved r0 (o) at sp + frame and r3 (c) at sp + frame + 4.
    Each product slot holds the word pairs (a, b) at 8 i: i = 0 the low words, 1 the high words, 2 their sums.
    clmul replaces each pair by its 64-bit product, and join combines a slot into 128 bits before reduction.
    """
    frame = 24 * len(prods)
    asm = f'push {{r0,r3-r11,lr}};sub sp,#{frame};'
    # Long word x of a (then of b) sits in r(3 + 2 x), r(4 + 2 x); a sum of two long words is formed in r10, r11.
    for side, n in ((0, na), (1, nb)):
        asm += 'ldm r%d,{r3-r%d};' % (1 + side, 2 + 2 * n)
        for p, x in enumerate(prods):
            x = x[side]
            lo, hi = 'r%d' % (3 + 2 * x[0]), 'r%d' % (4 + 2 * x[0])
            if len(x) > 1:
                asm += f'eor r10,{lo},r{3+2*x[1]};eor r11,{hi},r{4+2*x[1]};'
                lo, hi = 'r10', 'r11'
            asm += f'eor r12,{lo},{hi};' + ''.join(
                f'str {r},[sp,#{24*p+8*i+4*side}];' for i, r in enumerate((lo, hi, 'r12'))
            )
    asm += ''.join(clmul(8 * i) for i in range(3 * len(prods)))
    X = ['r%d' % i for i in range(6)]
    Y = ['r%d' % i for i in range(6, 12)]
    four = lambda R: (R[0], R[4], R[5], R[3])
    if outs == 'E':  # products x = a0 b0, y = a1 b1, m: high word m + x, low word x + xi^61 y
        # x (slot 0) in r0, r4, r5, r3; m (slot 2) in r6, r10, r11, r9, plus x and reduced into r6, r10.
        asm += join(0, X) + join(48, Y) + ''.join(f'eor {y},{x};' for x, y in zip(four(X), four(Y))) + red(*four(Y))
        # y (slot 1) reduced into r1, r9, then x + x^61 y reduced into r0, r4.
        Z = ['r1', 'r2', 'r7', 'r8', 'r9', 'r11']
        asm += join(24, Z) + red(*four(Z)) + timesW(four(X), 'r1', 'r9') + red(*four(X))
        # o = (r0, r4, r6, r10) + c.
        asm += (
            f'ldr r12,[sp,#{frame}];ldr lr,[sp,#{frame+4}];ldm lr,{{r1-r3,r5}};'
            f'eor r1,r0;eor r2,r4;eor r3,r6;eor r5,r10;stm r12,{{r1-r3,r5}};'
        )
    else:
        # When some long word of o sums several products, each slot is first joined and stored at its start.
        if max(map(len, outs)) > 1:
            for p in range(len(prods)):
                asm += join(24 * p, X) + ''.join(f'str {r},[sp,#{24*p+4*i}];' for i, r in enumerate(four(X)))
        # r12 = o, lr = c.
        asm += f'ldr r12,[sp,#{frame}];ldr lr,[sp,#{frame+4}];'
        for w, o in enumerate(outs):
            if len(o) == 1:
                asm += join(24 * o[0], X)
            else:
                # The first product into r0, r4, r5, r3; each further one into r6, r10, r11, r9 and added.
                asm += ''.join(
                    ''.join(f'ldr {r},[sp,#{24*p+4*i}];' for i, r in enumerate(four(Y if n else X)))
                    + ''.join(f'eor {x},{y};' for x, y in zip(four(X), four(Y))) * (n > 0)
                    for n, p in enumerate(o)
                )
            # Reduce into r0, r4, add long word w of c and store long word w of o.
            asm += red(*four(X)) + f'ldrd r1,r2,[lr,#{8*w}];eor r0,r1;eor r4,r2;strd r0,r4,[r12,#{8*w}];'
    # The extra 8 bytes drop the saved r0 and r3.
    return asm + f'add sp,#{frame+8};pop {{r4-r11,pc}}'


def by_table():
    """Emit em_table(o, a, table, c): o = a r + c in E, with tables of the multiples of r indexed by four bits of a.

    Arguments: r0 = o, r1 = a, r2 = table, r3 = c. The four words of a are loaded as a0 in r3, r4 and a1 in r5, r6.
    Table t starts at byte 128 t of table and has 16 entries: their low words fill its first 64 bytes, their high
    words the next 64. The three products follow em: x from a0 and table 0, y from a1 and table 1, m from a0 + a1
    and table 2. o gets low half x + xi^61 y and high half m + x, each plus the matching half of c.
    """

    def nibble_product(lo, hi, t, R):
        """Code that sums the entries of table t picked by the 16 nibbles of the word pair lo, hi into R[0..3].

        r12 and lr point to the low and high words of table t. r0 holds the nibble, then the entry's high word;
        r1 holds the entry's low word. The entry for nibble n of word j is added shifted left by 32 j + 4 n bits.
        """
        asm = f'add r12,r2,#{128*t};add lr,r12,#64;'
        for j, word in enumerate((lo, hi)):
            for n in range(8):
                asm += f'ubfx r0,{word},#{4*n},#4;ldr r1,[r12,r0,lsl #2];ldr r0,[lr,r0,lsl #2];'
                if n:
                    # Nibble 1 starts R[j+2] with lsr; later nibbles add into it.
                    asm += (
                        f'eor {R[j]},{R[j]},r1,lsl #{4*n};eor {R[j+1]},{R[j+1]},r1,lsr #{32-4*n};'
                        f'eor {R[j+1]},{R[j+1]},r0,lsl #{4*n};'
                    ) + (f'eor {R[j+2]},{R[j+2]},r0,lsr #{32-4*n};' if n > 1 else f'lsr {R[j+2]},r0,#28;')
                else:
                    # Nibble 0 of the low word starts R[0], R[1]; of the high word it adds into R[1], R[2].
                    asm += f'mov {R[0]},r1;mov {R[1]},r0;' if j == 0 else f'eor {R[1]},r1;eor {R[2]},r0;'
        return asm

    acc = ['r7', 'r8', 'r9', 'r10']
    asm = (
        'push {r0,r1,r3-r11,lr};ldm r1,{r3-r6};'  # keep o, a, c on the stack; a0 in r3, r4; a1 in r5, r6
        + nibble_product('r5', 'r6', 1, acc)
        + red(*acc)
        + 'push {r7,r8};'  # y, reduced
        + nibble_product('r3', 'r4', 0, acc)
        + 'eor r5,r3;eor r6,r4;push {r7-r10};'  # a0 + a1 in r5, r6; x, unreduced, on the stack
        + nibble_product('r5', 'r6', 2, acc)
    )
    asm += (
        'pop {r3-r6};eor r7,r3;eor r8,r4;eor r9,r5;eor r10,r6;'  # x in r3-r6; m + x in r7-r10
        + red(*acc)
        + 'pop {r0,r1};'  # y
        + timesW(('r3', 'r4', 'r5', 'r6'), 'r0', 'r1')  # x + xi^61 y
        + red('r3', 'r4', 'r5', 'r6')
    )
    # r0 = o, r2 = c; the low half is in r3, r4 and the high half in r7, r8.
    return asm + (
        'pop {r0-r2};ldm r2,{r1,r2,r5,r6};'
        'eor r1,r3;eor r2,r4;eor r5,r7;eor r6,r8;'
        'stm r0,{r1,r2,r5,r6};pop {r4-r11,pc}'
    )


def lanes():
    """Emit lanes_to_poly(lanes, n): the change of basis on n unsliced values, by tables indexed by their bytes.

    Arguments: r0 = lanes, an array of n 64-bit values changed in place; r1 = n. r11 is the end of the array and r1
    the address of BYTES: eight tables of 256 entries of 8 bytes, table k at byte 2048 k. Entry b of table k is the
    sum of BASIS[8 k + i] over the bits i of b. Each value is loaded into r2, r3 and its eight bytes are taken two at
    a time: r4, r5 point to the two entries, r6-r8 and r5 get their words, and the sum builds up in r9, r10.
    """
    asm = (
        'push {r4-r11,lr};mov r11,r1;movw r1,#:lower16:BYTES;movt r1,#:upper16:BYTES;'
        'add r11,r0,r11,lsl #3;1:ldrd r2,r3,[r0];'
    )
    for pair in range(4):
        # Bytes 2 pair and 2 pair + 1 of the value; r12 points to table 2 pair.
        word = 'r%d' % (2 + pair // 2)
        asm += 'add r12,r1,#%d;' % (4096 * pair) * (pair > 0) + ''.join(
            f'ubfx r{4+i},{word},#{16*(pair&1)+8*i},#8;' f'add r{4+i},{"r12" if pair else "r1"},r{4+i},lsl #3;'
            for i in range(2)
        )
        # The first pair starts the sum in r9, r10.
        asm += 'ldr r6,[r4];ldr r7,[r4,#4];ldr r8,[r5,#2048];ldr r5,[r5,#2052];' + (
            'eor r9,r6;eor r10,r7;eor r9,r8;eor r10,r5;' if pair else 'eor r9,r6,r8;eor r10,r7,r5;'
        )
    return asm + 'strd r9,r10,[r0],#8;cmp r0,r11;bne 1b;pop {r4-r11,pc}'


def square():
    """Emit efrob(o, a, n): o = a^(2^n) in E, n > 0.

    Arguments: r0 = o, r1 = a, r2 = n, the loop count. a stays in r3-r6 (a0 in r3, r4; a1 in r5, r6) across the
    loop; each pass sets a0 to a0^2 + xi^61 a1^2 and a1 to a1^2.
    """
    # Squares the word in x into lo, hi. r8-r11 hold the bits of x at positions 0, 1, 2, 3 mod 4. In the integer
    # squares, those of r8 and r10 land on bits 0 mod 4 and those of r9 and r11 on bits 2 mod 4; the masks keep them.
    square_word = lambda x, lo, hi: ''.join(f'and r{8+i},{x},{M[i]};' for i in range(4)) + (
        f'umull {lo},{hi},r8,r8;umlal {lo},{hi},r10,r10;umull r8,r10,r9,r9;umlal r8,r10,r11,r11;'
        f'and {lo},{lo},{M[0]};and {hi},{hi},{M[0]};and r8,r8,{M[2]};and r10,r10,{M[2]};'
        f'orr {lo},r8;orr {hi},r10;'
    )
    asm = (
        'push {r0,r4-r11,lr};ldm r1,{r3-r6};1:'
        + square_word('r6', 'r7', 'r12')
        + square_word('r5', 'r5', 'r6')
        + red('r5', 'r6', 'r7', 'r12')  # a1^2 in r5, r6
        + square_word('r4', 'r7', 'r12')
        + square_word('r3', 'r3', 'r4')
        + timesW(('r3', 'r4', 'r7', 'r12'), 'r5', 'r6')  # a0^2 + xi^61 a1^2
        + red('r3', 'r4', 'r7', 'r12')
    )
    return asm + 'subs r2,#1;bne 1b;pop {r0};stm r0,{r3-r6};pop {r4-r11,pc}'


def lists(rows):
    """A C initializer: for each row, the indices of its set bits, with bit 7 (128) set on the last; 192 if none."""
    return (
        '{'
        + ','.join(
            ','.join(str(j | 128 * (n + 1 == wt(r))) for n, j in enumerate(j for j in range(64) if r >> j & 1)) or '192'
            for r in rows
        )
        + '}'
    )


# The transpose of a 64 x 64 bit matrix given by its columns.
flip = lambda cols: [sum((cols[j] >> i & 1) << j for j in range(64)) for i in range(64)]
# The builds (STANDARD, T) that get a known-answer test; LOW masks one element of K.
SETS = [(0, 23), (0, 24), (0, 26), (1, 23), (1, 24)]
LOW = 2**64 - 1


def emul(a, b):
    """The product in E of a and b, each with its low half in bits 0-63 and its high half in bits 64-127.

    With x = a0 b0, y = a1 b1 and m = (a0 + a1)(b0 + b1), the low half is x + xi^61 y and the high half m + x.
    """
    x, y, m = mul(a & LOW, b & LOW), mul(a >> 64, b >> 64), mul((a ^ a >> 64) & LOW, (b ^ b >> 64) & LOW)
    return x ^ mul(y, 1 << 61) | (m ^ x) << 64


def basis(y, n):
    """The first n of the products of subsets of omega(y >> i), i < 6, in the order built by doubling the list."""
    v = [1]
    for i in range(6):
        v += [mul(x, omega(y >> i)) for x in v]
    return v[:n]


# The message hashed under the first key: 15 (standard) or 16 words, word i holding bit i of the constant in bit 31.
M0 = lambda std: b''.join(
    (((0x4B35 if std else 0x8B35) >> i & 1) << 31).to_bytes(4, 'little') for i in range(15 if std else 16)
)
# The first four 64-bit words of the SHA-512 initial value, little-endian.
PAD = bytes.fromhex('08c9bcf367e6096a3ba7ca8485ae67bb2bf894fe72f36e3cf1361d5f3af54fa5')


def keys(std, seed, path):
    """Two 32-byte keys from seed, and the keyed BLAKE3 hash of M0(std) under the first.

    In the standard mode the keys are SHAKE256 of tagged seeds; otherwise they are 64 bytes of BLAKE3 keyed by seed
    on path + PAD, read from the output block ((11 << 22 | 44 << 12 | 2 << 10 | 1) << 32).
    """
    from blake3 import blake3
    import hashlib

    k = (
        hashlib.shake_256(b'\6ap.ask' + seed).digest(32) + hashlib.shake_256(b'\5ap.cn' + seed).digest(32)
        if std
        else blake3(path + PAD, key=seed).digest(64, seek=64 * ((11 << 22 | 44 << 12 | 2 << 10 | 1) << 32))
    )
    return k[:32], k[32:], blake3(M0(std), key=k[:32]).digest()


def kat(std, t):
    """Twelve 32-bit words of a known answer for the build (std, t), at the zero seed and the path 1, 0, ..., 0.

    k is the 256-bit hash from keys and a an element of E started at its low 128 bits. The loop walks t + 19
    elements x of basis(31 * 64 + 61, t + 19), summing x times words 0 and 3 of a into val and setting
    a = a (k >> 128) + 1. Then a becomes (a val)^8, and its low half is replaced using products of the 64-bit words
    of k. The words are those of k followed by a.
    """
    ak = keys(std, bytes(32), b'\1' + bytes(31))[2]
    k = int.from_bytes(ak, 'little')
    a = k & 2**128 - 1
    val = 0
    for x in basis(31 * 64 + 61, t + 19):
        val ^= mul(x, a & 2**32 - 1 | a >> 96 << 32)
        a = emul(a, k >> 128) ^ 1
    a = emul(a, val)
    for _ in range(3):
        a = emul(a, a)
    # p: words 0-2 of k, q: words 1-3; c: the coefficients of their product as polynomials.
    p, q = [[k >> 64 * i + s & LOW for i in range(3)] for s in (0, 64)]
    c = [0] * 5
    for i in range(3):
        for j in range(3):
            c[i + j] ^= mul(p[i], q[j])
    a = a & ~LOW | mul(a & LOW, c[2] ^ c[4] ^ p[2]) ^ c[0] ^ c[3] ^ p[0]
    return [(k | a << 256) >> 32 * i & 2**32 - 1 for i in range(12)]


def write(dir='build'):
    """Write dir/kernels.s (all the kernels and the tables MAC, FLY, BYTES) and dir/tables.h."""
    os.makedirs(dir, exist_ok=True)
    # The twiddle indices (2^(j+1) - 1) << (6 - i) of the mac kernels, in the order of the table MAC.
    shift = [((2 << j) - 1) << 6 - i for j in range(5) for i in range(6)]
    asm = '.syntax unified\n.thumb\n'
    for c in sorted(set(shift) | {1, 2, 3}):
        asm += fn('mac%d' % c, twiddle(omega(c), 0))
    for c in range(32):
        asm += fn('fly%d' % c, twiddle(omega(2 * c), 1))
    # MAC: 33 pointers, for shift then 1, 2, 3 (repeats allowed); FLY: 32 pointers, fly0 to fly31.
    asm += (
        '.section .rodata.MAC,"a"\n.balign 4\n'
        '.global MAC,FLY\nMAC:.word '
        + ','.join('mac%d' % c for c in shift + [1, 2, 3])
        + '\nFLY:.word '
        + ','.join('fly%d' % c for c in range(32))
        + '\n'
    )
    asm += (
        fn('to_poly', linear(BASIS))
        + fn('to_tower', linear([COORD(1 << j) for j in range(64)], tries=300))
        + fn('slice', transpose(1, 32))
        + fn('unslice', transpose(0, 28))
    )
    # copy_elements(dst, src, n): copies n elements of 256 bytes, 64 bytes a pass.
    asm += fn(
        'copy_elements',
        'push {r4-r11,lr};lsl r2,#2;1:'
        'ldm r1!,{r3-r10};stm r0!,{r3-r10};ldm r1!,{r3-r10};stm r0!,{r3-r10};'
        'subs r2,#1;bne 1b;pop {r4-r11,pc}',
    )
    # arm(buf) saves r4-r11, sp and lr in buf and returns 0; leave(buf, v) restores them, so that arm returns v.
    asm += fn('arm', 'mov r12,sp;stm r0,{r4-r12,lr};movs r0,#0;bx lr') + fn(
        'leave', 'ldm r0,{r4-r12,lr};mov sp,r12;mov r0,r1;bx lr'
    )
    asm += (
        fn('km', product(1, 1, [((0,), (0,))], [[0]]))
        + fn('ek', product(2, 1, [((0,), (0,)), ((1,), (0,))], [[0], [1]]))
        + fn('em', product(2, 2, [((0,), (0,)), ((1,), (1,)), ((0, 1), (0, 1))], 'E'))
    )
    asm += fn(
        'fm',
        product(
            3,
            3,
            [((i,), (i,)) for i in range(3)] + [(p, p) for p in ((0, 1), (0, 2), (1, 2))],
            [[0, 1, 2, 5], [3, 0, 5], [4, 0, 1]],
        ),
    ) + fn('efrob', square())
    # BYTES: table k, entry b is the sum of BASIS[8 k + i] over the bits i of b.
    asm += (
        fn('em_table', by_table())
        + fn('lanes_to_poly', lanes())
        + '.section .rodata.BYTES,"a"\n.balign 8\nBYTES:'
        + ''.join(
            '.quad %#x\n' % reduce(xor, [BASIS[8 * k + i] for i in range(8) if b >> i & 1], 0)
            for k in range(8)
            for b in range(256)
        )
    )
    open(dir + '/kernels.s', 'w').write(asm)
    # SQ[m]: the square of the monomial of degree m.
    SQ = [frob(1 << m) for m in range(64)]
    header = '// Lists of sources for 64 sums: bit 7 ends a list, and 192 is an empty one.\n'
    for n, r in (('SQUARE', flip(SQ)), ('SQUARE_T', SQ), ('DUAL', flip(DUAL))):
        header += 'static const u8 %s[] = %s;\n' % (n, lists(r))
    header += 'static const u64 KAPPA[64] = {' + ','.join('%#x' % frob(KAPPA, i) for i in range(64)) + '};\n'
    from blake3 import blake3

    # A fixed key of the standard mode: the first 32 bytes of BLAKE3 derive_key on the context string, as 8 words.
    key = (
        lambda t, k, n: '{'
        + ','.join(
            '%#x'
            % int.from_bytes(
                blake3(b'', derive_key_context='pq shielded testap.%d.%d.%d' % (t, k, n)).digest()[4 * i : 4 * i + 4],
                'little',
            )
            for i in range(8)
        )
        + '}'
    )
    for t in (23, 24):
        header += (
            '#if STANDARD && T == %d\n' % t
            + ''.join(
                'static const u32 %s[][8] = {%s};\n' % (n, ','.join(key(t, k, i) for i in r))
                for n, k, r in (
                    ('KEY_OWN', 0, (0, 61, 62, 63)),
                    ('KEY_NODE', 1, range(5)),
                    ('KEY_STEP', 2, range(38)),
                    ('KEY_MORE', 3, (1, 37)),
                )
            )
            + '#endif\n'
        )
    for std, t in SETS:
        header += '#if STANDARD == %d && T == %d\nstatic const u32 KAT[12] = {%s};\n#endif\n' % (
            std,
            t,
            ','.join(map(hex, kat(std, t))),
        )
    open(dir + '/tables.h', 'w').write(header)


# Writes build/, then prints the weights of DUAL and BASIS and the number of lines of some kernels.
if __name__ == '__main__':
    write()
    s = open('build/kernels.s').read()
    print(
        sum(map(wt, DUAL)),
        sum(map(wt, BASIS)),
        [
            (n, s.split(n + ':')[1].split('.size')[0].count('\n'))
            for n in (
                'to_poly',
                'to_tower',
                'slice',
                'unslice',
                'em',
                'ek',
                'km',
                'fm',
                'efrob',
                'fly1',
                'fly5',
                'fly20',
                'mac64',
                'mac448',
            )
        ],
    )
