# Writes keccak_asm.h, which implements the Keccak-p[1600,KR] permutation for the Cortex-M4 as Thumb-2 inline
# assembly in naked C functions. The header picks 12 or 24 rounds by KR. It holds kfo (and kf8 when KR == 12), which
# permute and write chosen output lanes, and il, is and ul, which xor words in, store them, and de-interleave. Run
# as `python3 keccak_asm.py` in the directory that should receive keccak_asm.h; it prints the cycle estimates of
# each piece it picks.
#
# Method: bit-interleaved, lazy rotations, parity fused. Because each 64-bit lane is kept as two 32-bit words, h = 0
# for the even bits and h = 1 for the odd bits, a 64-bit rotation becomes two 32-bit rotations. Rotations are left
# undone. A stored word v of pending p means rol(v,p), and rotations are folded into the barrel shifter of later
# instructions. The pendings are fixed so that every round starts and ends with the same ones. The column parities
# for the next theta are accumulated while chi's outputs are stored. Register allocation comes from a search over
# orders of the rows and random seeds, and the code with the fewest estimated cycles is kept. Bit interleaving is the
# Keccak team's. Lazy rotations are from Becker and Kannwischer (ePrint 2022/1243), and Adomnicai brought them to
# this core (ePrint 2023/773).
import random, itertools as it

# Round constants from the LFSR of Keccak; rc[r][h] is word h (even or odd bits) of round r's constant.
rc = []
R = 1
for r in range(24):
    v = 0
    for j in range(7):
        if R & 1:
            v |= 1 << (1 << j) - 1
        R = (R << 1 ^ (R >> 7) * 0x71) & 255
    rc.append([sum((v >> 2 * i + h & 1) << i for i in range(32)) for h in (0, 1)])
# rho offsets: rot[x, y] is the 64-bit left rotation of lane (x, y).
rot = {(0, 0): 0}
x, y = 1, 0
for t in range(24):
    rot[x, y] = (t + 1) * (t + 2) // 2 % 64
    x, y = y, (2 * x + 3 * y) % 5


def src(X, Y, h):
    """Source of word h of lane (X, Y) after rho and pi.

    Returns (x, y, k, r): word k of input lane (x, y), rotated left by r bits.  An odd lane rotation takes the
    word from the other half.
    """
    x = (X + 3 * Y) % 5
    r = rot[x, X]
    k = h ^ r & 1
    return x, X, k, (r + k) // 2 if r & 1 else r // 2


# Theta: D[x] = C[x-1] ^ rol(C[x+1], 1).  Word h of D[x] is the xor of two parity words, each given as
# (column, word, extra rotation): word h of C[x-1], and word 1-h of C[x+1] rotated by 1-h.
Dop = lambda x, h: (((x + 4) % 5, h, 0), ((x + 1) % 5, 1 - h, 1 - h))
# Pendings, found as a fixed point starting from lane (0, 0) at pending 0:
# po[X, Y, h] for each stored state word, pc[X, h] for each column parity word (that of any lane in the column),
# pD[x, h] for each D word (its parity's pending plus the extra rotation), and a lane's pending is its D's plus rho.
po = {(0, 0, 0): 0, (0, 0, 1): 0}
pc = {}
pD = {}
while len(po) < 50:
    for (X, Y, h), p in list(po.items()):
        pc.setdefault((X, h), p)
    for x, h in it.product(range(5), (0, 1)):
        for a, b, e in Dop(x, h):
            if (a, b) in pc:
                pD.setdefault((x, h), (pc[a, b] + e) % 32)
    for X, Y, h in it.product(range(5), range(5), (0, 1)):
        x, y, k, r = src(X, Y, h)
        if (x, k) in pD:
            po.setdefault((X, Y, h), (pD[x, k] + r) % 32)
for (X, Y, h), p in po.items():
    pc.setdefault((X, h), p)
# Registers to allocate, and the stack frame: state A at BA and B at BB (200 bytes each, word h of lane (x, y) at
# 40*y + 8*x + 4*h), the ten D words at BD (8*x + 4*h), the five h = 0 parity words at BC, the round-constant pointer
# at PT; FR is the frame size, and above it lie the saved o and then the tail selector.
RG = ['r%d' % i for i in range(13)] + ['lr']
BA, BB, BD, BC, PT, FR = 0, 200, 400, 440, 460, 464  # frame; then o, tail
# D words (x, k) that word h of row Y needs for its lanes Xs.
need = lambda Y, h, Xs=range(5): [src(X, Y, h)[0:3:2] for X in Xs]
# 'm d,n,s' with n at pending pn and s at pending ps; s is rotated to match, so d has pending pn.
op = lambda m, d, n, pn, s, ps: '%s %s,%s,%s' % (m, d, n, s) + (',ror #%d' % ((pn - ps) % 32) if (pn - ps) % 32 else '')
# Xor constant c into register r, one nonzero byte per instruction.
imm = lambda r, c: ['eor %s,#%d' % (r, c & 255 << s) for s in (0, 8, 16, 24) if c & 255 << s]


class Fail(Exception):
    """Raised when a randomized register allocation runs out of registers."""

    pass


def dphase(o, c, free, K, p, rnd):  # c: parities in registers; leaves D of K in its registers, all D stored
    """Append to o the code that computes the ten D words from the parity words and stores them at BD.

    c maps (x, h) to the register holding that parity word, and p gives the parities' pendings.  free lists spare
    registers.  K maps some D words to the registers they must be left in; the others are only stored.  Each
    D word goes to a register of a parity at its last use, or a free one, never one reserved in K for a D word still
    to come.  rnd shuffles the order, so a bad order raises Fail.
    """
    left = list(pD)
    rnd.shuffle(left)
    uses = {q: 2 for q in c}  # each parity word feeds two D words
    done = {}
    while left:
        for d in left:
            first, second = Dop(*d)
            dying = [c[q[:2]] for q in (first, second) if uses[q[:2]] == 1]
            reserved = {K[e] for e in left if e in K}
            cands = [reg for reg in dying + free if (reg == K[d] if d in K else reg not in reserved)]
            if cands:
                break
        else:
            raise Fail
        reg = cands[0]
        free += dying
        free.remove(reg)
        left.remove(d)
        done[d] = reg
        # Put first the operand whose pending already equals D's, so that no ror is needed.
        if (p[second[:2]] + second[2]) % 32 == pD[d]:
            first, second = second, first
        pend = (p[first[:2]] + first[2]) % 32
        o.append(op('eor', reg, c[first[:2]], pend, c[second[:2]], p[second[:2]] + second[2]))
        if pend != pD[d]:
            o.append('ror %s,%s,#%d' % (reg, reg, (pD[d] - pend) % 32))
        uses[first[:2]] -= 1
        uses[second[:2]] -= 1
    o += ['str %s,[sp,#%d]' % (reg, BD + 8 * d[0] + 4 * d[1]) for d, reg in done.items()]


def theta(o, Y, h, Xs, D, free, S, pin, keep, pre=()):  # returns b registers and pendings
    """Append to o the code that applies theta, rho and pi to word h of lanes Xs of output row Y.

    Each source word is loaded from [S[0], #S[1] + offset] (pending from pin), and its D word comes from the
    register in D or is loaded from BD; the xor leaves b[X] at pending pb[X].  D words in keep stay in their
    registers for the next row; the others return to free.  pre is emitted before the loads.  Lanes whose D is
    already in a register go first and lanes whose D is kept go last.  Raises Fail when no progress is possible.
    """
    b = {}
    pb = {}
    left = sorted(Xs, key=lambda X: src(X, Y, h)[0:3:2] not in D)
    left.sort(key=lambda X: src(X, Y, h)[0:3:2] in keep)
    o += pre
    while left:
        # Load as many source and D words as free registers allow.
        for X in left:
            x, y, k, r = src(X, Y, h)
            if X not in b and free:
                b[X] = free.pop()
                o.append('ldr %s,[%s,#%d]' % (b[X], S[0], S[1] + 40 * y + 8 * x + 4 * k))
            if (x, k) not in D and free:
                D[x, k] = free.pop()
                o.append('ldr %s,[sp,#%d]' % (D[x, k], BD + 8 * x + 4 * k))
        before = len(left)
        for X in list(left):
            x, y, k, r = src(X, Y, h)
            if X in b and (x, k) in D:
                q = pin[x, y, k]
                left.remove(X)
                # Keep the state word's pending for lane (0, 0), and in the final rounds (keep is LAST) when
                # that leaves the output at pending 0; otherwise take D's pending.
                if x + y == 0 or pin is po and keep is LAST and (q + r) % 32 == 0:
                    o.append(op('eor', b[X], b[X], q, D[x, k], pD[x, k]))
                    pb[X] = (q + r) % 32
                else:
                    o.append(op('eor', b[X], D[x, k], pD[x, k], b[X], q))
                    pb[X] = (pD[x, k] + r) % 32
                if (x, k) not in keep:
                    free.append(D.pop((x, k)))
        if before == len(left):
            raise Fail
    return b, pb


# The keep list of the final round while it runs, so that theta can tell that round apart.
LAST = None


def rnd_(S, T, pin, K0, K1, od, io, rnd, regs=RG):
    """Return the code of one full round (theta, rho, pi, chi, iota) and the next round's D words.

    Input words are read from [S[0], #S[1] + offset] with pendings pin; outputs are stored to sp + T at pendings
    po.  D words are read from BD; those in K0 start in registers, and those in K1 are left in registers at the
    end.  od[h] is the order of rows for word h, all h = 0 rows first.  io gives iota's constant: ('i', pair)
    xors the pair as immediates, while 'A' and 'B' load it from the table at PT ('A' first advances the pointer by
    16, 'B' reads 8 bytes further on).  The h = 0 table word is 2*rc plus a continue bit, and eors with lsr #1 leaves
    its bit 0 in the carry flag.  regs are the registers to allocate; rnd drives the random choices.

    The column parities of the output are accumulated while it is stored: the h = 0 ones go to BC, the h = 1 ones
    stay in registers, and dphase then computes the next D words.
    """
    o = []
    D = dict(K0)
    free = [r for r in regs if r not in D.values()]
    P = [(Y, h) for h in (0, 1) for Y in od[h]]  # the ten (row, word) steps in order
    acc = {}
    pacc = {}
    for n, (Y, h) in enumerate(P):
        rnd.shuffle(free)
        pre = []
        rcw = None
        if Y == 0 and io[0] != 'i':
            rcw = free.pop()
            if io == 'A' and h == 0:
                u = free[-1]
                pre = ['ldr %s,[sp,#%d]' % (u, PT), 'ldr %s,[%s,#16]!' % (rcw, u), 'str %s,[sp,#%d]' % (u, PT)]
            else:
                pre = ['ldr %s,[sp,#%d]' % (rcw, PT), 'ldr %s,[%s,#%d]' % (rcw, rcw, 4 * h + 8 * (io == 'B'))]
        # Keep in registers the D words the next step needs, those also needed by the step after first, up to
        # the registers left after chi's seven and the parity accumulators.
        cap = len(regs) - 7 - len(acc) - bool(rcw)
        avail = set(D) | set(need(Y, h))
        keep = []
        if n + 1 < 10:
            keep = [d for d in need(*P[n + 1]) if d in avail]
            keep.sort(key=lambda d: n + 2 > 9 or d not in need(*P[n + 2]))
            keep = keep[:cap]
        for d in list(D):
            if d not in keep and d not in need(Y, h):
                free.append(D.pop(d))
        b, pb = theta(o, Y, h, range(5), D, free, S, pin, keep, pre)
        t0, t1 = free.pop(), free.pop()
        out = {}
        # chi, out[X] = b[X] ^ (b[X+2] & ~b[X+1]); after two temporaries, each output overwrites a b word that is
        # no longer read.
        for X, d in ((4, t0), (0, t1), (3, b[0]), (2, b[4]), (1, b[3])):
            u, v = (X + 1) % 5, (X + 2) % 5
            o += [op('bic', d, b[v], pb[v], b[u], pb[u]), op('eor', d, b[X], pb[X], d, pb[v])]
            out[X] = d
            assert pb[X] == po[X, Y, h]
        free += [b[1], b[2]]
        # iota on lane (0, 0).
        if Y == 0:
            if rcw:
                o.append('eor%s %s,%s,%s' % ('s' * (h == 0), t1, t1, rcw) + ',lsr #1' * (h == 0))
                free.append(rcw)
            else:
                o += imm(t1, io[1][h])
        # Accumulate the column parities, keeping the operand whose pending matches pc first.
        if acc:
            for X in range(5):
                if pb[X] == pc[X, h]:
                    o.append(op('eor', acc[X], out[X], pb[X], acc[X], pacc[X]))
                    pacc[X] = pb[X]
                else:
                    o.append(op('eor', acc[X], acc[X], pacc[X], out[X], pb[X]))
            free += out.values()
        else:
            acc = out
            pacc = dict(pb)
        o += ['str %s,[sp,#%d]' % (out[X], T + 40 * Y + 8 * X + 4 * h) for X in range(5)]
        if n % 5 == 4:
            assert all(pacc[X] == pc[X, h] for X in pacc)
        if n == 4:
            o += ['str %s,[sp,#%d]' % (acc[X], BC + 4 * X) for X in range(5)]
            free += acc.values()
            acc = {}
    free += [r for r in RG if r not in regs]
    rnd.shuffle(free)
    c = {(X, 1): acc[X] for X in acc}
    for X in range(5):
        c[X, 0] = free.pop()
        o.append('ldr %s,[sp,#%d]' % (c[X, 0], BC + 4 * X))
    dphase(o, c, free, K1, pc, rnd)
    return o


def last(K, lanes, rcs):
    """Emit the final round for the output lanes in `lanes`, then return from the function.

    Lane l = 5*Y + X.  K maps each D value (x, k) to the register holding it on entry.  rcs is the
    last round constant as (even half, odd half).  The state is read from sp+BA with pendings po.
    The output pointer o is loaded from the saved r0 at [sp,#FR].  Half h of lane l goes to
    o[2*l + h] with no pending rotation.
    """
    global LAST
    D = dict(K)
    free = [r for r in RG if r not in D.values()]
    optr = free.pop()
    o = ['ldr %s,[sp,#%d]' % (optr, FR)]
    # One part per (plane Y, half h) that has wanted lanes; p[2] lists the wanted X.
    P = [(Y, h, [l % 5 for l in lanes if l // 5 == Y]) for Y in range(5) for h in (0, 1)]
    P = [p for p in P if p[2]]
    # chi of lane X reads X, X+1, X+2; N gives the D values theta needs for those inputs.
    ins = lambda p: sorted({(X + i) % 5 for X in p[2] for i in range(3)})
    N = lambda p: need(p[0], p[1], ins(p))
    held = set(D)
    order = []
    # Greedy order: each next part shares as many D values as possible with the one before.
    while P:
        p = max(P, key=lambda p: len(held & set(N(p))))
        P.remove(p)
        order.append(p)
        held = set(N(p))
    for n, p in enumerate(order):
        Y, h, Xs = p
        av = set(D) | set(N(p))
        keep = []
        # Keep D values that the next part needs, if they are or will be in registers.
        for q in order[n + 1 : n + 2]:
            keep += [d for d in N(q) if d in av and d not in keep]
        for d in list(D):
            if d not in keep and d not in N(p):
                free.append(D.pop(d))
        # At most 8 D registers live at once; drop kept values from the end of the list.
        while len(set(keep) | set(N(p))) > 8:
            d = [d for d in keep if d not in N(p)][-1]
            keep.remove(d)
            free.append(D.pop(d))
        # LAST marks this theta call as a last-round one.
        LAST = keep
        b, pb = theta(o, Y, h, ins(p), D, free, ('sp', BA), po, keep)
        LAST = None
        # An output lane X comes out with no pending rotation if b[X] or b[X+2] has none;
        # find the smallest set of b registers to rotate explicitly so this holds.
        z = min(
            (
                z
                for k in range(4)
                for z in it.combinations(b, k)
                if all(any(pb[u] == 0 or u in z for u in (X, (X + 2) % 5)) for X in Xs)
            ),
            key=len,
        )
        for u in z:
            o.append('ror %s,%s,#%d' % (b[u], b[u], -pb[u] % 32))
            pb[u] = 0
        tmp = [free.pop(), free.pop()]
        stores = []
        # chi: out X = b[X] ^ (~b[X+1] & b[X+2]).  Outputs 4 and 0 go to two spare registers,
        # then 3, 2, 1 reuse b[0], b[4], b[3] once chi no longer reads them.  Stores come last.
        for X, d in ((4, tmp[0]), (0, tmp[1]), (3, b.get(0)), (2, b.get(4)), (1, b.get(3))):
            if X in Xs:
                u, v = (X + 1) % 5, (X + 2) % 5
                o += [
                    op('bic', d, b[v], pb[v], b[u], pb[u]),
                    op('eor', d, b[X], 0, d, pb[v]) if pb[X] == 0 else op('eor', d, d, 0, b[X], pb[X]),
                ]
                stores.append('str %s,[%s,#%d]' % (d, optr, 40 * Y + 8 * X + 4 * h))
                # iota on lane 0
                if X + Y == 0:
                    o += imm(d, rcs[h])
        o += stores
        free += tmp + list(b.values())
    # Drop the frame and the saved r0, r2, then return.
    return o + ['add sp,#%d' % (FR + 8), 'pop {r4-r11,pc}']


def cyc(o):
    """Estimated cycles of instruction list o: one per instruction, plus one for each load or store
    that does not directly follow another load or store."""
    c = p = 0
    for i in o:
        m = i[:3] in ('ldr', 'str')
        c += 1 + (m and not p)
        p = m
    return c


# Code size in bytes: 2 for an sp-relative ldr/str of r0-r7, 4 for anything else.
size = lambda o: sum(
    2 if i[:3] in ('ldr', 'str') and i[4] == 'r' and i[6] == ',' and i[5] < '8' and '[sp' in i else 4 for i in o
)


def tryn(f, n, key=lambda o: (cyc(o), size(o))):
    """Call f(random.Random(s)) for seeds s = 1, 2, ... until n calls succeed or 40*n have been tried.

    Calls that raise Fail are skipped.  Returns the result that is least by key (cycles, then size),
    or None if none succeeded.
    """
    b = []
    s = 0
    while len(b) < n and s < 40 * n:
        s += 1
        try:
            b.append(f(random.Random(s)))
        except Fail:
            pass
    return min(b, key=key) if b else None


# Registers r0.. for the D values held between rounds: those needed by the first two parts of
# half 0 in order od, the first 5+e of them.
mkK = lambda od, e: dict(
    zip((need(od[0][0], 0) + [d for d in need(od[0][1], 0) if d not in need(od[0][0], 0)])[: 5 + e], RG)
)
best = None
# Search every plane order for each half (plane 0 first) and 6 to 8 kept D registers,
# keeping the order whose round costs fewest cycles.
for a in it.permutations(range(1, 5)):
    for b in it.permutations(range(1, 5)):
        for e in (1, 2, 3):
            od = ((0,) + a, (0,) + b)
            K = mkK(od, e)
            o = tryn(lambda r: rnd_(('sp', BA), BB, po, K, K, od, 'A', r), 1)
            if o and (not best or cyc(o) < best[0]):
                best = cyc(o), od, K
_, od, K = best
# Round A reads sp+BA and writes sp+BB; round B goes back.  Z: pendings of zero for the input state.
A = tryn(lambda r: rnd_(('sp', BA), BB, po, K, K, od, 'A', r), 300)
B = tryn(lambda r: rnd_(('sp', BB), BA, po, K, K, od, 'B', r), 300)
Z = {k: 0 for k in po}


def pro(r):  # s in lr
    """Emit the prologue: column parities of the input state s (pointer in lr), then the D values.

    Plane 0 is loaded into r0-r9, and the other 40 words are xored in three at a time through
    r10-r12, so r(2x+h) holds the parity of half h of column x.  The kept D values go to the
    registers K0, a shuffle of r0-r12 drawn from r; all D values are also stored at sp+BD.
    Returns the code and K0.
    """
    o = ['ldm lr,{r0-r9}']
    w = list(range(10, 50))
    for i in range(0, 40, 3):
        o += ['ldr r%d,[lr,#%d]' % (10 + j, 4 * x) for j, x in enumerate(w[i : i + 3])] + [
            'eor r%d,r%d' % (x % 10, 10 + j) for j, x in enumerate(w[i : i + 3])
        ]
    k = RG[:13]
    r.shuffle(k)
    K0 = dict(zip(K, k))
    dphase(o, {(i // 2, i & 1): 'r%d' % i for i in range(10)}, ['r10', 'r11', 'r12'], K0, {q: 0 for q in pc}, r)
    return o, K0


P, K0 = tryn(pro, 1, lambda x: 0)


def body(n, wide=False):
    """Return the instructions of the permutation with n rounds (12 or 24).

    Arguments on entry: r0 = output o, r1 = state s, r2 = lane count.  The frame holds the two
    state copies at sp+BA and sp+BB, D at sp+BD, parities at sp+BC and the round-constant table
    pointer at sp+PT; o and the lane count are saved at sp+FR and sp+FR+4.
    The first round F reads s through lr with round constant rc[24-n] as immediates.  Rounds
    25-n to 22 run as A,B pairs reading constants from the table; each word 0 is 2*rc[r][0] plus
    1 if more rounds follow, so the shift in A and B's 'eors ...,lsr #1' sets the carry that
    'bcs 1b' loops on.  Round 23 is a tail chosen by the lane count: with wide, 8 gives lanes 0-7
    and anything else all 25; otherwise 4 gives lanes 0-3, below 4 lane 7, 8 lanes 0-5 and 20,
    and anything else all 25.
    """
    F = tryn(lambda r: rnd_(('lr', 0), BA, Z, K0, K, od, ('i', rc[24 - n]), r, RG[:13]), 100)
    T = [last(K, l, rc[23]) for l in (range(25), [0, 1, 2, 3, 4, 5, 20], range(4), [7])]
    print(n, 'pro', cyc(P) + 10, 'first', cyc(F), 'A', cyc(A), 'B', cyc(B), 'tails', [cyc(t) for t in T], od)
    tb = ','.join(hex(x) for r in range(25 - n, 23) for x in (2 * rc[r][0] + (r < 22), rc[r][1]))
    tails = (
        ['cmp lr,#8', 'beq 4f'] + T[0] + ['4:'] + last(K, range(8), rc[23])
        if wide
        else ['cmp lr,#4', 'beq 4f', 'blo 5f', 'cmp lr,#8', 'beq 6f']
        + T[0]
        + ['4:']
        + T[2]
        + ['5:']
        + T[3]
        + ['6:']
        + T[1]
    )
    return (
        [
            'push {r0,r2,r4-r11,lr}',
            'sub sp,#%d' % FR,
            'mov lr,r1',  # s, read by the prologue and the first round
            'adr r0,9f-16',  # table pointer, advanced by 16 before each A round
            'str r0,[sp,#%d]' % PT,
            'b 8f',
            '.align 2',
            '9:.word ' + tb,
            '8:',
        ]
        + P
        + F
        + ['1:']
        + A
        + B
        + ['bcs 1b', 'ldr lr,[sp,#%d]' % (FR + 4)]  # lane count for the tail choice
        + tails
    )


assert 'lr' not in K.values()
# Swapmove: exchange the bits of b selected by mask m with the bits of a that lie s places higher; t is scratch.
SW = lambda a, b, t, s, m: [
    'eor %s,%s,%s,lsr #%d' % (t, b, a, s),
    'and %s,#%d' % (t, m),
    'eor %s,%s' % (b, t),
    'eor %s,%s,%s,lsl #%d' % (a, a, t, s),
]
ST = ((8, 0xFF00FF), (4, 0xF0F0F0F), (2, 0x33333333), (1, 0x55555555))


def fw(a, b, c):
    """Bit-interleave a lane: low word in a, high word in b -> even-bit half in c, odd-bit half in b.

    The halfwords are first regrouped with pkhbt/pkhtb, then four swapmoves; a is scratch.
    """
    return ['pkhbt %s,%s,%s,lsl #16' % (c, a, b), 'pkhtb %s,%s,%s,asr #16' % (b, b, a)] + sum(
        (SW(c, b, a, *x) for x in ST), []
    )  # (a,b) -> (c,b)


def bw(a, b, c):
    """Undo fw: even-bit half in a, odd-bit half in b -> low word in c, high word in b."""
    return sum((SW(a, b, c, *x) for x in ST[::-1]), []) + [
        'pkhbt %s,%s,%s,lsl #16' % (c, a, b),
        'pkhtb %s,%s,%s,asr #16' % (b, b, a),
    ]


def lp(f, x):
    """Emit a loop applying the lane transform f to r2 lanes from r1 into r0.

    With x = 1 the results are xored into the words at r0, with x = 0 they overwrite them.
    An odd lane is done first, then two lanes per iteration (inputs r4,r5 and r7,r8; outputs r3,r5
    and r6,r8; old words of r0 in r9,r10,r12,lr).
    """
    o = (
        ['push {r4-r10,lr}', 'lsrs r2,#1', 'bcc 2f', 'ldm r1!,{r4,r5}']  # odd lane
        + f('r4', 'r5', 'r3')
        + ['ldrd r9,r10,[r0]', 'eor r3,r9', 'eor r5,r10'] * x
        + ['stm r0!,{r3,r5}', '2:cbz r2,3f', '1:ldm r1!,{r4,r5,r7,r8}']  # pairs of lanes
        + ['ldm r0,{r9,r10,r12,lr}'] * x
        + f('r4', 'r5', 'r3')
        + f('r7', 'r8', 'r6')
        + ['eor r3,r9', 'eor r5,r10', 'eor r6,r12', 'eor r8,lr'] * x
        + ['stm r0!,{r3,r5,r6,r8}', 'subs r2,#1', 'bne 1b', '3:pop {r4-r10,pc}']
    )
    # No instruction after lsrs sets flags, so its Z flag still tells whether r2 is zero.
    o[o.index('2:cbz r2,3f')] = '2:beq 3f'
    return o


# Wrap instruction list o into a naked C function with signature s.
fn = lambda s, o: '__attribute__((naked,noinline,unused)) static void %s{__asm__("%s\\n");}\n' % (s, '\\n'.join(o))
open('keccak_asm.h', 'w').write(
    '// written by keccak_asm.py.  kfo: n = 4, 25 lanes 0..n-1; '
    '8 lanes 0..5, 20; n = 1 lane 7 alone (o[14], o[15]); o may be s.  '
    'kf8 (12 rounds): n = 8, 25 lanes 0..n-1.  '
    'il xors in, is stores, ul de-interleaves (in place allowed)\n'
    '#if KR==12\n'
    + fn('kfo(u32*o,const u32*s,int n)', body(12))
    + fn('kf8(u32*o,const u32*s,int n)', body(12, True))
    + '#else\n'
    + fn('kfo(u32*o,const u32*s,int n)', body(24))
    + '#endif\n#define kfa(s) kfo(s,s,25)\n'
    + fn('il(u32*s,const u32*m,int n)', lp(fw, 1))
    + fn('is(u32*s,const u32*m,int n)', lp(fw, 0))
    + fn('ul(u32*o,const u32*t,int n)', lp(bw, 0))
)
