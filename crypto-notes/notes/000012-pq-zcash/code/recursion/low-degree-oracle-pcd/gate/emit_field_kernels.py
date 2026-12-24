# ---- GF(2^32) and K kernels
#
# Emits x86-64 AVX-512 kernels for the round function of the hash and for the layers on pairs of
# planes. Each kernel's assembly lines are appended to O through fn(). The kernels are asmQ0, asmQ1
# and asmQ2 (rounds over GF(2^32)), asmT and asmKQ (the linear and quadratic steps over K), asmF,
# asmG and asmH (layers on pairs, streaming stores), asmP (last linear step and sums over quads),
# asmL (three layers on 8 pairs) and asmX (11 layers on batches of eight calls).
#
# The file is not run standalone. It expects G, M, O, fn, rep, SRC, RHO, rot, parD, pfe, PFQ, nxt and
# proD to be defined beforehand. G builds a list of operations (g.x sums, g.mul products, g.af
# products by a pinned constant, g.ld/g.st loads and stores, g.op other instructions). M marks a
# memory operand. g.emit or g.emit0 allocates the registers and returns the assembly lines and counts
# that rep consumes.
#
# Method: a value is held as bit planes, one 64-byte word per plane. An element of GF(2^32) is a
# block of 4 planes. A product in K is nine products of blocks of 4 planes. The rounds follow the
# Keccak shape: column parities D, the rotations RHO, the lane order SRC, a quadratic step on each
# row of five lanes, and a round constant on lane (0, 0).


def ex9(g, t):
    """Expand a block t = [t0, t1, t2, t3] into its nine-term form e.

    e0, e1, e3, e4 are t0..t3. The others are sums: e2 = t0+t1, e5 = t2+t3, e6 = t0+t2, e7 = t1+t3
    and e8 = e6+e7. m9 multiplies two such forms term by term.
    """
    e = [None] * 9
    e[0], e[1], e[3], e[4] = t
    e[2] = g.x(t[0], t[1])
    e[5] = g.x(t[2], t[3])
    e[6] = g.x(t[0], t[2])
    e[7] = g.x(t[1], t[3])
    e[8] = g.x(e[6], e[7])
    return e


def m9(g, b, c, mode, sh=([], []), ex=([], [], [], [])):
    """Emit the product of b and c, both in nine-term form, as four words [o0, o1, o2, o3].

    It uses nine products b[k]*c[k] and the pinned constants 'ka' and 'sg'. With mode < 2, terms 0-2
    build the partial sums l and h and terms 6-8 finish o2 and o3. Otherwise the two groups swap.
    l enters o0 and o2, and h enters o1 and o3. sh[0] and sh[1] are extra terms added to l and h.
    ex[k] are extra terms added to output k.
    """
    i, j = (0, 6) if mode < 2 else (6, 0)
    p = g.mul(b[i], c[i])
    l = g.x(g.af(g.mul(b[i + 1], c[i + 1]), 'ka'), p, *sh[0])
    h = g.x(g.mul(b[i + 2], c[i + 2]), p, *sh[1])
    i2 = g.mul(b[5], c[5])
    o0 = g.x(g.mul(b[3], c[3]), l, i2, *ex[0])
    o1 = g.x(g.mul(b[4], c[4]), g.af(i2, 'sg'), h, *ex[1])
    p = g.mul(b[j], c[j])
    o2 = g.x(g.af(g.mul(b[j + 1], c[j + 1]), 'ka'), l, p, *ex[2])
    o3 = g.x(g.mul(b[j + 2], c[j + 2]), h, p, *ex[3])
    return [o0, o1, o2, o3]


# GF(2^32): rdi=A rsi=O rdx=rc ecx=rounds r8=ROT r9=(ka,sg) r10=D[20],spill[8]
def parS(g, r, d):
    """Generator that emits the column parities D of the state at register r and stores them at d.

    Word e of lane (x, y) is at 64*(4*(x+5*y)+e)(r). C[x] is the sum of column x.
    D[x] = C[x-1] + perm(C[x+1], ix) goes to 64*(4*x+e)(d). The columns are taken in the order
    0, 2, 4, 1, 3, so each store reuses the previous column sum. The generator yields after each
    column, so the caller can interleave this work with a round on another state.
    """
    # generator: one column a step
    for e in range(4):
        C = lambda x: g.x(*[M('%d(%s)' % (64 * (4 * (x + 5 * y) + e), r)) for y in range(5)])
        p = C(0)
        # perm(C[0]) is kept for D[4], stored after column 3
        r0 = g.op('perm', p, 'ix')
        yield
        for x in (2, 4, 1, 3):
            c = C(x)
            g.st(g.x(g.op('perm', c, 'ix'), p), '%d(%s)' % (64 * (4 * ((x + 4) % 5) + e), d))
            p = c
            if x == 3:
                g.st(g.x(r0, p), '%d(%s)' % (64 * (16 + e), d))
            yield


def roundQ(lin):
    """Emit one round on the state at rdi and write the result to rsi. Returns the assembly lines.

    With lin = 0 the lanes are loaded as they are. With lin = 1 each lane is the source lane
    q = SRC(X, Y) plus D[q % 5] (at r10), rotated by RHO[q]. Lanes X = 0 and 1 of each row go to
    spill slots 20+4*X.. at r10, so they can be reloaded for outputs 3 and 4. Output lane X of a
    row is m9 of lanes X+1 and X+2 (nine-term form) plus lane X and terms of lane X+2. The round
    constant at (%rdx) is added to lane (0, 0). The D of the output for the next round is written
    by parD. Registers: zmm31 = sg, zmm30 = ka.
    """
    g = G({'sg': 31, 'ka': 30})
    for Y in range(5):

        def B(X, again=False):
            # the four words of lane X of row Y after the linear step; again: reload the spilled copy
            q = SRC(X, Y)
            if not lin:
                return [g.ld('%d(%%rdi)' % (64 * (4 * (X + 5 * Y) + e))) for e in range(4)]
            if again:
                return [g.ld('%d(%%r10)' % (64 * (20 + 4 * X + e))) for e in range(4)]
            t = rot(
                g,
                [g.x(M('%d(%%r10)' % (64 * (4 * (q % 5) + e))), M('%d(%%rdi)' % (64 * (4 * q + e)))) for e in range(4)],
                RHO[q],
            )
            if X < 2:
                for e in range(4):
                    g.st(t[e], '%d(%%r10)' % (64 * (20 + 4 * X + e)))
            return t

        a = B(0)
        b = ex9(g, B(1))
        for X in range(5):
            # lanes X+2 = 0 and 1 (X = 3, 4) come back from the spill slots
            c = ex9(g, B((X + 2) % 5, X > 2))
            o = m9(
                g,
                b,
                c,
                0,
                ([c[0]], [c[1]]),
                ([a[0]] + ([M('(%rdx)')] if X + Y == 0 else []), [a[1]], [a[2], c[6]], [a[3], c[7]]),
            )
            for e in range(4):
                g.st(o[e], '%d(%%rsi)' % (64 * (4 * (X + 5 * Y) + e)))
            # slide the window: lane X+1 becomes a, lane X+2 becomes b
            a = [b[0], b[1], b[3], b[4]]
            b = c
    parD(g, '%rsi')
    L, c = g.emit({}, ['sg', 'ka'])
    rep('Q%d' % lin, c)
    return L


# common prologue: ka and sg from r9, D and spill area in r10, prefetch pointer in r11
pq = ['vmovdqa64 (%r9),%zmm30', 'vmovdqa64 64(%r9),%zmm31', 'mov 8(%rsp),%r10', 'mov 16(%rsp),%r11']
nxq = ['add $%d,%%r11' % (64 * PFQ)] + nxt
# asmQ0 does the first round without the linear step; its last line from fn is dropped, and it jumps to
# labels 1 and 2 inside asmQ1, which is written right after it
O += fn('asmQ0', pq + roundQ(0) + nxq + ['jnz 1f', 'jmp 2f'])[:-1]
O += fn('asmQ1', pq + proD + ['.p2align 5', '1:'] + roundQ(1) + nxq + ['jnz 1b', '2:', 'mov %rdi,%rax'])


# asmQ2(A rdi, F rsi, rc rdx, n ecx, ROT r8, consts r9, DD[56], pf, B, res[4]): two points A, B (linear step applied), F
# free
class LZ:
    """Nine-term form of a block (as in ex9) whose sums are emitted only when first read."""

    def __init__(s, g, t):
        s.g = g
        s.e = {0: t[0], 1: t[1], 3: t[2], 4: t[3]}

    def __getitem__(s, i):
        if i not in s.e:
            a, b = {2: (0, 1), 5: (3, 4), 6: (0, 3), 7: (1, 4), 8: (6, 7)}[i]
            s.e[i] = s.g.x(s[a], s[b])
        return s.e[i]


# the first KP words of lanes 0 and 1 of a row stay in registers; the others are spilled and reloaded
KP = 7


def roundZ(lin, par):
    """Emit one round on the state at rdi, written to rsi, as in roundQ. Returns the assembly lines.

    Lanes use the lazy nine-term form LZ, and the products are written out here instead of by m9.
    With lin = 1 the linear step uses D at r10, and words 4*X+e >= KP of lanes 0 and 1 are spilled to
    r10 slots 20+4*X+e. With par = 1 the column parities of the state at rbx are computed into rbp
    (parS), one column for every lane except X = 2. Prefetches pfe(i) with index registers r13 and
    r14 are spread evenly over the 25 lanes. Registers: zmm31 = sg, zmm30 = ka, zmm29 = ix.
    """
    g = G({'sg': 31, 'ka': 30, 'ix': 29})
    ps = parS(g, '%rbx', '%rbp') if par else iter(())
    for Y in range(5):
        kept = {}

        def B(X, again=False):
            # words of lane X of row Y; again: from registers (first KP words) or from the spill slot
            q = SRC(X, Y)
            m = lambda e: '%d(%%r10)' % (64 * (20 + 4 * X + e)) if lin else '%d(%%rdi)' % (64 * (4 * (X + 5 * Y) + e))
            if again:
                return [kept[X][e] if 4 * X + e < KP else g.ld(m(e)) for e in range(4)]
            if not lin:
                t = [g.ld(m(e)) for e in range(4)]
            else:
                t = rot(
                    g,
                    [
                        g.x(M('%d(%%r10)' % (64 * (4 * (q % 5) + e))), M('%d(%%rdi)' % (64 * (4 * q + e))))
                        for e in range(4)
                    ],
                    RHO[q],
                )
                for e in range(4):
                    if X < 2 and 4 * X + e >= KP:
                        g.st(t[e], m(e))
            kept[X] = t
            return t

        b = LZ(g, B(1))
        for X in range(5):
            for i in range((5 * Y + X) * PFQ // 25, (5 * Y + X + 1) * PFQ // 25):
                pfe(g, i, '%r13', '%r14')
            if X != 2:
                next(ps, 0)
            c = LZ(g, B((X + 2) % 5, X > 2))
            # lane 0 is loaded after lane 2, so it is live for a shorter time
            if X == 0:
                a = B(0)
            st = lambda e, v: g.st(v, '%d(%%rsi)' % (64 * (4 * (X + 5 * Y) + e)))
            # output words in the order 1, 0, 3, 2; same sums as m9 with mode 0 and the extra terms of roundQ
            i2 = g.mul(b[5], c[5])
            u0 = g.x(g.mul(b[3], c[3]), i2, a[0])
            u1 = g.x(g.mul(b[4], c[4]), g.af(i2, 'sg'), a[1])
            p = g.mul(b[0], c[0])
            h = g.x(g.mul(b[2], c[2]), p, c[1])
            st(1, g.x(u1, h))
            l = g.x(g.af(g.mul(b[1], c[1]), 'ka'), p, c[0])
            st(0, g.x(u0, l, *([M('(%rdx)')] if X + Y == 0 else [])))
            l = g.x(l, a[2], c[6])
            h = g.x(h, a[3], c[7])
            p = g.mul(b[6], c[6])
            st(3, g.x(g.mul(b[8], c[8]), h, p))
            st(2, g.x(g.af(g.mul(b[7], c[7]), 'ka'), l, p))
            a = [b[0], b[1], b[3], b[4]]
            b = c
    L, c = g.emit({}, ['sg', 'ka', 'ix'])
    rep('Z%d%d' % (lin, par), c)
    return L


# between rounds of asmQ2: rdi <- rbx (next input), rbx <- rsi (the output just written, whose D comes next),
# rsi <- old rdi (free); swap the D areas r10 and rbp; r12 alternates 0 and 64, so rdx moves on one
# round constant every second round; advance the prefetch pointer r11
rotq = [
    'mov %rdi,%rax',
    'mov %rbx,%rdi',
    'mov %rsi,%rbx',
    'mov %rax,%rsi',
    'xchg %r10,%rbp',
    'add %r12,%rdx',
    'xor $64,%r12',
    'add $%d,%%r11' % (16 * PFQ),
]
# after the loop: the column parities of the last output (rbx) into rbp
g = G({'ix': 29})
list(parS(g, '%rbx', '%rbp'))
endq = g.emit({}, ['ix'])[0]
# asmQ2 prologue: save rbx, rbp, r12 on the stack and r13, r14 below rsp; r13 from 64(%rsp) and r14 = 3*r13 are
# the index registers of the prefetches; zmm30 = ka, zmm31 = sg, zmm29 = ix from 64(%r8); DD at r10 and
# r10+1792 (two areas of 28 words); pf in r11; B in rbx; r12 = 0.
# The round count ecx is doubled after the first pair of rounds, since the loop alternates the two points.
# At the end, rdi, r10, rbx and rbp are written to res[4].
O += fn(
    'asmQ2',
    [
        'push %rbx',
        'push %rbp',
        'push %r12',
        'mov %r13,-8(%rsp)',
        'mov %r14,-16(%rsp)',
        'mov 64(%rsp),%r13',
        'lea (%r13,%r13,2),%r14',
        'vmovdqa64 (%r9),%zmm30',
        'vmovdqa64 64(%r9),%zmm31',
        'vmovdqa64 64(%r8),%zmm29',
        'mov 32(%rsp),%r10',
        'lea 1792(%r10),%rbp',
        'mov 40(%rsp),%r11',
        'mov 48(%rsp),%rbx',
        'xor %r12d,%r12d',
    ]
    + roundZ(0, 0)
    + rotq
    + roundZ(0, 1)
    + rotq
    + ['dec %ecx', 'jz 2f', 'add %ecx,%ecx', '.p2align 5', '1:']
    + roundZ(1, 1)
    + rotq
    + ['dec %ecx', 'jnz 1b', '2:']
    + endq
    + [
        'mov 56(%rsp),%rax',
        'mov %rdi,(%rax)',
        'mov %r10,8(%rax)',
        'mov %rbx,16(%rax)',
        'mov %rbp,24(%rax)',
        'mov -8(%rsp),%r13',
        'mov -16(%rsp),%r14',
        'pop %r12',
        'pop %rbp',
        'pop %rbx',
    ],
)

# asmF{NB}{PAR}{fa}(src rdi, t rsi, out rdx, J rcx, Jn r8, first r9): J = {ta[16], pb[16][16], c[8]} (u64)
# Stride in bytes between the eight output blocks that asmF and asmG write with streaming stores.
BKS = 3208 * 64


def passF(NB, SC, PAR, fa, fb):
    """Return the body of an asmF kernel: a loop of 16 steps, each on one 64-byte column of 16 vectors.

    With fb, 16 vectors are read from t (rsi) at pos(i) and go through four layers
    k = 3, 2, 1, 0. The twiddle of the block starting at c in layer k is the u64 at
    rcx + 128 + 8*((8>>k) + (c>>(k+1))), that is pb of the current step. Layers k < NE = 3-NB
    work on pairs (r[i], r[i+H]), H = 1<<NE, as elements of a quadratic extension, with the
    constants b_k, h_k. Layer NE is half a butterfly: r[i] = s*r[i] + a*r[j], then
    r[j] = s*r[j], with s = vs when SC is set and 1 otherwise. Layers above NE are plain butterflies.
    The eight pairs are then written with streaming stores to out (rdx)
    at BKS*i and BKS*i+64.
    With fa, 16 vectors are read from src (rdi) at stride 1024, go through four plain layers
    with twiddles t_n = Jn[n] (r8 + 8n), and are stored to t at pos(i).
    PAR picks the layout of t: stride 1024 between vectors (PAR=1) or 64 (PAR=0).

    Constants kept in registers for the whole loop, from zmm31 down: b_k (rcx+2176+8k),
    h_k (rcx+2200+8k), vs (rcx+2224), then as many t_n (r8+8n) as fit, at most 12 registers.
    Per step: rdi += 64, rsi += 64 or 1024, rdx += 8*BKS, rcx += 128 (next row of pb).
    g.af(v, a) is the product of v by the constant a; g.x is a sum (xor).
    """
    NE = 3 - NB
    H = 1 << NE
    names = []
    if fb:
        names += ['b%d' % k for k in range(NE)] + ['h%d' % k for k in range(NE)] + (['vs'] if SC else [])
    # The twiddles t_1..t_nt of the fa layers take the registers left over.
    nt = (min(7, 12 - len(names)) if fb else 12) if fa else 0
    names += ['t%d' % i for i in range(1, nt + 1)]
    pin = {x: 31 - i for i, x in enumerate(names)}
    prologue = []
    for x, r in pin.items():
        o = {'b': 2176, 'h': 2200, 'v': 2224, 't': 0}[x[0]] + (8 * int(x[1:]) if x != 'vs' else 0)
        prologue.append('vpbroadcastq %d(%s),%%zmm%d' % (o, '%r8' if x[0] == 't' else '%rcx', r))
    g = G(pin)
    pos = lambda i: '%d(%%rsi)' % (1024 * i if PAR else 64 * i)
    bcast = lambda o, r: M('%d(%s){1to8}' % (o, r))
    if fb:
        r = [g.ld(pos(i)) for i in range(16)]
        for k in (3, 2, 1, 0):
            for c in range(0, 16, 2 << k):
                # In extension layers the upper halves are handled together with the lower ones.
                if k < NE and c & H:
                    continue
                a = bcast(128 + 8 * ((8 >> k) + (c >> (k + 1))), '%rcx')
                # A twiddle used more than once is broadcast into a register; otherwise it stays a {1to8} operand.
                if k or k < NE:
                    a = g.op('bc', M(a.replace('{1to8}', '')))
                if k < NE:
                    cc = g.x(a, 'h%d' % k)
                for i in range(c, c + (1 << k)):
                    j = i + (1 << k)
                    if k > NE:
                        r[i] = g.x(r[i], g.af(r[j], a))
                        r[j] = g.x(r[j], r[i])
                    elif k == NE:
                        r[i] = g.x(g.af(r[i], 'vs') if SC else r[i], g.af(r[j], a))
                        if SC:
                            r[j] = g.af(r[j], 'vs')
                    else:
                        # Pair product: p = r[j]*a shared by both halves; (r[j]+r[j+H])*(a+h_k) for the upper half.
                        p = g.af(r[j], a)
                        r[i] = g.x(r[i], p, g.af(r[j + H], 'b%d' % k))
                        r[i + H] = g.x(r[i + H], p, g.af(g.x(r[j], r[j + H]), cc))
                        r[j] = g.x(r[j], r[i])
                        r[j + H] = g.x(r[j + H], r[i + H])
        for i in range(8):
            # s is the lower element of pair i; r[s+H] is its upper half.
            s = (i >> NE << (NE + 1)) | (i & (H - 1))
            g.nt(r[s], '%d(%%rdx)' % (BKS * i))
            g.nt(r[s + H], '%d(%%rdx)' % (BKS * i + 64))
    if fa:
        r = [g.ld('%d(%%rdi)' % (1024 * i)) for i in range(16)]
        for k in (3, 2, 1, 0):
            for c in range(0, 16, 2 << k):
                n = (8 >> k) + (c >> (k + 1))
                a = 't%d' % n if n <= nt else bcast(8 * n, '%r8')
                if n > nt and k:
                    a = g.op('bc', M(a.replace('{1to8}', '')))
                for i in range(c, c + (1 << k)):
                    j = i + (1 << k)
                    r[i] = g.x(r[i], g.af(r[j], a))
                    r[j] = g.x(r[j], r[i])
                    if k == 0:
                        g.st(r[i], pos(i))
                        g.st(r[j], pos(j))
    L, c = g.emit({}, names)
    rep('F%d%d%d%d%d' % (NB, SC, PAR, fa, fb), c)
    return (
        prologue
        + ['mov $16,%eax', '.p2align 5', '1:']
        + L
        + [
            'add $64,%rdi',
            'add $%d,%%rsi' % (64 if PAR else 1024),
            'add $%d,%%rdx' % (8 * BKS),
            'sub $-128,%rcx',
            'dec %eax',
            'jnz 1b',
        ]
    )


O += fn('asmFa', passF(0, 0, 1, 1, 0))
for PAR in (0, 1):
    for NB, SC in ((0, 0), (1, 0), (2, 1), (3, 1)):
        for fa in (0, 1):
            O += fn('asmF%d%d%d' % (NB, PAR, fa), passF(NB, SC, PAR, fa, 1))
# TS: stride in bytes between the scratch areas of the five lanes in asmKQ. CP: pinned constants KA, SG, S2.
TS = 1344
CP = {'ka': 29, 'sg': 30, 's2': 31}
# ---- K in place. asmT(in rdi, out rsi, ROT rdx, rc rcx, n r8d): linear step on n planes, lanes at stride 1024; output
# slot 5Y+i holds lane (i+2)%5.
# Lane 0 gets the round constant at (rcx); C[x] is the parity of column x. zmm31 holds the
# permutation 'ix' at ROT+64 that rotates a column parity. Each lane gets C[x-1] + perm(C[x+1]), its rotation RHO, and
# goes to its new slot. Per plane: rdi, rsi += 64 and rcx = ROT + 4096 for the planes after the first.
g = G({'ix': 31})
A = [None] * 25
C = []
for x in range(5):
    for y in range(5):
        A[x + 5 * y] = g.ld('%d(%%rdi)' % (1024 * (x + 5 * y))) if x + y else g.x(M('(%rdi)'), M('(%rcx)'))
    C.append(g.x(*[A[x + 5 * y] for y in range(5)]))
for x in (0, 2, 4, 1, 3):
    r = g.op('perm', C[(x + 1) % 5], 'ix')
    # Lanes whose rotation is 0 or 1 mod 4 come before those with 2 or 3.
    for y in sorted(range(5), key=lambda y: RHO[x + 5 * y] % 4 > 1):
        q = x + 5 * y
        g.st(
            rot2(g, g.x(A[q], C[(x + 4) % 5], r), RHO[q]),
            '%d(%%rsi)' % (1024 * (5 * ((2 * x + 3 * y) % 5) + (y + 3) % 5)),
        )
L, c = g.emit0({}, ['ix'])
rep('T', c)
O += fn(
    'asmT',
    ['vmovdqa64 64(%rdx),%zmm31', '.p2align 5', '1:']
    + L
    + ['add $64,%rdi', 'add $64,%rsi', 'lea 4096(%rdx),%rcx', 'dec %r8d', 'jnz 1b'],
)
# asmKQ(lo rdi, hi rsi, W rdx, pf rcx): quadratic step; planes 0-7 at lo, 8-15 at hi; the result has planes 0-7 at hi,
# 8-15 at lo.
# PKS: bytes by which the prefetch pointer rcx advances after each block.
PKS = 64


# a product in K is nine products of blocks of 4 planes (GF(2^32)); blockI emits block n for the five lanes of a row
def blockI(n, gg, d0):
    """Append to gg the code for block product n over the five lanes of a row, starting at lane d0.

    The 16 planes of an element are four blocks of 4 planes: 0-3, 4-7 (lo, rdi) and 8-11, 12-15
    (hi, rsi), plane p of lane d at 64*(p&7) + 1024*d. Blocks 1, 2, 5, 6 take one block each,
    3 and 4 the sums 0-3 + 4-7 and 8-11 + 12-15, 7 and 8 the sums 0-3 + 8-11 and 4-7 + 12-15,
    and 9 the sum of all four.
    Scratch of lane d is at W (rdx) + TS*d, 64 bytes a slot: slots 0-7 hold the sums of blocks 7
    and 8 (slot i plus slot 4+i gives plane i of block 9), slots 8-15 (q) and 16-19 (T) hold partial products.
    Blocks 1, 7 and 4 write T; 3 writes q 4-7; 2 writes q 0-3. The result plane p is written to
    Bt(p^8), that is planes 0-7 at hi: block 5 writes planes 0-3, block 6 planes 4-7, block 8
    planes 8-11 and block 9 planes 12-15.
    Each lane step also prefetches from rcx + {0, 1, 2, 3, 4}*r8 (r9 = 3*r8).
    The products of each lane reuse the 9 sums of the previous lane (LZ). Constants: ka, sg, s2.
    """
    # Only blocks 1, 3, 7, 9 add the linear terms a.
    hasa = n in (1, 3, 7, 9)
    R = range(4)
    N = ([], [], [], [])
    rl, rh, rt = '%rdi', '%rsi', '%rdx'
    Bt = lambda p, d: M('%d(%s)' % (64 * (p & 7) + 1024 * d, rh if p > 7 else rl))
    St = lambda p, d: M('%d(%s)' % (64 * p + TS * d, rt))

    def src(g, d, sto, again=0):
        """Return a function i -> plane i of the input block of lane d.

        Blocks 7 and 8 store their sums to scratch when sto is set; with again, they load them back.
        """
        if n in (1, 2, 5, 6):
            return lambda i: g.ld(Bt({1: 0, 2: 4, 5: 8, 6: 12}[n] + i, d))
        if n in (3, 4):
            return lambda i: g.x(Bt(8 * (n - 3) + i, d), Bt(8 * (n - 3) + 4 + i, d))
        if n == 9:
            return lambda i: g.x(St(i, d), St(4 + i, d))
        o = 4 * (n - 7)
        if again:
            return lambda i: g.ld(St(o + i, d))

        def f(i):
            t = g.x(Bt(o + i, d), Bt(8 + o + i, d))
            if sto:
                g.st(t, St(o + i, d))
            return t

        return f

    def lane(g, a, b, t, d, pre={}):
        """Emit block n of lane d: the product of b (previous lane) by c = LZ(t), plus a when hasa.

        pre gives sums of c already in registers. Returns the linear terms for the next lane and c.
        """
        q = lambda p: St(8 + p, d)
        T = lambda p: St(16 + p, d)
        out = lambda p: Bt(p ^ 8, d)
        c = LZ(g, t)
        c.e.update(pre)
        g.raw('prefetcht1 (%%rcx%s)' % ['', ',%r8', ',%r8,2', ',%r9', ',%r8,4'][d])

        def mm(mode, sh, ex):
            """Product of two blocks as four outputs o0..o3, with extra addends folded in.

            sh[0], sh[1] are added to the shared sums l, h; ex[0]..ex[3] to o0..o3 (the first two
            entries of ex[2], ex[3] go into l, h when there are more). Integer entries are sums c[k].
            mode 2 swaps the roles of the products at 0 and 6.
            """
            i, j = (0, 6) if mode < 2 else (6, 0)
            f = lambda u: [c[t] if isinstance(t, int) else t for t in u]
            i2 = g.mul(b[5], c[5])
            u0 = [g.mul(b[3], c[3]), i2]
            u1 = [g.mul(b[4], c[4]), g.af(i2, 'sg')]
            if ex[0]:
                u0 = [g.x(*u0, ex[0][0])] + ex[0][1:]
                u1 = [g.x(*u1, ex[1][0])] + ex[1][1:]
            p = g.mul(b[i], c[i])
            h = g.x(g.mul(b[i + 2], c[i + 2]), *f(sh[1]), p)
            o1 = g.x(*u1, h)
            l = g.x(g.af(g.mul(b[i + 1], c[i + 1]), 'ka'), p, *f(sh[0]))
            o0 = g.x(*u0, l)
            if len(ex[2]) > 1:
                h = g.x(h, *f(ex[3][:2]))
                l = g.x(l, *f(ex[2][:2]))
                ex = (0, 0, ex[2][2:], ex[3][2:])
            p = g.mul(b[j], c[j])
            o3 = g.x(g.mul(b[j + 2], c[j + 2]), h, *ex[3], p)
            o2 = g.x(g.af(g.mul(b[j + 1], c[j + 1]), 'ka'), l, p, *ex[2])
            return [o0, o1, o2, o3]

        if n in (1, 7):
            z = mm(0, ([a[0], 0], [a[1], 1]), ([], [], [a[2], 6], [a[3], 7]))
            [g.st(z[i], T(i)) for i in R]
        if n == 3:
            t0, t1 = g.ld(T(0)), g.ld(T(1))
            z = mm(0, ([a[0], 0, t0], [a[1], 1, t1]), ([], [], [a[2], t0, c[6], T(2)], [a[3], t1, c[7], T(3)]))
            [g.st(z[i], q(4 + i)) for i in R]
        if n == 9:
            z = mm(
                0,
                ([a[0], 0], [a[1], 1]),
                ([T(0), q(4)], [T(1), q(5)], [a[2], T(2), c[6], q(6)], [a[3], T(3), c[7], q(7)]),
            )
            [g.st(z[i], out(12 + i)) for i in R]
        if n == 4:
            z = mm(2, N, N)
            [g.st(z[i], T(i)) for i in R]
        P = lambda i: g.mul(b[i], c[i])
        if n == 5:
            s = g.af(P(5), 's2')
            i0, i1, p = P(3), P(4), P(0)
            h = g.x(P(2), p, T(3))
            w1 = g.af(g.x(i1, h, T(1)), 'sg')
            l = g.x(g.af(P(1), 'ka'), p, T(2))
            t = g.af(g.x(i0, l, T(0)), 's2')
            g.st(g.x(w1, t, q(0)), out(0))
            g.st(g.x(s, t, q(1)), out(1))
            p = P(6)
            w3 = g.af(g.x(P(8), h, p), 'sg')
            t = g.af(g.x(g.af(P(7), 'ka'), l, p), 's2')
            g.st(g.x(w3, t, q(2)), out(2))
            g.st(g.x(t, q(3)), out(3))
        if n in (2, 6, 8):  # c3 times the block product, with KA*SG = 1 cancelled
            s = g.af(P(5), 'sg')
            p6 = P(6)
            e = g.af(g.x(P(3), p6), 'sg')
            p8 = P(8)
            y = g.x(P(4), p6, p8)
            p7 = P(7)
            r = g.x(P(0), p6)
            z3 = g.af(g.x(P(2), p8, r), 'sg')
            r = g.af(r, 'sg')
            p1 = P(1)
            if n == 2:
                f = g.x(e, p7)
                u = [g.x(g.x(p1, p7, r), T(0)), g.x(z3, T(1)), g.x(y, f, T(2)), g.x(s, f, T(3))]
                [g.st(u[i], q(i)) for i in R]
            if n == 8:
                u = [
                    g.x(g.x(p1, p7, T(0)), r, q(0)),
                    g.x(z3, T(1), q(1)),
                    g.x(g.x(y, p7, T(2)), e, q(2)),
                    g.x(g.x(s, p7, T(3)), e, q(3)),
                ]
                [g.st(u[i], out(8 + i)) for i in R]
            if n == 6:
                t2, t3 = g.ld(T(2)), g.ld(T(3))
                f = g.x(e, p7)
                t = g.af(g.x(g.x(p1, p7, T(0)), r, t2), 'sg')
                v = g.x(g.x(z3, t3, T(1)), t)
                g.st(g.x(g.af(g.x(y, f, t2), 'sg'), v, q(4)), out(4))
                g.st(g.x(g.af(g.x(s, f, t3), 'sg'), t, q(5)), out(5))
                g.st(g.x(v, q(6)), out(6))
                g.st(g.x(t, q(7)), out(7))
        return ([b[0], b[1], b[6], b[7]] if hasa else None), c

    def head(g, sto):
        """Load lanes d0+3 and d0+4, the neighbours of the first lane: a from the first, b = LZ of the second."""
        a = None
        t0 = []
        if hasa:
            f = src(g, (d0 + 3) % 5, sto)
            t0 = [f(i) for i in R]
            a = [t0[0], t0[1], g.x(t0[0], t0[2]), g.x(t0[1], t0[3])]
        f = src(g, (d0 + 4) % 5, sto)
        t1 = [f(i) for i in R]
        return a, LZ(g, t1), t0, t1

    # Search: keep the first nk planes loaded by head in registers for lanes 3 and 4 (which wrap to
    # those lanes), and then sums 8, 5, 2, 7, 6 of b; lower nk until registers suffice.
    for nk in range(13 - 4 * (not hasa), -1, -1):
        g = G(CP)
        g.n = gg.n
        a, b, t0, t1 = head(g, 1)
        kp = (t0 + t1)[:nk]
        b1 = b
        kf = [8, 5, 2, 7, 6][: max(0, nk - len(kp))]
        for d in range(5):
            o = t0 if d == 3 else t1 if d == 4 else []
            f = src(g, (d + d0) % 5, 1, len(o))
            a, b = lane(
                g,
                a,
                b,
                [o[i] if o and o[i] in kp else f(i) for i in R],
                (d + d0) % 5,
                {i: b1[i] for i in kf} if d == 4 else {},
            )
        try:
            g.emit0({}, CP)
            gg.n = g.n
            gg.ops += g.ops
            gg.raw('add $%d,%%rcx' % PKS)
            break
        except Exception:
            pass


# asmKQ: the nine block products of the quadratic step, emitted as one loop body.
# Prologue: zmm29..31 <- the constants ka, sg, s2 at 5*TS(%rdx); r9 = 3*r8 for the prefetch addressing;
# r11d counts the five passes of the loop at label 9.
K = ['vmovdqa64 %d(%%rdx),%%zmm%d' % (5 * TS + 64 * i, 29 + i) for i in range(3)] + [
    'lea (%r8,%r8,2),%r9',
    'mov $5,%r11d',
    '9:',
]
g = G(CP)
# Block n starts at lane -i % 5, so the nine blocks begin on staggered lanes.
for i, n in enumerate((1, 2, 3, 7, 8, 9, 4, 5, 6)):
    blockI(n, g, -i % 5)
o = g.ops
ban = set()
while 1:  # drop the links that are live where the registers run out
    g.ops = o
    g.reuse(100, ban)
    try:
        K1, c = g.emit0({}, CP)
        break
    except Exception as e:
        # The last word of the error is the index of the op where allocation failed; ban the latest link
        # that starts no more than 30 after the first link at or after that op.
        at = g.src[int(str(e).split()[-1])]
        ban.add(max(x for x in g.links if at <= x[0] <= min(y[0] for y in g.links if y[0] >= at) + 30))
o = g.ops
W2 = 30
st = 120
for a in range(0, len(o), st):  # schedule window by window, keeping what still fits
    # Reschedule ops a .. a+st with 31, then 29, then 27 registers; the first result that still allocates is kept,
    # and if none does the window stays in its old order.
    for RM in (31, 29, 27):
        h = G({})
        h.ops = o[a : a + st]
        # df: values defined before the window (and the constants); lat: values still read after the window.
        df = {d for _, d, _, _ in o[:a]} | set(CP)
        lat = {t for x in o[a + st :] for t in x[2] if not isinstance(t, M)} | set(CP)
        # Pin the earlier values that the window reads or that are live past it.
        h.pin = {t: 0 for t in df if t in lat or any(t in x[2] for x in h.ops)}
        g.ops = o[:a] + h.sched({}, lat, W2, RM)[0] + o[a + st :]
        try:
            K1, c = g.emit0({}, CP)
            o = g.ops
            break
        except Exception:
            pass
print('KQw', c, len(g.links))
K += K1
# Each pass advances lo and hi by 5120 bytes; the advanced prefetch pointer rcx is returned in rax.
O += fn('asmKQ', K + ['add $5120,%rdi', 'add $5120,%rsi', 'dec %r11d', 'jnz 9b', 'mov %rcx,%rax'])

# asmG{NB}(tmp rdi, t rsi, out rdx, P rcx, n r8d): n parts of 64 pairs (stride PS); six layers on pairs, the top NB in
# GF(256); streaming stores P[part] = {a2[8], b2[3], h2[3], b3[3], h3[3], pad[4], a3[8][8]}
# Byte offsets in P: a2 at 0, b2 at 64, h2 at 88, b3 at 112, h3 at 136, pad at 160, a3 at 192.
PS = 136 * 64
PB_ = 88 * 8
TP = 133 * 64


def passG(NB, PAR, fa, fb, NZ=0, X=0):
    """Emit one part of asmG/asmH: a prologue of broadcasts, then a loop of 8 iterations over 8 pairs each.

    A pair is two zmm words (lo, hi). Three butterfly layers run on 8 pairs, at distance 4, 2, 1.
    fa: first three layers, from tmp (rdi) into t (rsi, walked by r9); the top NB of them multiply lo and hi
        by the same GF(256) twiddle a2[n], the rest use the pair product with b2, h2.
    fb: last three layers, from t into out (rdx, stride BKS per pair, streaming stores), with the pair
        product of a3 (row by row from r10 = P) and b3, h3.
    With both, fb works on the part at rcx while fa works on the next part (constants at rcx + PB_).
    PAR selects the layout of t: pair i at 1024*i if PAR else 128*i, lo then hi 64 bytes apart.
    NZ > 0 (asmH, with fa): also four layers on NZ rows at r11 (stride PS, missing rows equal to their
    partners), twiddles from ta (r8), written back into tmp in layout X (cell stride TP if X else 64).
    Pinned registers, from zmm31 down: B0-2, H0-2 (b3, h3) if fb, b0.., h0.. (b2, h2, 3-NB each) if fa,
    then the twiddles t1..t(nt) of a2 if fa.
    """
    names = (['B%d' % k for k in range(3)] + ['H%d' % k for k in range(3)] if fb else []) + (
        ['b%d' % k for k in range(3 - NB)] + ['h%d' % k for k in range(3 - NB)] if fa else []
    )
    nt = min(7, 12 - len(names)) if fa else 0
    names += ['t%d' % i for i in range(1, nt + 1)]
    pin = {x: 31 - i for i, x in enumerate(names)}
    po = PB_ if fb else 0
    pro = [
        'vpbroadcastq %d(%%rcx),%%zmm%d'
        % ({'t': po, 'b': po + 64, 'h': po + 88, 'B': 112, 'H': 136}[x[0]] + 8 * int(x[1:]), r)
        for x, r in pin.items()
    ]
    g = G(pin)
    pos = lambda i, e: '%d(%%r9)' % ((1024 * i if PAR else 128 * i) + 64 * e)

    def lay(l, h, nb, A, b, hh, fin):
        """Three additive butterfly layers on pairs (l[i], h[i]), i < 8; A(n) gives twiddle n (1..7).

        The first nb layers scale l and h by the same twiddle; the others use the pair product with the
        pinned b<k> and, through cc = a ^ hh<k>, hh<k>. fin(i, l, h) stores a finished pair.
        """
        for k in (2, 1, 0):
            for c in range(0, 8, 2 << k):
                a = A((4 >> k) + (c >> (k + 1)))
                if 2 - k >= nb:
                    cc = g.x(a, hh + str(k))
                for i in range(c, c + (1 << k)):
                    j = i + (1 << k)
                    if 2 - k < nb:
                        l[i] = g.x(l[i], g.af(l[j], a))
                        h[i] = g.x(h[i], g.af(h[j], a))
                    else:
                        p = g.af(l[j], a)
                        l[i] = g.x(l[i], p, g.af(h[j], b + str(k)))
                        h[i] = g.x(h[i], p, g.af(g.x(l[j], h[j]), cc))
                    l[j] = g.x(l[j], l[i])
                    h[j] = g.x(h[j], h[i])
                    if k == 0:
                        fin(i, l[i], h[i])
                        fin(j, l[j], h[j])

    # Last layers: twiddles from the a3 row at 192(%r10), pairs streamed to out.
    if fb:
        lay(
            [g.ld(pos(i, 0)) for i in range(8)],
            [g.ld(pos(i, 1)) for i in range(8)],
            0,
            lambda n: g.op('bc', M('%d(%%r10)' % (192 + 8 * n))),
            'B',
            'H',
            lambda i, l, h: (g.nt(l, '%d(%%rdx)' % (BKS * i)), g.nt(h, '%d(%%rdx)' % (BKS * i + 64))),
        )
    # Word v of tmp: for asmH at v*TP or v*64 (layout X), else pair v>>1 at 1024 bytes a pair, half v&1.
    cell = lambda v: '%d(%%rdi)' % (((TP if X else 64) * v) if NZ else 1024 * (v >> 1) + 64 * (v & 1))
    # First layers: twiddles t1..t(nt) pinned, the rest of a2 broadcast from memory; results go to t.
    if fa:
        lay(
            [g.ld(cell(2 * i)) for i in range(8)],
            [g.ld(cell(2 * i + 1)) for i in range(8)],
            NB,
            lambda n: 't%d' % n if n <= nt else g.op('bc', M('%d(%%rcx)' % (po + 8 * n))),
            'b',
            'h',
            lambda i, l, h: (g.st(l, pos(i, 0)), g.st(h, pos(i, 1))),
        )
    # asmH: four layers of the next slice on 16 words, rows NZ..15 absent; the result replaces tmp.
    if fa and NZ:
        r = [g.ld('%d(%%r11)' % (PS * i)) if i < NZ else None for i in range(16)]
        for k in (3, 2, 1, 0):
            for c in range(0, 16, 2 << k):
                # Twiddle from ta; the last layer uses an embedded {1to8} broadcast instead of a register.
                a = M('%d(%%r8)' % (8 * ((8 >> k) + (c >> (k + 1)))))
                a = g.op('bc', a) if k else M(a + '{1to8}')
                for i in range(c, c + (1 << k)):
                    j = i + (1 << k)
                    if r[j] is None:
                        r[j] = r[i]
                    else:
                        r[i] = g.x(r[i], g.af(r[j], a))
                        r[j] = g.x(r[j], r[i])
                    if k == 0:
                        g.st(r[i], cell(i))
                        g.st(r[j], cell(j))
    L, c = g.emit({}, names)
    rep('G%d%d%d%d%d%d' % (NB, PAR, fa, fb, NZ, X), c)
    # Loop of 8 iterations: r9 walks t, r10 walks the a3 rows of P, eax counts.
    if NZ and fa:
        return (
            pro
            + ['mov %rsi,%r9', 'mov %rcx,%r10', 'mov $8,%eax', '.p2align 5', '1:']
            + L
            + ['add $1024,%rdi', 'sub $-128,%r11', 'add $%d,%%r9' % (128 if PAR else 1024)]
            + ['add $%d,%%rdx' % (8 * BKS), 'add $64,%r10'] * fb
            # After the loop: tmp back to its next slice, r11 on by pad[0] of the part (rows of the next slice).
            + ['dec %eax', 'jnz 1b', 'add $%d,%%rdi' % ((64 if X else TP) - 8192), 'add %d(%%rcx),%%r11' % (po + 160)]
            + ['add $%d,%%rcx' % PB_] * fb
        )
    return (
        pro
        + ['mov %rsi,%r9', 'mov %rcx,%r10', 'mov $8,%eax', '.p2align 5', '1:']
        + L
        + ['sub $-128,%rdi'] * fa
        + ['add $%d,%%r9' % (128 if PAR else 1024)]
        + ['add $%d,%%rdx' % (8 * BKS), 'add $64,%r10'] * fb
        + ['dec %eax', 'jnz 1b']
        + ['add $%d,%%rdi' % (PS - 1024)] * fa
        + ['add $%d,%%rcx' % PB_] * fb
    )


# asmG{NB}: first layers of part 0, then parts alternating PAR, each finishing the previous part's last layers
# while starting its own; r8d counts parts, and the tail (labels 3 and 4) finishes the last part.
for NB in range(4):
    O += fn(
        'asmG%d' % NB,
        passG(NB, 1, 1, 0)
        + ['2:', 'dec %r8d', 'jz 3f']
        + passG(NB, 0, 1, 1)
        + ['dec %r8d', 'jz 4f']
        + passG(NB, 1, 1, 1)
        + ['jmp 2b', '3:']
        + passG(NB, 0, 0, 1)
        + ['ret', '4:']
        + passG(NB, 1, 0, 1),
    )
# asmH{NZ}{X}(tmp rdi, t rsi, out rdx, P rcx, ta r8, src r9): as asmG0 on 16 parts, and the top four layers of the next
# slice written in place of tmp (layout X -> 1-X) r11 walks src; ebx counts the pairs of parts.
for NZ in (10, 12, 14, 16):
    for X in (0, 1):
        O += fn(
            'asmH%d%d' % (NZ, X),
            ['push %rbx', 'mov %r9,%r11', 'mov $8,%ebx']
            + passG(0, 1, 1, 0, NZ, X)
            + ['2:']
            + passG(0, 0, 1, 1, NZ, X)
            + ['dec %ebx', 'jz 4f']
            + passG(0, 1, 1, 1, NZ, X)
            + ['jmp 2b', '4:']
            + passG(0, 1, 0, 1)
            + ['pop %rbx'],
        )

# asmP{nq}(A rdi, g rsi, FP rdx, rc rcx, n r8d, C r9 = ix, three matrices, 0): last linear step and sum over the four
# lanes of each quad.
# Registers: zmm31 = ix, zmm30..28 = the three matrices m1..m3, all loaded from C (r9).
# Lanes of A are 1024 bytes apart. Lane 0 is XORed with (rcx). After the first step the loop sets rcx = r9 + 256,
# the zero word of C, so the round constant is added once.
# FP (rdx) holds one permutation per rotation amount, 64 bytes each, indexed by RHO.
# Quad q goes to 8192*q(rsi).
# The inner loop first holds every needed lane in a register. On each retry one more lane stays a memory operand,
# until the registers suffice.
for nq in range(1, 6):
    for nm in range(20):
        g = G({'ix': 31, 'm1': 30, 'm2': 29, 'm3': 28})
        # source lanes of the first 4*nq output positions, taken four at a time
        use = [SRC(i % 5, i // 5) for i in range(4 * nq)]
        hold = use[: len(use) - nm]
        m = lambda q: M('%d(%%rdi)' % (1024 * q))
        A = {q: (g.ld(m(q)) if q else g.x(m(0), M('(%rcx)'))) for q in sorted(hold, key=lambda q: q % 5)}
        # column parities; a lane not held is read from memory
        C = [g.x(*[A.get(x + 5 * y, m(x + 5 * y)) for y in range(5)]) for x in range(5)]
        R = [None] * 5
        # theta term of column x: perm(C[x+1]) ^ C[x-1]; computed in order 0,2,4,1,3, then put back in order of x
        D = [g.x(g.op('perm', C[(x + 1) % 5], 'ix'), C[(x + 4) % 5]) for x in (0, 2, 4, 1, 3)]
        D = [D[0], D[3], D[1], D[4], D[2]]
        for q in range(nq):
            # theta, then the rotation as a permutation from FP
            t = [
                g.op('perm', g.x(D[s % 5], A.get(s, m(s))), g.ld('%d(%%rdx)' % (64 * RHO[s])))
                for s in use[4 * q : 4 * q + 4]
            ]
            # t0 + m1*t1 + m2*t2 + m3*t3
            g.st(g.x(t[0], *[g.af(t[l], 'm%d' % l) for l in (1, 2, 3)]), '%d(%%rsi)' % (8192 * q))
        try:
            L, c = g.emit0({}, ['ix', 'm1', 'm2', 'm3'])
            break
        except Exception:
            pass
    rep('P%d' % nq, c)
    O += fn(
        'asmP%d' % nq,
        ['vmovdqa64 %d(%%r9),%%zmm%d' % (64 * i, 31 - i) for i in range(4)]
        + ['.p2align 5', '1:']
        + L
        + ['add $64,%rdi', 'add $64,%rsi', 'lea 256(%r9),%rcx', 'dec %r8d', 'jnz 1b'],
    )


# asmL{kind}(in rdi, out rsi, tw rdx, pf rcx, sl r8): three layers on 8 pairs; tw[k*8+..] = a[4], c[4] for layer k;
# 24+k: b; 27..: B(3), C a[2] c[2] b
def passL(kind):
    """Return the body of asmL{kind}: three butterfly layers on 8 pairs (lo, hi) of 64-byte vectors.

    kind picks the strides and the order:
      'e', 'i': rows 3200 bytes apart; 'i' runs layers 0,1,2 with the XOR before the product, the others 2,1,0;
      '3', 'k': rows 25600 bytes apart; 'k' also prefetches from rcx, rcx+r8, rcx+2*r8, rcx+r9, rcx+4*r8;
      '0', '1': layer split = 0 or 1 is merged with the layers below it, which use the extra twiddles 27..34.
    Twiddles are qwords of tw (rdx), broadcast. r9 = 3*r8. The loop runs 200 times for '3', 'k' and 25 times
    otherwise, eax counting.
    """
    split = {'i': -1, 'e': -1, '3': -1, 'k': -1, '0': 0, '1': 1}[kind]
    split_bit = 1 << split if split >= 0 else 0
    uses = {}  # how often each twiddle is read

    def build(pin):
        """Emit the three layers into a new G; twiddle i is register 'w<i>' if pinned, else a broadcast operand."""
        g = G(pin)

        def twiddle(i):
            uses[i] = uses.get(i, 0) + 1
            return 'w%d' % i if 'w%d' % i in pin else M('%d(%%rdx){1to8}' % (8 * i))

        # byte offset of row r; lo at the offset, hi 64 bytes after
        offset = lambda r: (
            25600 * r
            if kind in '3k'
            else (
                3200 * r
                if kind in 'ei'
                else 6400 * ((r >> (split + 1) << split) | (r & (split_bit - 1))) + 128 * (r >> split & 1)
            )
        )
        in_offset = offset
        lo = [g.ld('%d(%%rdi)' % in_offset(r)) for r in range(8)]
        hi = [g.ld('%d(%%rdi)' % (in_offset(r) + 64)) for r in range(8)]
        for i in range(5 * (kind == 'k')):
            g.raw('prefetcht1 (%%rcx%s)' % ['', ',%r8', ',%r8,2', ',%r9', ',%r8,4'][i])

        def mul_add(xl, xh, yl, yh, a, b, c):
            # (XOR of xl, yl*a, yh*b), (XOR of xh, yl*a, (yl^yh)*c); a, b, c index twiddles
            p = g.af(yl, twiddle(a))
            return g.x(*xl, p, g.af(yh, twiddle(b))), g.x(*xh, p, g.af(g.x(yl, yh), twiddle(c)))

        def out(r):
            o = offset(r)
            g.st(lo[r], '%d(%%rsi)' % o)
            g.st(hi[r], '%d(%%rsi)' % (o + 64))

        for k in (0, 1, 2) if kind == 'i' else (2, 1, 0):
            for i in range(8):
                if i >> k & 1 or (k < split and i & split_bit):
                    continue
                # pair (i, j) in layer k; twiddles a, c per block w, b per layer
                j = i + (1 << k)
                w = i >> (k + 1)
                a, b, c = 8 * k + w, 24 + k, 8 * k + 4 + w
                if kind == 'i':
                    lo[j] = g.x(lo[j], lo[i])
                    hi[j] = g.x(hi[j], hi[i])
                    lo[i], hi[i] = mul_add([lo[i]], [hi[i]], lo[j], hi[j], a, b, c)
                    if k == 2:
                        out(j)
                        out(i)
                elif k >= split:
                    lo[i], hi[i] = mul_add([lo[i]], [hi[i]], lo[j], hi[j], a, b, c)
                    if k > split:
                        lo[j] = g.x(lo[j], lo[i])
                        hi[j] = g.x(hi[j], hi[i])
                    if k == 0:
                        out(i)
                        out(j)
                else:
                    # layer k together with layer split: pairs (i, j) and (I, J) = (i, j) + split_bit
                    I, J = i + split_bit, j + split_bit
                    pl, ph = mul_add([], [], lo[j], hi[j], a, b, c)
                    lo[I], hi[I] = mul_add(
                        [lo[I], pl], [hi[I], ph], g.x(lo[j], lo[J]), g.x(hi[j], hi[J]), 30 + w // 2, 34, 32 + w // 2
                    )
                    lo[i], hi[i] = mul_add([lo[i], pl], [hi[i], ph], lo[J], hi[J], 27, 28, 29)
                    for x, y in ((i, j), (I, J)):
                        lo[y] = g.x(lo[y], lo[x])
                        hi[y] = g.x(hi[y], hi[x])
                        out(x)
                        out(y)
        return g

    # count twiddle uses, then pin the n most used to zmm31 downwards, n from 14 down until the registers suffice
    build({})
    o = sorted(uses, key=lambda i: -uses[i])
    for n in range(14, 5, -1):
        pin = {'w%d' % i: 31 - x for x, i in enumerate(o[:n])}
        try:
            L, c = build(pin).emit({}, list(pin))
            break
        except Exception:
            pass
    rep('L' + kind, c)
    H = ['lea (%r8,%r8,2),%r9'] + ['vpbroadcastq %d(%%rdx),%%zmm%d' % (8 * int(x[1:]), r) for x, r in pin.items()]
    adv = [
        'add $64,%rcx',
        'add $%d,%%rsi' % (256 if split >= 0 else 128),
        'add $%d,%%rdi' % (256 if split >= 0 else 128),
        'dec %eax',
        'jnz 1b',
    ]
    return H + ['mov $%d,%%eax' % (200 if kind in '3k' else 25), '.p2align 5', '1:'] + L + adv


for kind in 'e3k01i':
    O += fn('asmL' + kind, passL(kind))


# asmX(x rdi, xs rsi, out rdx, T rcx, n r8): n batches of eight calls, 11 layers, two packed words;
# T = HM[64], HP, mask, pad[5], rc[11]; needs mb >= 128
def ld8(g):
    """Load the inputs of eight calls and transpose them so that word w of every call sits in one register.

    Call i reads 192 bytes at rdi + (i&3)*rsi for i < 4 and at r10 + (i&3)*rsi for i >= 4 (r9 = 3*rsi,
    r10 = rdi + 4*rsi). Each 64-byte block is an 8x8 qword transpose (unpack, then two rounds of vshufi64x2).
    The third block is loaded under mask k1 and gives words 16..20, each XORed with pad[i] at 4168(rcx).
    Returns the 21 words.
    """
    words = []
    shuf = lambda o, a, b: g.op('sh', a, b, imm=o)
    for b in range(3):
        rows = [
            g.op(
                'ldu',
                M('%d(%s%s)' % (64 * b, '%r10' if i > 3 else '%rdi', ['', ',%rsi', ',%rsi,2', ',%r9'][i & 3])),
                imm='{%k1}{z}' if b == 2 else '',
            )
            for i in range(8)
        ]
        o = [None] * 8
        for j, u in enumerate(('vpunpcklqdq ', 'vpunpckhqdq ')):
            pairs = [shuf(u, rows[2 * i], rows[2 * i + 1]) for i in range(4)]
            for m, v in enumerate(('vshufi64x2 $0x88,', 'vshufi64x2 $0xdd,')):
                halves = [shuf(v, pairs[0], pairs[1]), shuf(v, pairs[2], pairs[3])]
                o[j + 2 * m] = shuf('vshufi64x2 $0x88,', *halves)
                # only words 0..4 of the third block are needed
                if b < 2 or j + m == 0:
                    o[4 + j + 2 * m] = shuf('vshufi64x2 $0xdd,', *halves)
        words += o if b < 2 else [g.x(o[i], M('%d(%%rcx){1to8}' % (4168 + 8 * i))) for i in range(5)]
    return words


# Keccak-p kernel for eight calls at once (asmX) and its helpers.
# Register plan: state lanes s0..s20 start pinned in zmm0..zmm20 (lanes 21..24 are zero and
# are left out of the XORs until the first chi fills them). Spill slots sp(i) = 64*i(%r11),
# with %r11 = T + 4352:
#   sp(2*y), sp(2*y+1)  lanes x'=0 and x'=1 of row y after rho and pi, for chi at x=3, 4;
#   sp(10+x)            lane (x, 1) after chi, reloaded when the column parity is taken.
sp = lambda i: '%d(%%r11)' % (64 * i)
# Parity of column x: XOR of lanes (x, y) for y in 1, 0, 2, 3, 4, skipping empty lanes;
# with cp set, lane (x, 1) is read back from its spill slot sp(10+x).
par8 = lambda g, A, x, cp: g.x(
    *[g.ld(sp(10 + x)) if cp and y == 1 else A[x + 5 * y] for y in (1, 0, 2, 3, 4) if A[x + 5 * y]]
)


def lin8(g, A, n, cp):  # copies go through memory instead of register moves
    """Emit theta, rho and pi on the state A (lane x+5*y) and return the new lanes B.

    cp: the five column parities if already computed during chi, else 0 to compute them here.
    n: only new lanes with index below n are computed (25 for a full round, 4 for the output).
    Lane (x, y) moves to B[y + 5*((2x+3y) % 5)]; lane 0 is not rotated. In a full round the new
    lanes with x' < 2 are also stored to sp(2*y'+x'), where chi takes them for its wrap-around.
    """
    C = cp or [par8(g, A, x, 0) for x in range(5)]
    B = [None] * 25
    for x in (1, 2, 4, 0, 3):
        # theta: D[x] = C[x-1] ^ rol(C[x+1], 1)
        r = g.op('rol', C[(x + 1) % 5], imm=1)
        for y in (0, 1, 2, 3, 4) if cp else (4, 0, 1, 2, 3):
            i = y + 5 * ((2 * x + 3 * y) % 5)
            if i < n:
                t = g.x(*[v for v in (A[x + 5 * y], C[(x + 4) % 5], r) if v])
                B[i] = g.op('rol', t, imm=RHO[x + 5 * y]) if x + y else t
            if y < 2 and n == 25:
                g.st(B[i], sp(i // 5 * 2 + y))
    return B


# Prologue: load the first batch of eight inputs into zmm0..zmm20.
g = G({})
pro = g.emit(dict(enumerate(ld8(g))))[0]
g = G({'s%d' % i: i for i in range(21)})
A = ['s%d' % i for i in range(21)] + [None] * 4
# Eleven rounds. Chi runs row 1 first, so its lanes can be spilled to sp(10+x) and their
# registers reused; the column parities for the next round are taken as each column ends at y=4.
for r in range(11):
    B = lin8(g, A, 25, C if r else 0)
    C = []
    for y, xs in (
        (1, range(5)),
        (0, range(3)),
        (2, range(3)),
        (3, range(3)),
        (4, range(3)),
        (0, (3, 4)),
        (2, (3, 4)),
        (3, (3, 4)),
        (4, (3, 4)),
    ):
        for x in xs:
            if x == 3:
                t = g.ld(sp(2 * y))
            # chi on (B[x], B[x+1], B[x+2]) of row y; at x=3, 4 lanes 0 and 1 come from spill slots
            A[x + 5 * y] = g.op(
                'chi',
                *[
                    (
                        [B[5 * y + x], B[5 * y + x + 1], B[5 * y + x + 2]]
                        if x < 3
                        else [B[5 * y + 3], B[5 * y + 4], t] if x == 3 else [B[5 * y + 4], t, M(sp(2 * y + 1))]
                    )
                ][0],
            )
            if x + y == 0:
                # iota: round constant rc[r] at T + 4208 + 8*r
                A[0] = g.x(A[0], M('%d(%%rcx){1to8}' % (4208 + 8 * r)))
            if y == 1:
                g.st(A[x + 5], sp(10 + x))
            if y == 4:
                C.append(par8(g, A, x, 1))
# Final linear step: only lanes 0..3 are needed; they are left in zmm28..zmm31.
B = lin8(g, A, 4, C)
L1, c = g.emit0({28 + l: B[l] for l in range(4)})
rep('X1', c)
# Output: b0..b3 (zmm28..31) are permuted by HP (T + 4096), each is also taken in three vpermq
# rotations, and output word k is the XOR of g.af products with the matrices HM[16k+4l+r+e]
# at T + 64*(16k+4l+r+e). The four results are permuted by HP again and transposed by unpacks
# and shuffles into four 64-byte rows stored at out + 64*u.
g = G({'b%d' % l: 28 + l for l in range(4)})
hp = g.ld('4096(%rcx)')
a = [[] for _ in range(4)]
s = lambda o, *v: g.op('sh', *v, imm=o)
for l in range(4):
    y = g.op('perm', 'b%d' % l, hp)
    y = [y] + [s('vpermq $%d,' % i, y) for i in (0x39, 0x4E, 0x93)]
    for k in range(4):
        for r in (0, 2):
            a[k] = [g.x(*a[k], *[g.af(y[r + e], M('%d(%%rcx)' % (64 * (16 * k + 4 * l + r + e)))) for e in (0, 1)])]
a = [g.op('perm', t[0], hp) for t in a]
t = [s(o, a[i], a[i + 1]) for i in (0, 2) for o in ('vpunpckldq ', 'vpunpckhdq ')]
t = [s(o, t[i], t[i + 2]) for i in (0, 1) for o in ('vpunpcklqdq ', 'vpunpckhqdq ')]
t = [s('vshufi64x2 $%d,' % o, t[i], t[i + 1]) for i in (0, 2) for o in (0x88, 0xDD)]
for u in range(4):
    g.ops.append(
        (
            'st',
            None,
            [s('vshufi64x2 $%d,' % (0xDD if u > 1 else 0x88), t[u & 1], t[2 + (u & 1)]), M('%d(%%rdx)' % (64 * u))],
            'vmovdqu64',
        )
    )
# Interleave the output ops p with the loads q of the next batch (into zmm0..zmm20). The loads
# are spread over a span (1 + sh/10) times as long as the output; the first sh that fits the
# registers is kept.
p = g.ops
g.ops = []
A = ld8(g)
q = g.ops
L2 = 0
for sh in range(0, 11):
    g.ops = [
        o
        for _, o in sorted(
            [(i / len(p), o) for i, o in enumerate(p)] + [((1 + sh / 10) * i / len(q), o) for i, o in enumerate(q)],
            key=lambda t: t[0],
        )
    ]
    try:
        L2, c = g.emit0(dict(enumerate(A)))
        break
    except Exception:
        pass
c['sh'] = sh
rep('X2', c)
# asmX: %r11 = spill area, %k1 = mask at T + 4160 for the third input block, %r9 = 3*xs,
# %r10 = address of call 4. Each pass moves %rdi to the next batch unless it is the last
# (then the preloads reread the current batch); the flags of 'dec %r8' reach 'jnz', since
# lea and the vector code leave them unchanged. 256 bytes of output per batch.
O += fn(
    'asmX',
    ['lea 4352(%rcx),%r11', 'kmovq 4160(%rcx),%k1', 'lea (%rsi,%rsi,2),%r9', 'lea (%rdi,%rsi,4),%r10']
    + pro
    + ['.p2align 5', '1:', 'lea (%rdi,%rsi,8),%rax', 'dec %r8', 'cmovnz %rax,%rdi', 'lea (%rdi,%rsi,4),%r10']
    + L1
    + L2
    + ['lea 256(%rdx),%rdx', 'jnz 1b'],
)
