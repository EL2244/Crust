# gen_interleave.py writes bin/interleave.h, one __asm__ statement of AArch64 code for four functions:
#   b3vN        BLAKE3 compression on 4 lanes (each vector holds one 32-bit word of 4 inputs);
#   b3vA, b3vB  the same, with rounds 0-11 (b3vA) or 12-23 (b3vB) of one Keccak-f[1600] in the integer pipes;
#   kec1        Keccak alone.
# x18 is unused. The C declarations are in scan.h.
#
# It takes no arguments and writes to bin/interleave.h relative to the working directory; build.sh runs it.
#
# Method. BLAKE3's 7 rounds are 28 half-steps, each four G functions in parallel on 16 vector registers. Twelve
# message words stay in v16-v27. The other four are kept on the stack and, when a half-step needs them, reloaded
# into the temporaries v28-v30, which the rotations also use. sched() list-schedules the rounds for two vector
# pipes, with shifts on one. Keccak runs on 25 lanes in general registers. Rho, and theta's rotation by 1, are
# folded into the shifted-register operand of eor and bic: a lane's register holds its value rotated, the
# generator tracks each lane's pending rotation, and the output lanes are rotated back at the end. mix() spreads
# the integer (Keccak) instructions among the vector (BLAKE3) ones.
import itertools

# R[x+5y]: rho rotation of Keccak lane (x, y).
R = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
# RC: the 24 Keccak round constants. s is the 8-bit LFSR with feedback 0x71; its output bits
# go to bit positions 2^j - 1, j = 0..6.
RC = []
s = 1
for r in range(24):
    v = 0
    for j in range(7):
        v ^= (s & 1) << (1 << j) - 1
        s = (s << 1 ^ (s >> 7) * 0x71) & 255
    RC.append(v)

# op(o, d, a, b, n): the integer instruction 'o xd, xa, xb' with xb rotated left by n (as 'ror #(-n mod 64)').
op = lambda o, d, a, b, n: '%s x%d,x%d,x%d' % (o, d, a, b) + (',ror #%d' % (-n % 64) if n % 64 else '')
# src(y): the lanes x+5y that pi moves into positions 0-4 of row y, the inputs of chi for that row.
src = lambda y: [(x + 3 * y) % 5 + 5 * x for x in range(5)]


def il(L):
    """Interleave the lists in L round-robin, taking element 0 of each, then element 1 of each, and so on."""
    return [z for k in range(max(map(len, L))) for l in L for z in l[k : k + 1]]


def sc(a, P, T, k):
    """Emit round k of Keccak-f[1600] on lanes held in general registers; return the instructions.

    a[j] is the register of lane j = x+5y, and P[j] its pending rotation: the lane's value is a[j] rotated
    left by P[j]. T lists five free registers. a, P and T are updated in place. [sp] holds lane 24 while its
    register holds theta's D[0]. In the last round (k == 23) only lanes 0-15 are computed.
    """
    last = k == 23
    asm = ['str x%d,[sp]' % a[24]]
    crot = []  # crot[x]: the pending rotation of column x's parity
    par = T[:]  # par[x]: register of column x's parity
    chains = []
    # Theta, column parities: each column's lanes sorted by pending rotation, the parity taking the
    # rotation of the first. The five eor chains are interleaved.
    for x in range(5):
        col = sorted(range(x, 25, 5), key=lambda j: P[j])
        base = P[col[0]]
        chains.append(
            [op('eor', par[x], a[col[0]], a[col[1]], P[col[1]] - base)]
            + [op('eor', par[x], par[x], a[j], P[j] - base) for j in col[2:]]
        )
        crot.append(base)
    asm += il(chains)
    # D[x] = C[x-1] ^ rotl(C[x+1], 1), held with C[x-1]'s rotation. In this order each D overwrites
    # a parity no longer needed (D[0] takes lane 24's register); the register of C[4] then reloads lane 24.
    dreg = {0: a[24], 2: par[1], 4: par[3], 1: par[0], 3: par[2]}
    asm += [op('eor', dreg[x], par[x - 1], par[(x + 1) % 5], crot[(x + 1) % 5] + 1 - crot[x - 1]) for x in dreg]
    a[24] = par[4]
    asm.append('ldr x%d,[sp]' % par[4])
    # Theta applied lane by lane, lane 24 last since it was just reloaded; each result takes the rotation
    # of its D, and rho is added to the pending rotation. The last round skips lanes that no output uses.
    for j in sorted(range(25), key=lambda j: (j == 24, list(dreg).index(j % 5))):
        if not last or j in src(0) + src(1) + src(2) + src(3)[:3]:
            asm.append(op('eor', a[j], dreg[j % 5], a[j], P[j] - crot[j % 5 - 1]))
        P[j] = crot[j % 5 - 1] + R[j]
    T[:] = dreg.values()
    nreg = [0] * 25
    nrot = [0] * 25
    # Pi and chi, row by row: out[x] = B[x] ^ (~B[x+1] & B[x+2]), B the row's inputs from src(y).
    # The bic takes B[x+2]'s rotation, and so does the result, except lane 0, which takes B[0]'s.
    # The row's input registers become the free registers for the next row.
    for y in range(4 if last else 5):
        row = src(y)
        dst = T[:]
        cols = range(1 if last and y == 3 else 5)
        asm += [
            op('bic', dst[x], a[row[(x + 2) % 5]], a[row[(x + 1) % 5]], P[row[(x + 1) % 5]] - P[row[(x + 2) % 5]])
            for x in cols
        ]
        T[:] = []
        for x in cols:
            u, w, p = P[row[x]], P[row[(x + 2) % 5]], a[row[x]]
            T.append(p)
            asm.append(op('eor', dst[x], dst[x], p, u - w) if x + y else op('eor', dst[x], p, dst[x], w - u))
            nreg[x + 5 * y] = dst[x]
            nrot[x + 5 * y] = (w if x + y else u) % 64
        # Iota: the round constant is loaded into the register that the row's first eor frees, just after it.
        if y == (3 if last else 4):
            asm.insert(len(asm) - len(cols) + 1, 'ldr x%d,.Lrc+%d' % (T[0], 8 * k))
            asm.append(op('eor', nreg[0], nreg[0], T[0], -nrot[0]))
    a[:] = nreg
    P[:] = nrot
    return asm


# General registers available: x0-x30 except x18. Keccak lanes start in G[5:] (x5-x17, x19-x30).
G = [r for r in range(31) if r != 18]


def kec(h, st):
    """Emit Keccak-f[1600] on one job in general registers; return the instructions.

    h: 0 runs a half (rounds 0-11) and saves the state, 1 the other half (rounds 12-23) from the saved state, 2
    the whole. st = (registers, rotations) as in sc(), updated in place, which lets a call with h = 1 continue
    from the register map that the call with h = 0 left. x4 points to the job, a KJ {x, w, y, u, z}; x5 points to
    the saved state, 25 words. [sp,#16] holds the result's destination, either the saved state (h = 0) or the
    job's y. Registers of G that hold no lane are the temporaries.
    """
    reg, rot = st
    tmp = [r for r in G if r not in reg]
    asm = []
    if h != 1:
        # x0 = x, x1 = w; lanes 0-3 from x and 4-7 from w, 64 bytes apart; lane 8 = u, lane 16 = z; the rest zero.
        asm += (
            ['ldp x0,x1,[x4]', 'ldp x%d,x%d,[x4,#24]' % (reg[8], reg[16])]
            + ['ldr x%d,[x%d,#%d]' % (reg[i], i // 4, 64 * (i % 4)) for i in range(8)]
            + ['mov x%d,xzr' % reg[i] for i in range(9, 25) if i != 16]
        )
    else:
        # The saved state, still rotated as after round 11.
        asm += (
            ['mov x%d,x5' % tmp[0]]
            + ['ldp x%d,x%d,[x%d,#%d]' % (reg[i], reg[i + 1], tmp[0], 8 * i) for i in range(0, 24, 2)]
            + ['ldr x%d,[x%d,#192]' % (reg[24], tmp[0])]
        )
    for k in range(12 * (h == 1), 24 - 12 * (h == 0)):
        asm += sc(reg, rot, tmp, k)
    asm.append('ldr x%d,[sp,#16]' % tmp[0])
    if h:
        # Lanes 0-15, rotated back, 64 bytes apart.
        asm += ['ror x%d,x%d,#%d' % (reg[i], reg[i], -rot[i] % 64) for i in range(16) if rot[i]] + [
            'str x%d,[x%d,#%d]' % (reg[i], tmp[0], 64 * i) for i in range(16)
        ]
    else:
        # All 25 lanes as they stand, with their pending rotations.
        asm += ['stp x%d,x%d,[x%d,#%d]' % (reg[i], reg[i + 1], tmp[0], 8 * i) for i in range(0, 24, 2)] + [
            'str x%d,[x%d,#192]' % (reg[24], tmp[0])
        ]
    return asm


# S[r]: BLAKE3's message word order in round r, each the previous one permuted.
S = [list(range(16))]
for r in range(6):
    S.append([S[-1][i] for i in (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)])
# steps[k]: the four message words that half-step k (round k//4; columns, then diagonals; first or second
# half of G) adds, one per G.
steps = [[S[r][8 * e + 2 * j + h] for j in range(4)] for r in range(7) for e in range(2) for h in range(2)]
# out: the four message words kept on the stack, chosen so that the most any half-step after the first needs
# at once is least, then so that the first half-step (done in the prologue) uses as many of them as possible.
out = min(
    itertools.combinations(range(16), 4),
    key=lambda c: (max(len(set(c) & set(s)) for s in steps[1:]), -len(set(c) & set(steps[0]))),
)


def b3():
    """Emit BLAKE3 compression of 4 inputs, one per 32-bit lane; return (prologue, rounds, epilogue).

    The rounds are in natural order; only the prologue is used, since sched() gives the rounds and epilogue. x0:
    output, 8 vectors; x1: chaining value, 8 vectors; x2, x3: message words 0-7 and 8-15, a vector each. State
    word i is in v(vreg[i]): words 0-7 in v4-v11 (chaining value), 8-11 in v12-v15 (IV, from .Liv), 12 in v0
    (counter), 13 in v3 (zeroed), 14 in v1 (block length), 15 in v2 (flags); v0-v2 are the arguments t, n, f as
    passed in. Resident message words are in v16-v27. The words of out are stored at [sp,#192 + 16i] and reloaded
    into v28-v30 as needed; v31 holds the tbl index for a rotation by 8.
    """
    vreg = list(range(4, 16)) + [0, 3, 1, 2]
    resident = [i for i in range(16) if i not in out]
    mreg = {w: 16 + i for i, w in enumerate(resident)}
    free = [28, 29, 30]
    # addr(w): address of message word w; words 0-7 from x2, 8-15 from x3.
    addr = lambda w: '[x%d,#%d]' % (2 + w // 8, 16 * (w % 8))
    pro = ['ldr q%d,%s' % (28 + i, addr(word)) for i, word in enumerate(out)] + [
        'ldp q4,q5,[x1]',
        'ldp q6,q7,[x1,#32]',
        'stp q28,q29,[sp,#192]',
        'stp q30,q31,[sp,#224]',
    ]
    word = 0
    # Resident words, in pairs where both are resident and in the same block.
    while word < 16:
        if word in mreg and word + 1 in mreg and word != 7:
            pro.append('ldp q%d,q%d,%s' % (mreg[word], mreg[word + 1], addr(word)))
            word += 1
        elif word in mreg:
            pro.append('ldr q%d,%s' % (mreg[word], addr(word)))
        word += 1
    # The first half-step's message words are added while the stack words are still in v28-v31.
    pro += (
        ['ldp q8,q9,[x1,#64]', 'ldp q10,q11,[x1,#96]', 'adr x1,.Liv']
        + [
            'add v%d.4s,v%d.4s,v%d.4s' % (vreg[j], vreg[j], mreg.get(word, 28 + out.index(word) if word in out else 0))
            for j, word in enumerate(steps[0])
        ]
        + ['ldp q12,q13,[x1]', 'ldp q14,q15,[x1,#32]', 'ldr q31,[x1,#64]', 'movi v3.16b,#0']
    )
    body = []
    vop = lambda p, d, a, b, z='4s': body.append('%s v%d.%s,v%d.%s,v%d.%s' % (p, d, z, a, z, b, z))
    for step in range(28):
        diag, half = step // 2 % 2, step % 2
        quads = [(j, 4 + (j + diag) % 4, 8 + (j + 2 * diag) % 4, 12 + (j + 3 * diag) % 4) for j in range(4)]
        nxt = steps[step + 1] if step < 27 else []
        spill = {word: free[i] for i, word in enumerate(word for word in nxt if word in out)}
        body += ['ldr q%d,[sp,#%d]' % (r, 192 + 16 * out.index(word)) for word, r in spill.items()]
        for A, B, C, D in quads:
            vop('add', vreg[A], vreg[A], vreg[B])
        for A, B, C, D in quads:
            vop('eor', vreg[D], vreg[D], vreg[A], '16b')
        # d rotated right by 16 (rev32 on halfwords) or 8 (tbl with v31).
        for A, B, C, D in quads:
            body.append(
                'tbl v%d.16b,{v%d.16b},v31.16b' % (vreg[D], vreg[D])
                if half
                else 'rev32 v%d.8h,v%d.8h' % (vreg[D], vreg[D])
            )
        for A, B, C, D in quads:
            vop('add', vreg[C], vreg[C], vreg[D])
        # The next half-step's message words, added to a now.
        for j, word in enumerate(nxt):
            vop('add', vreg[j], vreg[j], mreg.get(word) or spill[word])
        for A, B, C, D in quads:
            vop('eor', vreg[B], vreg[B], vreg[C], '16b')
        # b rotated right by 12 or 7 with shl and sri into a free register, which then holds b; the old
        # register is freed. Three temporaries: three shl, then one sri, one shl and three sri.
        shift = 7 if half else 12
        rtmp = {}
        for x in (0, 1, 2, 4, 3, 5, 6, 7):
            B = quads[x % 4][1]
            if x < 4:
                rtmp[x] = free.pop(0)
                body.append('shl v%d.4s,v%d.4s,#%d' % (rtmp[x], vreg[B], 32 - shift))
            else:
                body.append('sri v%d.4s,v%d.4s,#%d' % (rtmp[x - 4], vreg[B], shift))
                free.append(vreg[B])
                vreg[B] = rtmp[x - 4]
    # Output words 0-7: state word i ^ word i+8.
    for i in range(8):
        vop('eor', vreg[i], vreg[i], vreg[i + 8], '16b')
    return pro, body, ['stp q%d,q%d,[x0,#%d]' % (vreg[i], vreg[i + 1], 16 * i) for i in range(0, 8, 2)]


def sched(LAT=2):
    """The rounds of b3(), list-scheduled for two pipes with shifts on one; return (rounds, epilogue).

    Registers and stack slots are as in b3(). LAT is the latency of a vector operation; a load's is 5. Each cycle
    holds at most one load and two other operations, of which only the first may be a shift.
    """
    vreg = list(range(4, 16)) + [0, 3, 1, 2]
    resident = [i for i in range(16) if i not in out]
    mreg = {w: 16 + i for i, w in enumerate(resident)}
    # (op, dst, srcs, arg) on names: a state word is its number, ('t', step, j) the temporary of a rotation,
    # ('m', step, j) a reloaded stack word, ('r', w) resident word w. arg is the half for rot/shl/sri and the
    # word for ldr.
    ops = []
    for step in range(28):
        diag, half = step // 2 % 2, step % 2
        for j in range(4):
            A, B, C, D = j, 4 + (j + diag) % 4, 8 + (j + 2 * diag) % 4, 12 + (j + 3 * diag) % 4
            ops += [
                ('add', A, [A, B], 0),
                ('eor', D, [D, A], 0),
                ('rot', D, [D], half),
                ('add', C, [C, D], 0),
                ('eor', B, [B, C], 0),
                ('shl', ('t', step, j), [B], half),
                ('sri', B, [('t', step, j), B], half),
            ]
            if step < 27:
                word = steps[step + 1][j]
                if word in out:
                    ops.append(('ldr', ('m', step, j), [], word))
                ops.append(('add', A, [A, ('m', step, j) if word in out else ('r', word)], 0))
    ops += [('eor', i, [i, i + 8], 0) for i in range(8)]
    # deps[i]: (op, least distance in cycles). A read waits for the last write of the name; a write for the
    # reads since then (distance 0). A load waits for the first add of its own G (seven ops earlier), which
    # bounds how early it takes a temporary.
    deps = [[] for _ in ops]
    last_write = {}
    readers = {}
    for i, (o, dst, srcs, _) in enumerate(ops):
        deps[i] = (
            [(last_write[x], 5 if ops[last_write[x]][0] == 'ldr' else LAT) for x in srcs if x in last_write]
            + [(y, 0) for y in readers.get(dst, [])]
            + ([(i - 7, 0)] if o == 'ldr' else [])
        )
        for x in srcs:
            readers.setdefault(x, []).append(i)
        last_write[dst] = i
        readers[dst] = []
    # prio[i]: the longest path in cycles from op i to the end.
    prio = [0] * len(ops)
    for i in range(len(ops) - 1, -1, -1):
        for y, lat in deps[i]:
            prio[y] = max(prio[y], prio[i] + lat)
    # phys: the register of each name. v28-v30 are allocated to loads and shl, and freed by the sri
    # (b's old register) and by the add that consumes a loaded word.
    issued = {}
    free = [28, 29, 30]
    phys = {i: vreg[i] for i in range(16)}
    phys.update({('r', w): r for w, r in mreg.items()})
    o = []
    cycle = 0
    pending = list(range(len(ops)))
    while pending:
        for slot in 'LS0':
            # Candidates among the first 80 pending ops. A load leaves one register free for a shl.
            ready = [
                i
                for i in pending[:80]
                if all(y in issued and issued[y] + lat <= cycle for y, lat in deps[i])
                and (ops[i][0] == 'ldr') == (slot == 'L')
                and (slot != '0' or ops[i][0] not in ('shl', 'sri'))
                and len(free) > {'ldr': 1, 'shl': 0}.get(ops[i][0], -1)
            ]
            if not ready:
                continue
            # Shifts first, then the longest path, then program order.
            i = max(ready, key=lambda i: (ops[i][0] in ('shl', 'sri'), prio[i], -i))
            pending.remove(i)
            issued[i] = cycle
            x, dst, srcs, arg = ops[i]
            shift = 7 if arg else 12
            if x in ('ldr', 'shl'):
                phys[dst] = free.pop(0)
            if x == 'ldr':
                o.append('ldr q%d,[sp,#%d]' % (phys[dst], 192 + 16 * out.index(arg)))
            elif x == 'shl':
                o.append('shl v%d.4s,v%d.4s,#%d' % (phys[dst], phys[srcs[0]], 32 - shift))
            elif x == 'sri':
                o.append('sri v%d.4s,v%d.4s,#%d' % (phys[srcs[0]], phys[dst], shift))
                free.append(phys[dst])
                phys[dst] = phys[srcs[0]]
            elif x == 'rot':
                o.append(
                    'tbl v%d.16b,{v%d.16b},v31.16b' % (phys[dst], phys[dst])
                    if arg
                    else 'rev32 v%d.8h,v%d.8h' % (phys[dst], phys[dst])
                )
            else:
                arr = '4s' if x == 'add' else '16b'
                o.append('%s v%d.%s,v%d.%s,v%d.%s' % (x, phys[dst], arr, phys[srcs[0]], arr, phys[srcs[1]], arr))
                if type(srcs[1]) == tuple and srcs[1][0] == 'm':
                    free.append(phys[srcs[1]])
        cycle += 1
    return o, ['stp q%d,q%d,[x0,#%d]' % (phys[i], phys[i + 1], 16 * i) for i in range(0, 8, 2)]


def mix(a, b):
    """Merge vector instructions a with integer instructions b, keeping the order within each.

    Each element of a is followed by a share of b, spread evenly. The remainder of b goes at the end. When b is
    the longer, each share is one or three instructions.
    """
    merged = []
    j = 0
    for i, x in enumerate(a):
        # one or three: in-order cores pair vector + integer, integer + integer
        k = i + 1 + 2 * ((len(b) - len(a)) * (i + 1) // len(a) // 2) if len(b) > len(a) else len(b) * (i + 1) // len(a)
        merged += [x] + b[j:k]
        j = k
    return merged + b[j:]


# Stack frame (256 bytes): [sp] lane 24 during theta; [sp,#8] x0 while Keccak runs; [sp,#16] where Keccak's
# result goes; [sp,#32] to [sp,#127] x19-x30 (sx); [sp,#128] to [sp,#191] d8-d15 (sd); [sp,#192] to
# [sp,#255] the four message words of out.
sx = lambda o: ['%s x%d,x%d,[sp,#%d]' % (o, 19 + 2 * i, 20 + 2 * i, 32 + 16 * i) for i in range(6)]
sd = lambda o: ['%s d%d,d%d,[sp,#%d]' % (o, 8 + 2 * i, 9 + 2 * i, 128 + 16 * i) for i in range(4)]
# fn(n, b): function n (weak, hidden) with body b inside the 256-byte frame. hint #34 is bti c, the landing pad.
fn = lambda n, b: (
    ['.p2align 6', '.weak ' + n, '.hidden ' + n, '.type %s,%%function' % n, n + ':', 'hint #34', 'sub sp,sp,#256']
    + b
    + ['add sp,sp,#256', 'ret', '.size %s,.-%s' % (n, n)]
)
# The prologue from b3(); the scheduled rounds and epilogue from sched().
p, m, e = b3()
m, e = sched()
# Keccak register map shared by b3vA and b3vB, so that b3vB continues from the state b3vA saves.
st = (G[5:], [0] * 25)
o = ['.text'] + fn('b3vN', sd('stp') + p + m + e + sd('ldp'))
# b3vA (h = 0) keeps x0 at [sp,#8] and x5 (the state) at [sp,#16]; b3vB (h = 1) keeps the job's y there.
for h in 0, 1:
    o += fn(
        'b3v' + 'AB'[h],
        sd('stp')
        + mix(p, sx('stp') + ['ldr x6,[x4,#16]'] * h + ['stp x0,x%d,[sp,#8]' % (5 + h)])
        + mix(m, kec(h, st) + ['ldr x0,[sp,#8]'] + sx('ldp'))
        + e
        + sd('ldp'),
    )
# kec1: the job pointer arrives in x0; its y goes to [sp,#16].
o += fn('kec1', sx('stp') + ['mov x4,x0', 'ldr x6,[x0,#16]', 'str x6,[sp,#16]'] + kec(2, (G[5:], [0] * 25)) + sx('ldp'))
# .Liv: BLAKE3's IV words 0-3, each in four lanes; then the tbl index that rotates each 32-bit word right by 8.
# .Lrc: the Keccak round constants.
o += (
    ['.p2align 4', '.Liv:']
    + ['.word %s,%s,%s,%s' % ((x,) * 4) for x in ('0x6A09E667', '0xBB67AE85', '0x3C6EF372', '0xA54FF53A')]
    + ['.byte 1,2,3,0,5,6,7,4,9,10,11,8,13,14,15,12', '.Lrc:']
    + ['.quad ' + hex(x) for x in RC]
)
open('bin/interleave.h', 'w').write(
    '// made by gen_interleave.py\n__asm__(' + '\n'.join('"%s\\n"' % x for x in o) + ');\n'
)
