"""Writes straight-line AVX-512 kernels to kernels.S, using a linear-scan register allocator.

Run with `python3 emit_kernels.py` in this folder. The script also executes emit_field_kernels.py, whose
kernels are added to the same list of lines, before writing kernels.S. For each round kernel it prints
the counts of the emitted code.

Each kernel starts as a list of operations on virtual registers (class G), with memory operands marked by
M. The list is scheduled for a model with two vector ports and one memory access each cycle, under a
limit on live registers. Next, a linear scan maps it onto zmm0..zmm31. The limit is lowered from 31 to 16
until the scan fits. The round kernels work on a Keccak state over E = GF(2^16), scaled by KA. Each lane
is two byte planes, at A[2*lane+plane]. Because a zmm holds one plane of one lane, with byte z at
position z, rotating a lane is a byte permutation.
"""

import sys, re

# rho rotation of lane x + 5*y
RHO = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
# pi: the lane that lands at (X, Y) is lane x + 5*y with x = (X + 3*Y) mod 5, y = X
SRC = lambda X, Y: (X + 3 * Y) % 5 + 5 * X


class M(str):
    """A memory operand in AT&T syntax; an unwrapped string names a virtual register."""

    pass


class G:
    """A kernel under construction, as a list of operations (kind, dest, args, imm).

    dest is a fresh virtual register name 'v<n>' (None for stores and raw lines). args are virtual
    names or M operands; at most one M per operation. imm is the immediate, the text of a raw line,
    the instruction of a store, the mask suffix of 'ldu' or the instruction prefix of 'sh'.
    """

    def __init__(s, pin):
        """pin: virtual name -> zmm number, for values live on entry."""
        s.ops = []
        s.n = 0
        s.pin = dict(pin)  # name->phys, live on entry

    def new(s):
        """Returns a fresh virtual register name."""
        s.n += 1
        return 'v%d' % s.n

    def op(s, k, *a, imm=None):
        """Appends an operation of kind k on the operands a and returns its destination name."""
        d = s.new()
        s.ops.append((k, d, list(a), imm))
        return d

    def ld(s, m):
        """Load of the memory operand m."""
        return s.op('ld', M(m))

    def st(s, v, m):
        """Store of v to m with vmovdqa64."""
        s.ops.append(('st', None, [v, M(m)], None))

    def nt(s, v, m):
        """Non-temporal store of v to m."""
        s.ops.append(('st', None, [v, M(m)], 'vmovntdq'))

    def raw(s, t):
        """A literal line t; raw lines keep their order among themselves."""
        s.ops.append(('raw', None, [], t))

    def x(s, *a):
        """XOR of any registers and memory operands, as a tree of 3-input (x3) and 2-input (x2) XORs.

        Each XOR accepts at most one memory operand, in its last place. Memory operands are loaded into
        registers when they outnumber the XORs left to absorb them.
        """
        a = list(a)
        regs = [t for t in a if not isinstance(t, M)]
        mems = [t for t in a if isinstance(t, M)]
        while len(regs) + len(mems) > 1:
            tot = len(regs) + len(mems)
            arity = 3 if tot >= 3 else 2
            steps = tot // 2
            while len(mems) > steps or len(regs) < arity - 1:
                regs.append(s.ld(mems.pop()))
            if mems:
                args = regs[: arity - 1] + [mems.pop()]
                regs = regs[arity - 1 :]
            else:
                args = regs[:arity]
                regs = regs[arity:]
            regs.insert(0, s.op('x3' if arity == 3 else 'x2', *args))
        return regs[0] if regs else s.ld(mems[0])

    def mul(s, a, b):
        """Product in GF(256), byte by byte (vgf2p8mulb)."""
        return s.op('mul', a, b)

    def af(s, a, m, i=0):
        """Affine map of each byte of a by the matrix m, plus the constant byte i (vgf2p8affineqb)."""
        return s.op('af', a, m, imm=i)

    def reuse(s, W, ban=()):
        """Replaces memory operands by registers that already hold their values.

        A memory operand whose value was in a register at most W operations ago is read from that
        register. W: the window; ban: (operation index, operand) pairs not to replace. Records the
        replaced pairs in s.links and, in s.src, the original index of each new operation.
        """
        ops = [(k, d, list(a), i) for k, d, a, i in s.ops]
        last = {}  # virtual name -> index of its last use
        val = {}  # operand -> (register holding its value, or None; index of the last access)
        alias = {}  # dropped load -> register that replaces it
        preload = {}  # index -> load inserted before that operation
        drop = set()
        s.links = []
        for i, (k, d, a, _) in enumerate(ops):
            for t in a:
                if not isinstance(t, M):
                    last[t] = i
        for i, (k, d, a, _) in enumerate(ops):
            a[:] = [alias.get(t, t) if not isinstance(t, M) else t for t in a]
            m = [t for t in a if isinstance(t, M)]
            # broadcasts and operands with a mask or broadcast suffix are left as they are
            if not m or k == 'bc' or '{' in m[0]:
                continue
            m = m[0]
            if k == 'st':
                val[m] = (a[0], i)
                continue
            v, j = val.get(m, (None, -(10**9)))
            # reused if the register is live here, or if its last use or the last access is at most W back
            if m in val and i - max(j, min(i, last.get(v, -1))) <= W and (i, m) not in ban:
                s.links.append((i, m))
                if v is None:
                    # the earlier access read m as an operand: load it into a register there instead
                    v = s.new()
                    preload[j] = ('ld', v, [m], None)
                    b = ops[j][2]
                    b[b.index(m)] = v
                if k == 'ld':
                    alias[d] = v
                    drop.add(i)
                    last[v] = max(last.get(v, 0), last.get(d, i))
                else:
                    a[a.index(m)] = v
                val[m] = (v, i)
            else:
                val[m] = (d if k == 'ld' else None, i)
        s.ops = []
        s.src = []
        for i, o in enumerate(ops):
            if i in preload:
                s.ops.append(preload[i])
                s.src.append(i)
            if i not in drop:
                s.ops.append(o)
                s.src.append(i)

    def sched(s, out, keep, W, RM):
        """Reorders s.ops; returns the new order and the number of cycles of the model.

        out: zmm number -> name live at exit; keep: names live at exit; W: search distance past the
        oldest unissued operation; RM: most live registers.
        """
        # list scheduling for an in-order model: two vector ports, one memory access a cycle, at most RM live registers
        ops = s.ops
        n = len(ops)
        dep = [[] for _ in ops]  # dep[i]: (j, l) means operation i may issue l cycles after j
        def_at = {}  # name -> defining operation
        store_at = {}  # operand -> last store to it
        loads_at = {}  # operand -> reads of it since that store
        gpr_def = {}  # general register -> last raw line that writes it
        gpr_uses = {}  # general register -> operations that use it since that line
        last_raw = None
        LAT = dict(ld=8, bc=8, x2=1, x3=1, mul=5, af=5, perm=3, rol=1, sh=3, ldu=8, chi=1, shl=1, ald=3, st=1, raw=1)
        uses = {}  # name -> uses not yet issued
        for i, (k, d, a, imm) in enumerate(ops):
            ms = [t for t in a if isinstance(t, M)]
            for t in a:
                if not isinstance(t, M):
                    uses[t] = uses.get(t, 0) + 1
                    if t in def_at:
                        dep[i].append((def_at[t], LAT[ops[def_at[t]][0]]))
            for m in ms:
                if m in store_at:
                    dep[i].append((store_at[m], 6))
                if k == 'st':
                    dep[i] += [(j, 0) for j in loads_at.get(m, [])]
                    store_at[m] = i
                    loads_at[m] = []
                else:
                    loads_at.setdefault(m, []).append(i)
                # address registers written by raw lines
                for r in re.findall(r'%\w+', m):
                    if r in gpr_def:
                        dep[i].append((gpr_def[r], 5))
                    gpr_uses.setdefault(r, []).append(i)
            if k == 'raw':
                if last_raw is not None:
                    dep[i].append((last_raw, 0))
                last_raw = i
                if not imm.startswith('prefetch'):
                    # the last operand of a raw line is the register it writes
                    r = imm.split(',')[-1]
                    dep[i] += [(j, 0) for j in gpr_uses.get(r, [])]
                    gpr_def[r] = i
                    gpr_uses[r] = []
            if d:
                def_at[d] = i
        for t in list(out.values()) + list(keep):
            uses[t] = uses.get(t, 0) + 1
        live = sum(1 for t in s.pin if uses.get(t))
        issued = [None] * n  # cycle of each issued operation
        order = []
        cycle = 0
        pa = pb = mm = 0  # port A, port B and the memory access taken in this cycle
        first = 0  # oldest operation not issued

        def delta(i):
            # change of the live count if operation i issues: its result minus the names it uses last
            k, d, a, _ = ops[i]
            return (1 if d else 0) - sum(1 for t in set(a) if not isinstance(t, M) and uses[t] == a.count(t))

        while first < n:
            pick = None
            for i in range(first, min(n, first + W)):
                if issued[i] is not None or any(issued[j] is None or issued[j] + l > cycle for j, l in dep[i]):
                    continue
                k = ops[i][0]
                m = any(isinstance(t, M) for t in ops[i][2])
                # mul/af/shl/rol on port A, perm/ald/sh on port B, XORs on either
                if (
                    (m and mm)
                    or (k in ('mul', 'af', 'shl', 'rol') and pa)
                    or (k in ('perm', 'ald', 'sh') and pb)
                    or (k in ('x2', 'x3', 'chi') and pa and pb)
                ):
                    continue
                if k == 'raw' and i > first + 8:
                    continue
                if i != first and delta(i) > 0 and live + 1 > RM:
                    continue
                pick = i
                break
            if pick is None:
                cycle += 1
                pa = pb = mm = 0
                continue
            k, d, a, _ = ops[pick]
            live += delta(pick)
            for t in a:
                if not isinstance(t, M):
                    uses[t] -= 1
            mm |= m
            if k in ('mul', 'af', 'shl', 'rol'):
                pa = 1
            elif k in ('perm', 'ald', 'sh'):
                pb = 1
            elif k in ('x2', 'x3', 'chi'):
                if pb:
                    pa = 1
                else:
                    pb = 1
            issued[pick] = cycle
            order.append(ops[pick])
            while first < n and issued[first] is not None:
                first += 1
        return order, cycle

    def emit(s, out, keep=()):
        """Schedules and allocates; returns the assembly lines and the counts.

        Tries live-register limits from 31 down to 16 until allocation succeeds, and adds the model's cycles
        ('sim') and the limit ('RM') to the counts. If every limit fails, allocates the unscheduled list.
        """
        W = 40
        unscheduled = s.ops
        for RM in range(31, 15, -1):
            s.ops = unscheduled
            s.ops, cy = s.sched(out, keep, W, RM)
            try:
                lines, counts = s.emit0(out, keep)
                counts['sim'] = cy
                counts['RM'] = RM
                return lines, counts
            except Exception:
                pass
        s.ops = unscheduled
        return s.emit0(out, keep)

    def emit0(s, out, keep=()):
        """Linear-scan allocation of s.ops onto zmm0..zmm31; returns the lines and the counts.

        Raises an exception when no register is free. Counts alu and memory operations, moves, port A
        and port B operations, and the most registers in use. Ends with the moves that put each name of
        out in its register.
        """
        # out: phys->name wanted at exit; keep: names never freed
        last = {}
        for i, (k, d, a, _) in enumerate(s.ops):
            for t in a:
                if not isinstance(t, M):
                    last[t] = i
        for t in list(out.values()) + list(keep):
            last[t] = 1 << 30
        want = {v: p for p, v in out.items()}
        loc = dict(s.pin)  # name -> zmm number
        free = [reg for reg in range(32) if reg not in loc.values()]
        lines = []
        cnt = dict(alu=0, mem=0, mov=0, pa=0, pb=0, peak=0)
        for t in list(loc):
            if t not in last:
                free.append(loc.pop(t))
        z = lambda t: t if isinstance(t, M) else '%%zmm%d' % loc[t]
        for i, (k, d, a, imm) in enumerate(s.ops):
            if k == 'raw':
                lines.append(imm)
                continue
            cnt['mem'] += any(isinstance(t, M) for t in a)
            if k == 'st':
                lines.append('%s %s,%s' % (imm or 'vmovdqa64', z(a[0]), a[1]))
                if last[a[0]] == i:
                    free.append(loc.pop(a[0]))
                continue
            dying = [t for t in dict.fromkeys(a) if not isinstance(t, M) and last[t] == i]
            src = [z(t) for t in a]
            if k in ('x3', 'chi'):
                # vpternlogq overwrites one source: take a source used here for the last time (for x3 one
                # already in the register wanted at exit; for chi only the first), else copy the first
                cands = (
                    ([t for t in dying if loc[t] == want.get(d)] or dying)
                    if k == 'x3'
                    else [t for t in dying if t == a[0]]
                )
                if cands:
                    t = cands[0]
                    reg = loc[t]
                    j = a.index(t)
                else:
                    if not free:
                        raise Exception('regs at %d' % i)
                    reg = want[d] if want.get(d) in free else free[0]
                    free.remove(reg)
                    j = 0
                    lines.append('vmovdqa64 %s,%%zmm%d' % (src[0], reg))
                    cnt['mov'] += 1
                others = src[:j] + src[j + 1 :]
                lines.append('vpternlogq $%d,%s,%s,%%zmm%d' % (0x96 if k == 'x3' else 0xD2, others[1], others[0], reg))
                for t in dying:
                    p = loc.pop(t)
                    if p != reg:
                        free.append(p)
            else:
                # sources used for the last time are freed first, so the result may take their register
                for t in dying:
                    free.append(loc.pop(t))
                if not free:
                    raise Exception('regs at %d' % i)
                reg = want[d] if want.get(d) in free else ([f for f in free if f not in out] or free)[0]
                free.remove(reg)
                dst = '%%zmm%d' % reg
                if k == 'ld':
                    lines.append('vmovdqa64 %s,%s' % (src[0], dst))
                elif k == 'bc':
                    lines.append('vpbroadcastq %s,%s' % (src[0], dst))
                elif k == 'x2':
                    lines.append('vpxorq %s,%s,%s' % (src[1], src[0], dst))
                elif k == 'mul':
                    lines.append('vgf2p8mulb %s,%s,%s' % (src[1], src[0], dst))
                    cnt['pa'] += 1
                elif k == 'af':
                    lines.append('vgf2p8affineqb $%d,%s,%s,%s' % (imm, src[1], src[0], dst))
                    cnt['pa'] += 1
                elif k == 'perm':
                    lines.append('vpermb %s,%s,%s' % (src[0], src[1], dst))
                    cnt['pb'] += 1
                elif k == 'rol':
                    lines.append('vprolq $%d,%s,%s' % (imm, src[0], dst))
                    cnt['pa'] += 1
                elif k == 'sh':
                    lines.append('%s%s,%s' % (imm, ','.join(src[::-1]), dst))
                    cnt['pb'] += 1
                elif k == 'ldu':
                    lines.append('vmovdqu8 %s,%s%s' % (src[0], dst, imm))
                elif k == 'shl':
                    lines.append('vpshldd $%d,%s,%s,%s' % (imm, src[1], src[0], dst))
                    cnt['pa'] += 1
                elif k == 'ald':
                    lines.append('valignd $%d,%s,%s,%s' % (imm, src[0], src[0], dst))
                    cnt['pb'] += 1
            loc[d] = reg
            cnt['alu'] += k not in ('ld', 'bc', 'ldu')
            cnt['peak'] = max(cnt['peak'], 32 - len(free))
            if d not in last:
                free.append(loc.pop(d))
        # parallel move into the exit registers; a cycle is broken through a free register
        moves = {p: loc[v] for p, v in out.items() if loc[v] != p}
        while moves:
            p = next((p for p in moves if p not in moves.values()), None)
            if p is None:
                p = next(iter(moves))
                t = [f for f in range(32) if f not in loc.values() and f not in out][0]
                lines.append('vmovdqa64 %%zmm%d,%%zmm%d' % (p, t))
                cnt['mov'] += 1
                for q in moves:
                    if moves[q] == p:
                        moves[q] = t
            lines.append('vmovdqa64 %%zmm%d,%%zmm%d' % (moves.pop(p), p))
            cnt['mov'] += 1
        return lines, cnt


def rot(g, vs, r, base='%r8'):
    """Rotates each vector of vs by r byte positions (byte z goes to z + r mod 64).

    A multiple of 4 is a valignd by 16 - r/4 dwords; other amounts are a vpermb with the index
    loaded from 64*r(base), the table ROT.
    """
    if r == 0:
        return vs
    if r % 4 == 0:
        return [g.op('ald', v, imm=16 - r // 4) for v in vs]
    ix = g.ld('%d(%s)' % (64 * r, base))
    return [g.op('perm', v, ix) for v in vs]


def rot2(g, v, r):  # no index load; 'ix' rotates by one
    """Rotates v by r byte positions with the index 'ix' for one position, held in a register.

    r%4 == 0: valignd by 16 - r/4 dwords; r%4 == 1: vpermb by one, then valignd; otherwise vpshldd by
    8*(r%4) bits of the rotations by r//4 and r//4 + 1 dwords.
    """
    al = lambda v, a: g.op('ald', v, imm=16 - a) if a % 16 else v
    if r % 4 == 0:
        return al(v, r // 4)
    if r % 4 == 1:
        return al(g.op('perm', v, 'ix'), r // 4)
    return g.op('shl', al(v, r // 4), al(v, r // 4 + 1), imm=8 * (r % 4))


def fn(name, body):
    """Wraps body as the global function name, aligned to 64 bytes, from its landing pad to ret."""
    return ['.p2align 6', '.globl ' + name, '.type %s,@function' % name, name + ':', 'endbr64'] + body + ['ret']


O = ['.text']
PFE = 16
PFQ = 2 * PFE  # lines a layer; r11 is a linear pointer
NPE = 6  # planes 2*X+e below NPE sum their column parity in two parts (chiE, lin=1)


def pfe(g, i, a='%r10', b='%rax'):
    """Emits prefetch i of a round: prefetcht1 at 64*(i//4)(%r11) plus 0, a, 2*a or b, by i%4.

    Because the callers set %rax to 3*%r10, the four streams are one stride apart.
    """
    g.raw('prefetcht1 %d(%%r11%s)' % (64 * (i // 4), ['', ',' + a, ',' + a + ',2', ',' + b][i % 4]))


def rep(n, c):
    """Prints the kernel name n, its counts c, and the ALU cycles at two ports and the memory accesses."""
    print(n, c, 'cyc alu %.0f mem %.0f' % (c['alu'] / 2, c['mem']))


# ---- E = GF(2^16), state scaled by KA, A[2*lane+plane]: rdi=A rsi=O rdx=rc ecx=rounds r8=ROT
# r9=consts(sg); lin=0: the first linear step was applied already
def chiE(g, b, lin, Y, C, P=2):
    """Emits chi and iota for row Y, stores the row to O and sums column parities for the next theta.

    b[X] = [plane 0, plane 1] of the lane at (X, Y) after theta, rho and pi. Lane X + 5*Y plane e is
    stored at 64*(2*(X+5*Y)+e)(%rsi). The round constant at (%rdx) goes into plane 0 of lane 0.
    C[X][e] gets the parity of column X, plane e, at row 4, partly from the stored rows read back.
    The round's PFE prefetches are spread over its 25 lanes. P is unused.
    """
    sums = [None] * 5

    def psum(i):
        # b[i][0] + b[i][1], built at most once
        if sums[i] is None:
            sums[i] = g.x(b[i][0], b[i][1])
        return sums[i]

    for X in range(5):
        u, v = (X + 1) % 5, (X + 2) % 5
        for i in range((5 * Y + X) * PFE // 25, (5 * Y + X + 1) * PFE // 25):
            pfe(g, i)
        # three GF(256) products; af(., 'sg', 1) applies the matrix in zmm31 and adds the constant 1
        # plane 0: b[u][1]*b[v][1] + b[X][0] + p0, with p0 = af(b[u][0]) * b[v][0]
        # plane 1: af(b[u][0] + b[u][1]) * (b[v][0] + b[v][1]) + p0 + b[X][1]
        p0 = g.mul(g.af(b[u][0], 'sg', 1), b[v][0])
        o0 = g.x(g.mul(b[u][1], b[v][1]), b[X][0], p0, *([M('(%rdx)')] if X + Y == 0 else []))
        o1 = g.x(g.mul(g.af(psum(u), 'sg', 1), psum(v)), p0, b[X][1])
        for e, o in enumerate((o0, o1)):
            g.st(o, '%d(%%rsi)' % (64 * (2 * (X + 5 * Y) + e)))
            m = lambda y: M('%d(%%rsi)' % (64 * (2 * (X + 5 * y) + e)))
            if 2 * X + e < (NPE if lin else 10):
                # rows 0..2 summed at row 2, rows 3 and 4 added at row 4
                if Y == 2:
                    C[X][e] = g.x(o, m(0), m(1))
                if Y == 4:
                    C[X][e] = g.x(o, C[X][e], m(3))
            elif Y == 4:
                C[X][e] = g.x(o, *[m(y) for y in range(4)])


def mkD(g, C, P):
    """Emits theta's D[x][e] = C[x-1][e] + C[x+1][e] rotated by one, for P planes.

    The rotation by one is a vpermb with the index at 64(%r8).
    """
    ix = g.ld('64(%r8)')
    D = [[None] * P for _ in range(5)]
    for e in range(P):
        R = [g.op('perm', C[x][e], ix) for x in range(5)]
        for x in range(5):
            D[x][e] = g.x(C[(x + 4) % 5][e], R[(x + 1) % 5])
    return D


def roundE(lin):
    """Returns the lines of one round from A at %rdi to O at %rsi and prints its counts.

    lin=1: each lane gets theta (plus D of its column, held in zmm21+2x+e), rho and pi as it is
    loaded. lin=0: the lanes are loaded as they are. Then chiE for each row, and D of the new state is
    left in zmm21+2x+e for the next round. The matrix 'sg' stays in zmm31.
    """
    pin = {'sg': 31}
    if lin:
        pin.update({'D%d%d' % (x, e): 21 + 2 * x + e for x in range(5) for e in range(2)})
    g = G(pin)
    C = [[None] * 2 for _ in range(5)]
    for Y in range(5):
        b = [None] * 5
        for X in (1, 2, 0, 3, 4):
            q = SRC(X, Y)
            b[X] = (
                rot(g, [g.x('D%d%d' % (q % 5, e), M('%d(%%rdi)' % (64 * (2 * q + e)))) for e in range(2)], RHO[q])
                if lin
                else [g.ld('%d(%%rdi)' % (64 * (2 * (X + 5 * Y) + e))) for e in range(2)]
            )
        chiE(g, b, lin, Y, C)
    D = mkD(g, C, 2)
    L, c = g.emit({21 + 2 * x + e: D[x][e] for x in range(5) for e in range(2)}, ['sg'])
    rep('E%d' % lin, c)
    return L


def proE():
    """Returns the lines that put D of the state at %rdi in zmm21+2x+e, with 'sg' kept in zmm31."""
    g = G({'sg': 31})
    C = [[g.x(*[M('%d(%%rdi)' % (64 * (2 * (x + 5 * y) + e))) for y in range(5)]) for e in range(2)] for x in range(5)]
    D = mkD(g, C, 2)
    return g.emit({21 + 2 * x + e: D[x][e] for x in range(5) for e in range(2)}, ['sg'])[0]


# after a round: swap state and output, next round constant, count down the rounds
nxt = ['xchg %rdi,%rsi', 'add $64,%rdx', 'dec %ecx']
# exits: 32(rsp) = mode (0 store D in the free buffer, 1 linear step to out, 2 pack the first quad to out),
# 40(rsp) = out; consts r9: sg, 4 indices, 4 factors
DP = {'D%d%d' % (x, e): 21 + 2 * x + e for x in range(5) for e in range(2)}
# theta of lane q: D of its column plus both planes of the lane at %rdi
th = lambda g, q: [g.x('D%d%d' % (q % 5, e), M('%d(%%rdi)' % (64 * (2 * q + e)))) for e in range(2)]
# mode 1: theta, rho and pi of the final state; lane i plane e goes to 64*(2*i+e)(%rdx)
g = G(DP)
for i in range(25):
    for e, v in enumerate(rot(g, th(g, SRC(i % 5, i // 5)), RHO[SRC(i % 5, i // 5)])):
        g.st(v, '%d(%%rdx)' % (64 * (2 * i + e)))
epiL = g.emit({})[0]
g = G(DP)
t = []
# mode 2: for l = 0..3, theta of the lane that pi moves to (l, 0), permuted by the index at 64+64*l(%r9)
# and multiplied by the factor at 320+64*l(%r9); plane e of the sum of the four goes to 64*e(%rdx)
for l in range(4):
    ix = g.ld('%d(%%r9)' % (64 + 64 * l))
    cb = g.ld('%d(%%r9)' % (320 + 64 * l))
    t.append([g.mul(g.op('perm', v, ix), cb) for v in th(g, SRC(l, 0))])
for e in range(2):
    g.st(g.x(*[t[l][e] for l in range(4)]), '%d(%%rdx)' % (64 * e))
# mode 0 stores D (zmm21..30) to %rsi and returns the final state's pointer in %rax
epiE = (
    ['mov 40(%rsp),%rdx', 'cmpl $1,32(%rsp)', 'je 3f', 'ja 4f']
    + ['vmovdqa64 %%zmm%d,%d(%%rsi)' % (21 + i, 64 * i) for i in range(10)]
    + ['mov %rdi,%rax', 'ret', '3:']
    + epiL
    + ['ret', '4:']
    + g.emit({})[0]
)
# the prefetch pointer moves by 16*PFE bytes, the PFE/4 lines each of the four streams covers in a round
nxe = ['add $%d,%%r11' % (16 * PFE)] + nxt
# stack arguments: 8(rsp) prefetch pointer, 16(rsp) prefetch stride, 24(rsp) second state buffer (asmE0).
# asmE0 does a round with lin=0, then the second buffer becomes the output and it continues at the loop
# (label 1) or the exits (label 2) of asmE1; its ret is dropped.
O += fn(
    'asmE0',
    ['vmovdqa64 (%r9),%zmm31', 'mov 8(%rsp),%r11', 'mov 16(%rsp),%r10', 'lea (%r10,%r10,2),%rax']
    + roundE(0)
    + ['mov 24(%rsp),%rdi']
    + nxe
    + ['jnz 1f', 'jmp 2f'],
)[:-1]
# asmE1 computes D of the input, then loops over rounds with lin=1, then exits by mode
O += fn(
    'asmE1',
    ['vmovdqa64 (%r9),%zmm31', 'mov 8(%rsp),%r11', 'mov 16(%rsp),%r10', 'lea (%r10,%r10,2),%rax']
    + proE()
    + ['.p2align 5', '1:']
    + roundE(1)
    + nxe
    + ['jnz 1b', '2:']
    + epiE,
)


# column parities of four planes; D kept at r10
def parD(g, r):
    """Emits D of a state with four planes a lane, at r; plane e of lane x+5y is at 64*(4*(x+5y)+e)(r).

    Plane e of D[x] = C[x+1] rotated by one (index at 64(%r8)) + C[x-1] is stored at 64*(4*x+e)(%r10).
    """
    ix = g.ld('64(%r8)')
    for e in range(4):
        C = [g.x(*[M('%d(%s)' % (64 * (4 * (x + 5 * y) + e), r)) for y in range(5)]) for x in range(5)]
        for x in range(5):
            g.st(g.x(g.op('perm', C[(x + 1) % 5], ix), C[(x + 4) % 5]), '%d(%%r10)' % (64 * (4 * x + e)))


g = G({'sg': 31, 'ka': 30})
parD(g, '%rdi')
proD = g.emit({}, ['sg', 'ka'])[0]
exec(open('emit_field_kernels.py').read())
O.append('.section .note.GNU-stack,"",@progbits')
# Marks the object as fit for indirect branch tracking and shadow stacks.
O += ['.section .note.gnu.property,"a"', '.p2align 3', '.long 4,16,5', '.asciz "GNU"', '.long 0xc0000002,4,3,0']
open('kernels.S', 'w').write('\n'.join(O) + '\n')
