# BLAKE3 compressions for a Cortex-M4 with FPU. python3 blake3_fpu.py writes blake3_fpu.s, which can replace
# blake3.s. The file is written next to this script and holds b3_compress and b3_short, which is the same
# compression with a zero high counter word.
# Rows a, b and d of the state stay in r0-r11. Row c and the message live in FPU registers (s0 upward, not saved),
# and pass through r12 and lr. With fpu=False, Kernel keeps those words on the stack instead.
# Kernel also makes compressions for one shape of input. It drops the message words that are zero, the steps that
# the output does not need, and the first steps that do not depend on what varies between calls. Those go to a C
# function NAME_pre, which fills the words that the kernel starts from.
#
# Method: the seven rounds are unrolled into 14 half rounds of four G functions. Each G splits into part P (rows a,
# b, d and the message words) and part Q (from the first step on row c). A least-cost search orders the parts, lets P
# parts of the next half round start early, and chooses when row c words move into and out of r12 and lr. Rotations
# are folded by deferring the rotation after an eor and applying it through the shifted operand of the word's next
# use.
import heapq, os, re

# The message permutation between rounds, and the first four IV words (the start of row c).
PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A]
# Fixed registers of state words: rows a and b (0-7) in r0-r7, row d (12-15) in r8-r11.
REG = {**{i: 'r%d' % i for i in range(8)}, **{12 + i: 'r%d' % (8 + i) for i in range(4)}}
# The two registers that row c words and message words pass through.
TWO = ('r12', 'lr')


def steps():
    """14 half rounds of four G functions. A step is (op, target, source, rotation); source ('m', j) is a message word.

    State words are numbered 0-15: row a is 0-3, row b 4-7, row c 8-11, row d 12-15. Each half round lists the four
    column G functions (even half rounds) or the four diagonal ones (odd half rounds). A G is a dict: 'c', its row c
    word; 'abd', its words of rows a, b and d; 'ops', its ten steps. Op '+' adds the source to the target; op '^'
    xors the source into the target and rotates the target right by the rotation.
    """
    order = list(range(16))
    H = []
    for rnd in range(7):
        for diag in range(2):
            H.append([])
            for i in range(4):
                a, b, c, d = i, 4 + (i + diag) % 4, 8 + (i + 2 * diag) % 4, 12 + (i + 3 * diag) % 4
                x, y = ('m', order[8 * diag + 2 * i]), ('m', order[8 * diag + 2 * i + 1])
                H[-1].append(
                    dict(
                        c=c,
                        abd={a, b, d},
                        ops=[
                            ('+', a, x, 0),
                            ('+', a, b, 0),
                            ('^', d, a, 16),
                            ('+', a, y, 0),
                            ('+', c, d, 0),
                            ('^', b, c, 12),
                            ('+', a, b, 0),
                            ('^', d, a, 8),
                            ('+', c, d, 0),
                            ('^', b, c, 7),
                        ],
                    )
                )
        order = [order[p] for p in PERM]
    return H


def reduce(zero, vary, vary_state, live):
    """Splits the steps into those for NAME_pre and those for the kernel. In a G, part P comes before row c is touched
    and part Q after.

    zero: message words that are zero; their additions are dropped. vary: message words that change between calls.
    vary_state: state words that change between calls. live: state words that the output reads.
    Returns (pre, H). pre lists the steps for NAME_pre in order. H is the list of steps(), where each G also gets
    'run' (its steps left to the kernel, as (place in the G, step)), and 'P' and 'Q': those of them that the output
    needs, steps 0-3 and steps 4-9.
    """
    H = steps()
    # The state words whose value NAME_pre can still compute.
    known = set(range(16)) - set(vary_state)
    pre = []
    for G in (g for h in H for g in h):
        ops = [(n, o) for n, o in enumerate(G['ops']) if o[2] not in [('m', z) for z in zero]]
        run = []
        # A step can go to NAME_pre when its target is known and its source is known or a message word that does not
        # vary.
        fixed = lambda o: o[1] in known and (o[2] in known or (isinstance(o[2], tuple) and o[2][1] not in vary))
        ops[:2] = sorted(ops[:2], key=lambda t: (t[0] > 1, not fixed(t[1])))  # the first two additions commute
        for n, o in ops:
            if fixed(o):
                pre.append(o)
            else:
                # The target now varies, and the source must keep the value the kernel reads here,
                # so later steps on either word stay in the kernel.
                known -= {o[1], o[2]}
                run.append((n, o))
        G['run'] = run
    # Backwards from the output: keep a step if its target is still needed; then its source is needed too.
    live = set(live)
    for G in reversed([g for h in H for g in h]):
        keep = []
        for n, o in reversed(G['run']):
            if o[1] in live:
                keep.append((n, o))
                live.add(o[2])
        keep.reverse()
        G['P'] = [o for n, o in keep if n < 4]
        G['Q'] = [o for n, o in keep if n >= 4]
    return pre, H


def schedule(H, imm, start, fpu):
    """The cheapest order of parts, counting the words that pass through r12 and lr. A held word is (c, changed).
    A move from the FPU takes one cycle, and a load or store two, or one right after another.

    H: the half rounds from reduce. imm: message words added as immediates, which need no register.
    start: the choices of what r12 and lr hold at the start. fpu: whether the slots are FPU registers or stack words.
    A search state is (h, cur, nxt, hold, after): h is the half round; cur says how far each of its G is (0 nothing,
    1 P done, 2 P and Q done); nxt is the same for the next half round, whose P parts may run early; hold says what
    r12 and lr hold (None or (c, changed)); after says whether the instruction before was a load or store on the
    stack. Returns the moves in order: ('start', hold), then ('P', h, i), ('Q', h, i), ('load', j, c) and ('drop', j),
    where j is 0 for r12 and 1 for lr.
    """
    # The message words of a P part that need r12 or lr.
    words = lambda G: sum(isinstance(o[2], tuple) and o[2][1] not in imm for o in G['P'])
    # Dijkstra's search; a heap entry is (cost, tie-break counter, state, moves so far).
    heap = [(0, n, (0, (0,) * 4, (0,) * 4, h, 0), [('start', h)]) for n, h in enumerate(start)]
    seen = set()
    n = len(heap)
    while heap:
        cost, _, st, path = heapq.heappop(heap)
        if st in seen:
            continue
        seen.add(st)
        h, cur, nxt, hold, after = st
        # Each move is (its cost, the new state, the entry for the path or None).
        moves = []
        if h == 14:
            return path
        if cur == (2,) * 4:
            # The half round is done: the next one becomes current, with the P parts already done in it.
            moves.append((0, (h + 1, nxt, (0,) * 4, hold, after), None))
        put = lambda t, i, x: t[:i] + (x,) + t[i + 1 :]
        free = hold.count(None)
        # The cost of one load or store of a slot.
        one = 1 if fpu or after else 2
        # The cost of loading a P part's message words from the stack (nothing with the FPU).
        P = lambda G: 0 if fpu else [0, one, one + 3 - free][words(G)]
        for i, G in enumerate(H[h]):
            # P needs a free one of r12 and lr if it has message words.
            if cur[i] == 0 and (free or not words(G)):
                moves.append((P(G), (h, put(cur, i, 1), nxt, hold, after and not G['P']), ('P', h, i)))
            # An empty Q is done at once.
            if cur[i] == 1 and not G['Q']:
                moves.append((0, (h, put(cur, i, 2), nxt, hold, after), None))
            # Q runs when its row c word is in r12 or lr, and leaves that word changed.
            at = [j for j in (0, 1) if hold[j] and hold[j][0] == G['c']]
            if cur[i] == 1 and G['Q'] and at:
                moves.append((0, (h, put(cur, i, 2), nxt, put(hold, at[0], (G['c'], 1)), 0), ('Q', h, i)))
            # Otherwise the row c word may be loaded into a free one of them.
            if cur[i] < 2 and G['Q'] and not at:
                moves += [
                    (one, (h, cur, nxt, put(hold, j, (G['c'], 0)), not fpu), ('load', j, G['c']))
                    for j in (0, 1)
                    if not hold[j]
                ]
        # A P part of the next half round may run once every G of this one that shares a word of rows a, b, d is done.
        for i, G in enumerate(H[h + 1] if h < 13 else []):
            if (
                not nxt[i]
                and (free or not words(G))
                and all(cur[j] == 2 for j, F in enumerate(H[h]) if F['abd'] & G['abd'])
            ):
                moves.append((P(G), (h, cur, put(nxt, i, 1), hold, after and not G['P']), ('P', h + 1, i)))
        # Freeing r12 or lr stores its word first if it changed.
        moves += [
            (one * hold[j][1], (h, cur, nxt, put(hold, j, None), not fpu and (after or hold[j][1])), ('drop', j))
            for j in (0, 1)
            if hold[j]
        ]
        for extra, state, move in moves:
            if state not in seen:
                n += 1
                heapq.heappush(heap, (cost + extra, n, state, path + [move] if move else path))


class Kernel:
    """A BLAKE3 compression in Thumb-2, with the C of its NAME_pre. The methods name the instance k.

    Slots (s0 upward, or stack words with fpu=False) hold in order: the row c words that r12 and lr hold at the
    start (k.first), the other row c words, the fixed message words (k.fixed), then the message words that vary.
    k.s maps a word (a state index, or ('m', j) for message word j) to its slot. k.hold says what r12 and lr hold:
    None or (row c word, changed since its slot was written). k.rot maps a word of rows b and d to the right
    rotation still owed by its register. k.body is the code of the rounds; k.out collects code around it.
    """

    def __init__(k, name, zero=(), vary=range(16), vary_state=(), imm={}, outs=range(8), pre=True, like=None, fpu=True):
        """Builds the code of the rounds into k.body.

        name: the function is b3_NAME. zero: message words that are always zero. vary: message words that change
        between calls. vary_state: state words that change between calls. imm: message words given as
        {index: value}, added as immediates. outs: the output words (0-15) needed. pre: with False there is no
        NAME_pre and every state word varies. like: a kernel whose NAME_pre this one shares. fpu: slots in FPU
        registers, or on the stack.
        """
        k.name, k.imm, k.out, k.fpu = name, imm, [], fpu
        # Output word i < 8 reads state words i and i + 8; output word i >= 8 reads state word i.
        live = {i % 8 for i in outs if i < 8} | {i % 8 + 8 for i in outs}
        k.pre, H = reduce(zero, vary, vary_state if pre else range(16), live)
        # With NAME_pre, r12 and lr may start with one or two row c words, loaded by the ldm of start() and so not in
        # their slots (changed); the search picks the best choice.
        start = (
            [((x, 1), (y, 1)) for x in range(8, 12) for y in range(8, 12) if x != y]
            + [((x, 1), None) for x in range(8, 12)]
            if pre
            else [(None, None)]
        )
        if like:
            start = [
                tuple((c, 1) for c in like.first) + (None,) * (2 - len(like.first))
            ]  # shares NAME_pre with another kernel
        path = schedule(H, imm, start, fpu)
        # Without NAME_pre and FPU, row c words that still hold the IV are built with movw and movt when loaded.
        new = set() if pre or fpu else set(range(8, 12))
        k.hold = list(path[0][1])
        k.first = [x[0] for x in k.hold if x]
        rest = [c for c in range(8, 12) if c not in k.first]
        # Message words that are neither zero, varying nor immediates: NAME_pre passes them in slots.
        k.fixed = [j for j in range(16) if j not in zero and j not in vary and j not in imm]
        order = k.first + rest + [('m', j) for j in k.fixed] + [('m', j) for j in vary if j not in zero]
        k.s = {v: n for n, v in enumerate(order)}
        # free: the first unused slot. fp: the slots that NAME_pre fills (row c words not held, fixed message words).
        # words: how many words NAME_pre writes: those slots, r0-r11, and the words for r12 and lr.
        k.free = len(order)
        k.fp = order[len(k.first) : 4 + len(k.fixed)]
        k.rot = {}
        k.words = len(k.fp) + 12 + len(k.first)
        for move in path[1:]:
            if move[0] == 'load':
                t, c = TWO[move[1]], move[2]
                k.hold[move[1]] = (c, 0)
                k.e(
                    'movw %s,#%d;movt %s,#%d' % (t, IV[c - 8] & 65535, t, IV[c - 8] >> 16)
                    if c in new
                    else 'vmov %s,s%d' % (t, k.s[c])
                )
            elif move[0] == 'drop':
                k.drop(move[1])
            else:
                ops = H[move[1]][move[2]][move[0]]
                free = [t for t, x in zip(TWO, k.hold) if not x]
                # The part's message words go into the free ones of r12 and lr before its steps.
                k.ready = {}
                for t, y in zip(free, [o[2] for o in ops if isinstance(o[2], tuple) and o[2][1] not in imm]):
                    k.e('vmov %s,s%d' % (t, k.s[y]))
                    k.ready[y] = t
                for o in ops:
                    k.op(*o)
                if move[0] == 'Q':
                    new.discard(H[move[1]][move[2]]['c'])
                if move[0] == 'Q':
                    k.hold = [(x[0], 1) if x and x[0] == H[move[1]][move[2]]['c'] else x for x in k.hold]
        k.body, k.out = k.out, []

    def e(k, s):
        """Emits the instructions in s, separated by ';'."""
        k.out += s.split(';')

    def drop(k, j):
        """Frees r12 (j = 0) or lr (j = 1), moving its word back to its slot first if it changed."""
        if k.hold[j] and k.hold[j][1]:
            k.e('vmov s%d,%s' % (k.s[k.hold[j][0]], TWO[j]))
        k.hold[j] = None

    def r(k, v):
        """The register of state word v: from REG for rows a, b and d, r12 or lr for a held row c word."""
        return REG.get(v) or TWO[[x and x[0] for x in k.hold].index(v)]

    def sh(k, v, less=0):
        """Word v as an operand: its register, with the rotation it owes, less `less`, as ',ror #n'."""
        n = (k.rot.get(v, 0) - less) % 32
        return k.r(v) + (',ror #%d' % n if n else '')

    def op(k, f, x, y, n):
        """Emits the step (f, x, y, n): x += y for f '+', else x = ror(x ^ y, n).

        A message word y is added as an immediate, from the register it was moved to for the part, or through the
        free one of r12 and lr. For '^', the eor applies the rotation x owes, and x then owes n.
        """
        if isinstance(y, tuple):
            if y[1] in k.imm:
                k.e('add %s,#%d' % (k.r(x), k.imm[y[1]]))
            elif y in k.ready:
                k.e('add %s,%s' % (k.r(x), k.ready[y]))
            else:
                t = TWO[k.hold.index(None)]
                k.e('vmov %s,s%d;add %s,%s' % (t, k.s[y], k.r(x), t))
        elif f == '+':
            k.e('add %s,%s,%s' % (k.r(x), k.r(x), k.sh(y)))
        else:
            k.e('eor %s,%s,%s' % (k.r(x), k.r(y), k.sh(x)))
            k.rot[x] = n

    def m(k, a, b=None):
        """The slot of message word a as 's<n>'; with b, the list '{s<n>-s<n>}' of message words a to b."""
        return 's%d' % k.s['m', a] if b is None else '{s%d-s%d}' % (k.s['m', a], k.s['m', b])

    def start(k, p):
        """Loads the first words of the block at register p into their slots, and returns the ldm of the rest into
        r0-r11 and, for held words, r12 and lr.

        The block is what NAME_pre writes: the slots of k.fp, then r0-r11, then the held row c words.
        """
        k.bulk(p + '!', k.s[k.fp[0]], len(k.fp))
        return 'ldm %s,{r0-r11%s}' % (p, ''.join(',' + t for t in TWO[: len(k.first)]))

    def bulk(k, p, first, n, lo=4, hi=11, base='lr'):
        """n words from memory at p into slots. Without the FPU they pass through registers lo to hi.

        first: the first slot. Without the FPU, base is set to that slot on the stack and advances with each stm; the
        last ldm uses p as given, the earlier ones write it back.
        """
        if k.fpu:
            return k.e('vldm %s,{s%d-s%d}' % (p, first, first + n - 1))
        k.e('add %s,sp,#%d' % (base, 4 * first))
        for i in range(0, n, hi - lo + 1):
            regs = '{r%d-r%d}' % (lo, lo + min(hi - lo, n - i - 1))
            k.e('ldm %s,%s;stm %s!,%s' % (p if i + hi - lo + 1 >= n else p.rstrip('!') + '!', regs, base, regs))

    def low(k, n, keep=False):
        """Output words 0 to n-1 into r0 upward. keep: row c is left in the FPU.

        Output word i is state word i xor state word i + 8. r12 is used as scratch.
        """
        held = [x[0] for x in k.hold if x]
        # Row a with the row c words held in r12 or lr.
        for c in held:
            if c - 8 < n:
                k.e('eor r%d,%s' % (c - 8, k.r(c)))
        for j in (0, 1):
            if keep:
                k.drop(j)
        # Row a with the other row c words, through r12.
        for c in range(8, 8 + min(n, 4)):
            if c not in held:
                k.e('vmov r12,s%d;eor r%d,r12' % (k.s[c], c - 8))
        # Rows b and d: xor in row d rotated by the difference of the owed rotations, then rotate by row b's.
        for i in range(4, n):
            k.e('eor r%d,r%d,%s;ror r%d,r%d,#%d' % (i, i, k.sh(i + 8, k.rot[i]), i, i, k.rot[i]))

    def text(k, slots=24):
        """The assembly of the function b3_NAME, from k.out.

        Without the FPU, slots is the number of stack words kept for the slots, just below the saved registers: moves
        between s registers and core registers become ldr, str, ldrd and strd at [sp,#4*slot]; push is followed by
        sub sp and pop is preceded by add sp; '[sp]' becomes [sp,#4*slots]. A label 'N:' at the start of a line stays.
        """
        if not k.fpu:  # slots on the stack, below the saved registers
            sub = [
                (r'vmov (r\d+|lr),(r\d+|lr),s(\d+),s\d+', 'ldrd %s,%s,[sp,#%d]'),
                (r'vmov s(\d+),s\d+,(r\d+|lr),(r\d+|lr)', 'strd %s,%s,[sp,#%d]'),
                (r'vmov (r\d+|lr),s(\d+)', 'ldr %s,[sp,#%d]'),
                (r'vmov s(\d+),(r\d+|lr)', 'str %s,[sp,#%d]'),
            ]

            def plain(l):
                """The line l of code with its slot moves rewritten as stack accesses."""
                l = l.replace('[sp]', '[sp,#%d]' % (4 * slots))
                tag = l[:2] if l[1:2] == ':' else ''
                for pattern, form in sub:
                    match = re.fullmatch(pattern, l[len(tag) :])
                    if match:
                        # The register names in order, then the slot as a byte offset.
                        return tag + form % (
                            *[x for x in match.groups() if not x.isdigit()],
                            4 * int([x for x in match.groups() if x.isdigit()][0]),
                        )
                return (
                    l + '\nsub sp,#%d' % (4 * slots)
                    if l.startswith('push')
                    else tag + 'add sp,#%d\n' % (4 * slots) + l[len(tag) :] if l[len(tag) :].startswith('pop') else l
                )

            k.out = [plain(l) for l in k.out]
        sym = 'b3_' + k.name
        return (
            '.section .text.%s,"ax"\n'
            '.global %s\n'
            '.type %s,%%function\n'
            '.thumb_func\n'
            '%s:\n'
            '%s\n'
            '.size %s,.-%s\n'
        ) % (sym, sym, sym, sym, '\n'.join(k.out), sym, sym)

    def header(k, tail='', counter=('0', '0')):
        """C for the kernel: NAME_WORDS and NAME_pre(o, cv, m, len, flags).

        NAME_pre sets v0-v15 to the chaining value cv, the IV words, the counter, len and flags, does the steps of
        k.pre, and writes to o the words the kernel starts from: the slots of k.fp, r0-r11 (state words 0-7 and
        12-15), then the row c words for r12 and lr. counter: two C expressions for state words 12 and 13.
        tail: more C at the end of NAME_pre; with it, NAME_WORDS counts 8 more words.
        """
        w = lambda v: 'm[%d]' % v[1] if isinstance(v, tuple) else 'v%d' % v
        code = (
            'static inline void %s_pre(u32 *o, const u32 *cv, const u32 *m, u32 len, u32 flags) {\n' '  u32 '
        ) % k.name
        code += (
            ', '.join(
                'v%d = %s' % (i, x)
                for i, x in enumerate(
                    ['cv[%d]' % i for i in range(8)] + [hex(x) for x in IV] + [*counter, 'len', 'flags']
                )
            )
            + ';\n'
        )
        for f, x, y, n in k.pre:
            code += (
                '  v%d += %s;\n' % (x, k.imm.get(y[1], w(y)) if isinstance(y, tuple) else w(y))
                if f == '+'
                else '  v%d ^= v%d; v%d = v%d >> %d | v%d << %d;\n' % (x, y, x, x, n, x, 32 - n)
            )
        code += '  ' + ' '.join('o[%d] = %s;' % (i, w(v)) for i, v in enumerate(k.fp + list(REG) + k.first))
        return '#define %s_WORDS %d\n' % (k.name.upper(), k.words + 8 * bool(tail)) + code + tail + '\n}\n'


HEAD = '.syntax unified\n.thumb\n.fpu fpv4-sp-d16\n'


def general(name, hi, lf):
    """The function b3_NAME compresses any block without NAME_pre.

    On entry r0 points at the output, r1 at the chaining value (8 words) and r2 at the block (16 words), and r3 holds
    the low counter word. hi is the instruction that sets r9 (state word 13, the high counter word). lf is the offset
    from sp, after the push of 11 registers, of a word with the block length in byte 0 and the flags in byte 1; when
    its bit 31 is set all 16 output words are written, else the first 8. The message is in s4-s19, row c in s0-s3.
    """
    kernel = Kernel(name, pre=False)
    x = kernel.s['m', 0]
    done = 'add sp,#8;pop {r4-r11,pc};'
    # Message into its slots, IV into s0-s3 (row c), counter, length and flags into r8-r11, chaining value into r0-r7.
    kernel.e(
        (
            'push {r0,r1,r4-r11,lr};'
            'vldm r2,%s;'
            'adr r12,3f;vldm r12,{s0-s3};'
            'mov r8,r3;%s;'
            'ldr r11,[sp,#%d];uxtb r10,r11;ubfx r11,r11,#8,#8;'
            'ldm r1,{r0-r7}'
        )
        % (kernel.m(0, 15), hi, lf)
    )
    kernel.out += kernel.body
    # Output words 0-7 into r0-r7; row c goes back to its slots.
    kernel.low(8, keep=True)
    # With bit 31 clear, store 8 words at the saved r0 and return; else continue at 1 with lr = the saved r1.
    kernel.e('ldr r12,[sp];ldr lr,[sp,#%d];cmp lr,#0;bmi 1f;stm r12,{r0-r7};' % lf + done + '1:ldr lr,[sp,#4]')
    # Output words 0-7 wait in the slots of message words 0-7.
    for i in range(0, 8, 2):
        kernel.e('vmov s%d,s%d,r%d,r%d' % (x + i, x + i + 1, i, i + 1))
    kernel.e('ldm lr,{r0-r7}')
    # Output words 8-15 into r0-r7: r4+i = cv[4+i] xor state word 12+i, r_i = cv[i] xor state word 8+i (via r8+i).
    for i in range(4):
        kernel.e(
            'eor r%d,r%d,%s;vmov r%d,s%d;eor r%d,r%d'
            % (4 + i, 4 + i, kernel.sh(12 + i), 8 + i, kernel.s[8 + i], i, 8 + i)
        )
    # Store all 16 words and return; the IV table follows at label 3.
    kernel.e('vstm r12!,%s;stm r12,{r0-r7};' % kernel.m(0, 7) + done + '.align 2;3:.word ' + ','.join(map(hex, IV)))
    return kernel.text()


if __name__ == '__main__':
    # b3_compress takes the high counter word as its fifth argument and the length-and-flags word as its sixth;
    # b3_short has a zero high counter word and takes the length-and-flags word as its fifth.
    open(os.path.dirname(os.path.abspath(__file__)) + '/blake3_fpu.s', 'w').write(
        '@ Written by blake3_fpu.py.\n'
        + HEAD
        + general('compress', 'ldr r9,[sp,#44]', 48)
        + general('short', 'mov r9,#0', 44)
    )
