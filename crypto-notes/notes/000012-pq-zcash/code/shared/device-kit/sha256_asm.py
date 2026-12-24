# Writes sha256.s and sha256_pre.h: the SHA-256 compression for Cortex-M4, and chains of the short hash F of
# SLH-DSA-SHA2 (FIPS 205). Run as 'python3 sha256_asm.py'. It takes no arguments and writes both files into the
# current directory.
#
# A block is 16 big-endian words. The schedule is computed first, onto the stack. UMAAL with a factor of 1 (lr
# holds 1) adds two words in one instruction. A search of 400 seeded random tries picks which schedule values stay
# in registers and keeps the try whose estimated cost is lowest, so every run gives the same output. Literal pools
# supply the round constants, and K[t] + W[t] where W[t] is a known number.
#
# In F the first five words are fixed along a chain, so the caller prepares six rounds (the sixth with word 5 taken
# as 0) and the fixed parts of the schedule (sha256_pre.h).
import copy, random, re

M = 2**32 - 1
ror = lambda x, n: (x >> n | x << 32 - n) & M  # rotate a 32-bit word right by n

# The first 64 primes.
P = [p for p in range(2, 312) if all(p % q for q in range(2, p))]


def root(p, k):
    """The low 32 bits of floor(2^32 * p^(1/k)), that is the first 32 bits of the fraction of the k-th root of p."""
    lo, hi = 0, 1 << 40
    # Binary search for the largest m with m^k <= p * 2^(32k).
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if mid**k <= p << 32 * k else (lo, mid)
    return lo & M


# Round constants (fractions of cube roots of the primes) and the schedule's small sigma functions.
K = [root(p, 3) for p in P]
S0 = lambda x: ror(x, 7) ^ ror(x, 18) ^ x >> 3
S1 = lambda x: ror(x, 17) ^ ror(x, 19) ^ x >> 10

# lr holds the constant 1, the factor of UMAAL; r12 is scratch.
ONE, TMP = 'lr', 'r12'
# d = ror(x, a) ^ ror(x, b) ^ (x >> c) in three instructions.
sig = lambda d, x, a, b, c: [f'ror {d},{x},#{a}', f'eor {d},{d},{x},ror #{b}', f'eor {d},{d},{x},lsr #{c}']


class Gen:
    """One function's assembly, with its lines in o and its literals in lit (value -> number)."""

    def __init__(s, name):
        s.name, s.o, s.lit = name, [], {}

    def lda(s, r, v):
        """Emits a load of the literal v into register r, as 'ldr.w r,@n'; text() replaces @n with a pool label."""
        s.lit.setdefault(v, len(s.lit))
        s.o.append(f'ldr.w {r},@{s.lit[v]}')

    def text(s):
        """The function as assembly text (section, literal pool a, entry, body, literal pool b, size).

        Literals sit before the entry or after the exit, whichever is in reach. Lines before line 900 use pool a,
        the rest pool b. Each pool holds only the literals used from its side."""
        side = lambda i: 'a' if i < 900 else 'b'
        used = {}
        lines = []
        for i, line in enumerate(s.o):
            if '@' in line:
                line, n = line.split('@')
                used[side(i), int(n)] = 1
                line += f'.L{s.name}{side(i)}{n}'
            lines.append(line)
        pool = lambda d: ''.join(f'.L{s.name}{d}{n}: .word {v:#x}\n' for v, n in s.lit.items() if (d, n) in used)
        n = s.name
        return (
            (f'.section .text.{n},"ax"\n.align 2\n' f'{pool("a")}.global {n}\n.type {n},%function\n.thumb_func\n{n}:\n')
            + '\n'.join(lines)
            + f'\n.align 2\n{pool("b")}.size {n},.-{n}\n'
        )


def classify(kind):
    """Sorts the 64 schedule words into varying, fixed and known.

    kind[i] for i < 16 is 'v' (varies), a C expression (fixed by the caller) or a number. Returns W, the same for
    64 words, and C, each step's fixed part: C[t] is the sum of the fixed and known terms of
    W[t] = s1(W[t-2]) + W[t-7] + s0(W[t-15]) + W[t-16], as a C expression, or a number if all of them are known.
    A step with no varying term is W[t] = that number, or the name 'wT' for its expression."""
    W = list(kind)
    C = {}
    for t in range(16, 64):
        const, exprs, varies = 0, [], False
        for sigma, sigma_name, i in ((S1, 's1', t - 2), (None, '', t - 7), (S0, 's0', t - 15), (None, '', t - 16)):
            if W[i] == 'v':
                varies = True
            elif isinstance(W[i], int):
                const = (const + (sigma(W[i]) if sigma else W[i])) & M
            else:
                exprs.append(f'{sigma_name}({W[i]})' if sigma else W[i])
        part = '+'.join(exprs + [f'{const:#x}u'] * (const > 0)) if exprs else const
        if varies:
            W.append('v')
            C[t] = part
        else:
            W.append(part if not exprs else f'w{t}')
            C[t] = part
    return W, C


def schedule(g, *a):
    """Appends to g the message schedule from attempt(g, rnd, *a), the cheapest of many choices of what stays in
    registers.

    Each of 400 seeds is one try; a try that runs out of registers or reaches a value it cannot reload fails and is
    skipped. The cost is one per line plus one per run of consecutive loads and stores, which favours batches."""
    best = None
    for seed in range(400):
        trial = Gen(g.name)
        trial.lit = dict(g.lit)
        try:
            attempt(trial, random.Random(seed), *copy.deepcopy(a))
        except (IndexError, AssertionError):
            continue
        mem = [line[:3] in ('ldr', 'str') for line in trial.o]
        cost = len(mem) + sum(x and not y for x, y in zip(mem, [0] + mem))
        if not best or cost < best[0]:
            best = cost, trial
    g.o += best[1].o
    g.lit = best[1].lit


def attempt(g, rnd, W, C, loc, reg, free, ptr, last):
    """Emits the varying schedule words W[16..63] into their stack slots sp + 4t, with one random register policy.

    Values are schedule words t (slot sp + 4t) and fixed parts ('c', t) of step t.
    loc: where a value is loaded from, an operand string or a number (a literal).
    reg: values in registers (value -> register), stored or not (dirty marks the unstored ones). free: free registers.
    ptr: the register that loc's operands go through; it is freed when none of them remain.
    Loads and stores go in batches. last: a load for the final batch, before the last stores.
    rnd picks how far ahead a loaded word is kept."""
    steps = [t for t in range(16, 64) if W[t] == 'v']
    # The values a step adds: the varying words among W[t-16], W[t-15], W[t-7], W[t-2], and its fixed part.
    need = {t: [i for i in (t - 16, t - 15, t - 7, t - 2) if W[i] == 'v'] + [('c', t)] * (C[t] != 0) for t in steps}
    dirty = set(reg)
    # The first step from t on that needs v, or 99.
    next_use = lambda v, t: min([u for u in steps if u >= t and v in need[u]] or [99])

    def load(v, r):
        """Loads value v into register r: a literal, its operand in loc, or its stack slot."""
        if v in loc and not isinstance(loc[v], str):
            g.lda(r, loc.pop(v))
        else:
            assert v in loc or isinstance(v, int)
            g.o.append(f'ldr {r},' + (loc.pop(v) if v in loc else f'[sp,#{4*v}]'))

    def flush():
        """Stores every dirty word to its stack slot."""
        for v in sorted(dirty):
            g.o.append(f'str {reg[v]},[sp,#{4*v}]')
        dirty.clear()

    for t in steps:
        # The sum accumulates in the register of W[t-16], else of the fixed part, else in a free register.
        acc0 = t - 16 if W[t - 16] == 'v' else ('c', t) if C[t] != 0 else None
        if any(v not in reg for v in need[t]) or acc0 in dirty or (acc0 is None and not free):
            # A batch: store all dirty words, free registers, then load for this step and up to six more.
            flush()
            far = rnd.choice((2, 3, 3, 4, 5, 6))
            # Drop values not needed within six steps (fixed parts, and words from t-7 on above 15) or within far
            # steps (other words).
            for v in list(reg):
                if next_use(v, t) > t + (6 if isinstance(v, tuple) or v >= t - 7 and v > 15 else far):
                    free.append(reg.pop(v))
            # If still short of registers for this step, drop the values needed last.
            while len(free) < sum(v not in reg for v in need[t]) + (acc0 is None):
                free.append(reg.pop(max(reg, key=lambda v: next_use(v, t))))
            for u in steps[steps.index(t) :]:
                # Words computed from step t on are not loaded.
                miss = [v for v in need[u] if v not in reg and (not isinstance(v, int) or v < t)]
                if len(miss) + (acc0 is None) > len(free) or u > t + 6:
                    break
                for v in miss:
                    reg[v] = free.pop()
                    # An input word read through loc must also reach its stack slot for the rounds.
                    fresh = isinstance(v, int) and v in loc
                    load(v, reg[v])
                    if fresh:
                        dirty.add(v)
            if ptr and not any(ptr in x for x in loc.values() if isinstance(x, str)):
                free.append(ptr)
                ptr = None
            if acc0 in dirty:
                flush()
        acc = reg.pop(acc0) if acc0 is not None else None
        # Terms added without a sigma: W[t-7] and the fixed part.
        plain = [reg[v] for v in (t - 7, ('c', t)) if v in need[t] and v in reg]
        # s0(W[t-15]) and s1(W[t-2]): into acc if it is still empty, else into r12, added together with a plain term
        # by one UMAAL (acc + r12 + term * 1).
        for i, r in ((t - 15, (7, 18, 3)), (t - 2, (17, 19, 10))):
            if W[i] != 'v':
                continue
            if acc is None:
                acc = free.pop()
                g.o += sig(acc, reg[i], *r)
                continue
            g.o += sig(TMP, reg[i], *r)
            g.o.append(f'umaal {acc},{TMP},{plain.pop()},{ONE}' if plain else f'add {acc},{acc},{TMP}')
        for r in plain:
            g.o.append(f'add {acc},{acc},{r}')
        # Free the registers of stored values that no later step needs.
        for v in list(reg):
            if next_use(v, t + 1) == 99 and v not in dirty:
                free.append(reg.pop(v))
        reg[t] = acc
        dirty.add(t)
    g.o.append(last)
    flush()


def rounds(g, W, r0, st, x, tmp, cut, late=None):
    """Emits rounds r0 to 63.

    st: registers of a..h, x holds b^c. tmp: four spare registers; every second round loads the round constants
    of two rounds into them: K[t] + W[t] as one literal where W[t] is a number, else K[t] as a literal and W[t]
    from sp + 4t. cut: only a..d are wanted, so the last round skips d += h. late: an operand loaded at round 62
    into the register that ends as e, which is free when cut.
    Returns the registers of a..h and five spare registers."""
    for t in range(r0, 64):
        if (t - r0) % 2 == 0:
            for u, (p, q) in zip(range(t, min(t + 2, 64)), (tmp[:2], tmp[2:])):
                if isinstance(W[u], int):
                    g.lda(p, (K[u] + W[u]) & M)
                else:
                    g.lda(p, K[u])
                    g.o.append(f'ldr {q},[sp,#{4*u}]')
            if late and t >= 62:
                g.o.append(f'ldr {st[65-t-1]},{late}')
        else:
            # The second pair of tmp holds this round's constants.
            tmp = tmp[2:] + tmp[:2]
        # k is the register of g.
        a, b, c, d, e, f, k, h = st
        p, q = tmp[:2]
        g.o += (
            [
                # h += K[t] + W[t]
                f'add {h},{h},{p}' if isinstance(W[t], int) else f'umaal {h},{p},{q},{ONE}',
                # h += Ch(e, f, g) as (e & f) + (g & ~e), which share no bits
                f'and {p},{e},{f}',
                f'bic {q},{k},{e}',
                f'umaal {h},{p},{q},{ONE}',
                # h += Sigma1(e) = ror(e ^ ror(e, 5) ^ ror(e, 19), 6)
                f'eor {p},{e},{e},ror #5',
                f'eor {p},{p},{e},ror #19',
                f'add {h},{h},{p},ror #6',
            ]
            # d += T1, the next e
            + [f'add {d},{d},{h}'] * (not cut or t < 63)
            + [
                # h += Sigma0(a) = ror(a ^ ror(a, 11) ^ ror(a, 20), 2)
                f'eor {p},{a},{a},ror #11',
                f'eor {p},{p},{a},ror #20',
                f'add {h},{h},{p},ror #2',
                # h += Maj(a, b, c) = ((a ^ b) & (b ^ c)) ^ b; q = a ^ b is the next round's b ^ c
                f'eor {q},{a},{b}',
                f'and {x},{x},{q}',
                f'eor {x},{x},{b}',
                f'add {h},{h},{x}',
            ]
        )
        # The old b ^ c register joins the spares; h becomes the new a.
        tmp = [p, x] + tmp[2:]
        x = q
        st = [h] + st[:7]
    return st, tmp + [x]


R = ['r%d' % i for i in range(12)]


def block():
    """Emits sha256_block(out, in, w): the compression of the state at in (8 words) with the block w (16 words),
    into out. out may be in. Returns the assembly text.

    Frame: sp + 4t holds schedule word t, sp + 256 out, sp + 260 in, then r4-r11 and lr.
    The schedule reads w through r2 and uses r0, r1, r3-r11, and r2 once all of w is loaded.
    The rounds keep a..h in r0-r7, b ^ c in r8, and constants and schedule words in r9-r11 and r12."""
    g = Gen('sha256_block')
    W, C = classify(['v'] * 16)
    g.o += ['push {r0,r1,r4-r11,lr}', 'sub sp,#256', f'mov {ONE},#1']
    schedule(
        g, W, C, {i: f'[r2,#{4*i}]' for i in range(16)}, {}, [r for r in R if r != 'r2'], 'r2', f'ldr {TMP},[sp,#260]'
    )
    # r12 = in, loaded by the schedule's last batch.
    g.o += [f'ldm {TMP},{{r0-r7}}', 'eor r8,r1,r2']
    st, tmp = rounds(g, W, 0, R[:8], 'r8', ['r9', 'r10', 'r11', TMP], False)
    # Add the input state, four words at a time: a spare register points to in, lr to out.
    g.o += [f'ldr {tmp[4]},[sp,#260]', f'ldr {ONE},[sp,#256]', 'add sp,#264']
    for h in (0, 4):
        g.o += [f'ldr {tmp[i]},[{tmp[4]},#{4*(h+i)}]' for i in range(4)] + [
            f'add {st[h+i]},{st[h+i]},{tmp[i]}' for i in range(4)
        ]
    # After 64 rounds the state is back in r0-r7.
    assert st == R[:8]
    g.o += [f'stm {ONE},{{r0-r7}}', 'pop {r4-r11,pc}']
    return g.text()


def chain(n):
    """Emits the first part of sha256_chainN(x, pre, index << 16, steps): x = F(x) for steps >= 1 successive
    indices, where x has n = 16 or 24 bytes (k = n / 4 words). finish() emits the rest.

    The block: words 0-4 fixed ('w0' to 'w4' in C), word 5 the index in the top half and the top half of x[0] in the
    bottom half, words 6 to 5 + k x moved by 16 bits with the padding bit, zeros, and word 15 the bit length 8 * (86 +
    n).
    pre[0..7] is the state after round 5 with word 5 taken as 0, pre[8..15] the chaining value, pre[16 + slot] the
    fixed values numbered by slot.
    Frame: sp + 4t holds schedule word t, sp + 256 x, sp + 260 pre, sp + 264 index << 16, sp + 268 steps left,
    then r4-r11 and lr. At label 1 (each step), r0 .. r(k-1) hold x, r10 index << 16, r11 pre, lr 1.
    Returns g, the registers of a..h, the register p that holds pre, spare registers T, k, slot, and W, C and the
    fully fixed steps of classify()."""
    k = n // 4
    g = Gen(f'sha256_chain{n}')
    W, C = classify([f'w{i}' for i in range(5)] + ['v'] * (k + 1) + [0] * (9 - k) + [8 * (86 + n)])
    slot = {}
    fixed = [t for t in range(16, 64) if isinstance(W[t], str) and W[t] != 'v']
    loc = {}
    # keep: values copied from pre onto the stack at the start, as (value, stack offset).
    keep = []
    # Fully fixed schedule words go to their own stack slots.
    for t in fixed:
        slot[W[t]] = len(slot)
        keep.append((W[t], 4 * t))
    # Fixed parts of varying steps: numbers are literals. A new expression gets a slot in pre; for steps after 21 it
    # is also copied to sp + 0, 4, ... in order. The rest are read through r11, which is freed once no such load
    # remains.
    for t in range(16, 64):
        if W[t] != 'v' or C[t] == 0:
            continue
        if isinstance(C[t], int):
            loc['c', t] = C[t]
            continue
        if C[t] not in slot:
            slot[C[t]] = len(slot)
            if t > 21:
                keep.append((C[t], 4 * (len(keep) - len(fixed))))
        loc['c', t] = f'[sp,#{dict(keep)[C[t]]}]' if C[t] in dict(keep) else f'[r11,#{64+4*slot[C[t]]}]'
    X = R[:k]
    g.o += ['push {r0-r11,lr}', 'sub sp,#256', f'mov {ONE},#1', 'mov r11,r1', 'mov r10,r2', f'mov {TMP},r0']
    g.o += (
        [f'ldr r{i},[r11,#{64+4*slot[c]}]' for i, (c, _) in enumerate(keep)]
        + [f'str r{i},[sp,#{a}]' for i, (_, a) in enumerate(keep)]
        + [f'ldm {TMP},{{r0-r{k-1}}}', '1:']
    )
    # Word 5: the index in the top half, the top half of x[0] in the bottom half.
    g.o.append('pkhtb r10,r10,r0,asr #16')
    # Words 6 to 5 + k: x moved by 16 bits, the last one with the padding bit 0x8000.
    for i in range(k):
        g.o += [f'lsl r{i},r{i},#16', f'orr r{i},r{i},r{i+1},lsr #16' if i < k - 1 else f'orr r{i},r{i},#0x8000']
    schedule(g, W, C, loc, {5: 'r10', **{6 + i: X[i] for i in range(k)}}, R[k:10], 'r11', f'ldr {TMP},[sp,#260]')
    # r12 = pre. Word 5 enters round 5 only through T1, which goes into both a and e: add it to them.
    g.o += ['ldr r9,[sp,#20]', f'ldm {TMP},{{r0-r7}}', 'add r0,r0,r9', 'add r4,r4,r9', 'eor r8,r1,r2']
    st, tmp = rounds(g, W, 6, R[:8], 'r8', ['r9', 'r10', 'r11', TMP], k < 5, '[sp,#260]' if k < 5 else None)
    # When cut, the rounds have loaded pre into the register of e.
    if k < 5:
        p = st[4]
        T = st[5:] + tmp
    else:
        p = tmp[4]
        T = st[k:] + tmp[:4]
        g.o.append(f'ldr {p},[sp,#260]')
    return g, st, p, T, k, slot, W, C, fixed


def finish(g, st, p, T, k):
    """Emits the end of sha256_chainN after chain() and returns the function's text.

    x = the first k state words + pre[8 .. 7 + k]: the sums land in r0.., in an order that overwrites nothing live.
    st: registers of a..h; p: holds pre; T: spare registers. The last of T counts down the steps at sp + 268; the
    chaining value is loaded into the first k - 1 of the others and into p. Then the loop goes on with the next
    index, or stores x and returns."""
    T = list(T)
    count = T.pop()
    T = T[: k - 1] + [p]
    g.o += [f'ldr {count},[sp,#268]'] + [f'ldr {T[i]},[{p},#{32+4*i}]' for i in range(k)]
    g.o += [f'subs {count},{count},#1', f'str {count},[sp,#268]']
    # todo: destination -> (state register, chaining-value register). busy(d): other pending sums that read d.
    todo = {f'r{i}': (st[i], T[i]) for i in range(k)}
    busy = lambda d: [x for x, s in todo.items() if x != d and d in s]
    while todo:
        d = next((d for d in todo if not busy(d)), None)
        if d is None:  # a cycle: add in place first
            d = next(d for d, s in todo.items() if s[1])
            a, b = todo[d]
            # Into the counter register if nothing reads it (its value is stored), else over the state word.
            z = count if count not in todo and not busy(count) else a
            g.o.append(f'add {z},{a},{b}')
            todo[d] = (z, None)
            continue
        a, b = todo.pop(d)
        g.o += [f'add {d},{a},{b}'] if b else [f'mov {d},{a}'] * (a != d)
    # The flags are those of subs: when no steps are left, store x; else index += 1 << 16 and go round with x.
    g.o += [
        'ldr r10,[sp,#264]',
        'ldr r11,[sp,#260]',
        'beq 2f',
        'add r10,r10,#0x10000',
        'str r10,[sp,#264]',
        'b 1b',
        '2:',
        f'ldr {TMP},[sp,#256]',
        'add sp,#272',
        f'stm {TMP},{{r0-r{k-1}}}',
        'pop {r4-r11,pc}',
    ]
    return g.text()


src = '.syntax unified\n.thumb\n' + block()
hdr = (
    '// written by sha256_asm.py. pre: words 0-7 the state after round 5 with word 5 taken as 0,'
    ' 8-15 the chaining value, then these.\n'
)
for n in (16, 24):
    g, st, p, T, k, slot, W, C, fixed = chain(n)
    src += finish(g, st, p, T, k)
    # pre[16 + i] for each slot i, in slot order. A named word wT (T > 15) stands for its expression. Expressions
    # that contain w4, or a named word that does, go into the LATE macro, the others into EARLY. Named words inside
    # an expression are read back from their pre entries.
    late = {'w4'}
    a = b = ''
    for c, i in slot.items():
        e = C[int(c[1:])] if c[1:].isdigit() and int(c[1:]) > 15 else c
        dep = any(w in e for w in late)
        if dep and e != c:
            late.add(c)
        sub = lambda e: re.sub(r'w(\d\d)', lambda m: f'pre[{16+slot[m[0]]}]', e)
        if dep:
            b += f' pre[{16+i}] = {sub(e)};'
        else:
            a += f' pre[{16+i}] = {sub(e)};'
    hdr += (
        f'#define SHA256_PRE{n} {16+len(slot)}\n'
        f'#define SHA256_EARLY{n}(pre, w0, w1, w2, w3){a}\n'
        f'#define SHA256_LATE{n}(pre, w3, w4){b}\n'
    )
open('sha256.s', 'w').write(src)
open('sha256_pre.h', 'w').write(hdr)
