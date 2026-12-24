# Writes kernels.s: the inner loops of the signer for a Cortex-M4, in Thumb-2
# assembly. Some come from the two signers under shifted keys: the kernels.py
# of keys/rerandomisable-lattice-signatures (loaded as `many`) and that of
# shared/shifted-key-device (loaded as `one`).
#
# Run it as `python3 kernels.py`; it writes kernels.s next to itself.
#
# This file generates the row kernels and the mantissas kernel. The row kernels
# multiply one row of coefficients by five blocks of 256 words, sum the 64-bit
# products and reduce each sum with a Montgomery step modulo many.Q or many.P. The
# mantissas kernel keeps the top seven words of a product of two seven-word numbers.
import os, importlib.util as u

HERE = os.path.dirname(os.path.abspath(__file__))


def load(p):
    """Load and return the Python module at HERE + p."""
    spec = u.spec_from_file_location('k', HERE + p)
    module = u.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


many, one = load('/../../rerandomisable-lattice-signatures/device/kernels.py'), load(
    '/../../../shared/shifted-key-device/kernels.py'
)


def row(q, pairs):
    """Emit the body of a row kernel modulo q.

    r0: the row. r1: five blocks of 256 words, and a sixth for the result.
    With pairs, a block holds two polynomials of degree 128, and each result
    reads both slots of its pair.

    Block j (j < 4) is at r1 + 1024 j; block 4 and the result block are at
    r2 + 0 and r2 + 1024, with r2 = r1 + 4096. Each pass of the loop writes
    two result words, n = 0 and n = 1 of the current pair of columns, then
    moves r1 and r2 on by 8 bytes and r0 on by 2 * width words; it stops when
    r1 reaches r3 = r1 + 1024, after 128 passes.

    Result word n is the sum over the width terms of row[width * n + k] times
    the k-th block word: word n of each block without pairs (width 5), or
    words 0 and 1 of each block with pairs (width 10, k = 2 * block + word).
    The sum is kept in r4 (low) and r5 (high). r12 holds q and lr holds
    many.neg(q); r6 = r4 * lr and r4:r5 += r6 * q, after which r5, the high
    word, is the Montgomery-reduced result.
    """
    # r6..r11 hold up to three (row coefficient, block word) pairs at a time.
    regs = ['r%d' % i for i in range(6, 12)]
    width = 10 if pairs else 5
    out = ['ldr r12,=%d' % q, 'ldr lr,=%d' % many.neg(q), 'add r2,r1,#4096', 'add r3,r1,#1024', '1:']
    for half in range(2):
        # Address of word m of the current column pair in block j.
        slot = lambda j, m: '[%s,#%d]' % (('r1', 'r2')[j // 4], 1024 * (j % 4) + 4 * m)
        addrs = [slot(block, word) for block in range(5) for word in ((0, 1) if pairs else (half,))]
        # Load up to three pairs, then multiply-accumulate them; the first product of
        # the sum starts it with smull.
        for group in range(0, width, 3):
            chunk = list(enumerate(addrs))[group : group + 3]
            for i, (k, addr) in enumerate(chunk):
                out += [
                    'ldr %s,[r0,#%d]' % (regs[2 * i], 4 * (width * half + k)),
                    'ldr %s,%s' % (regs[2 * i + 1], addr),
                ]
            for i in range(len(chunk)):
                out.append('%s r4,r5,%s,%s' % ('smlal' if group + i else 'smull', regs[2 * i], regs[2 * i + 1]))
        # Montgomery reduction of r4:r5; the result is the high word r5.
        out += ['mul r6,r4,lr', 'smlal r4,r5,r6,r12', 'str r5,' + slot(5, half)]
    return out + ['add r0,#%d' % (8 * width), 'add r2,#8', 'add r1,#8', 'cmp r1,r3', 'bne 1b']


def mantissas():
    """Emit the body of a kernel that sets r0 = the top seven words of r0 times r1.

    Both inputs are seven 32-bit words, least significant first. The seven
    words of r0 sit in r2..r8 throughout. A 14-word product is built on the
    stack (sp drops by 56 bytes), one row per word of r1: r9 holds r1[i], r10
    the carry, and r11, r12, lr take the product words i + j of up to three columns
    at a time through umaal. Word i of row i receives no later terms and is
    not stored; the carry out of each row goes to word i + 7. At the end the
    low seven words are dropped, the top seven are popped into r2..r8 and
    stored at r0.
    """
    words = ['r%d' % i for i in range(2, 9)]
    out = ['sub sp,#56', 'ldm r0,{r2-r8}']
    for i in range(7):
        out += ['ldr r9,[r1,#%d]' % (4 * i), 'mov r10,#0']
        for cols in (range(3), range(3, 5), range(5, 7)):
            acc = dict(zip(cols, ('r11', 'r12', 'lr')))
            # Load the partial words (zero in the first row), multiply-add with
            # carry, and store back all but column 0.
            out += (
                ['ldr %s,[sp,#%d]' % (acc[j], 4 * (i + j)) if i else 'mov %s,#0' % acc[j] for j in cols]
                + ['umaal %s,r10,%s,r9' % (acc[j], words[j]) for j in cols]
                + ['str %s,[sp,#%d]' % (acc[j], 4 * (i + j)) for j in cols if j]
            )
        out.append('str r10,[sp,#%d]' % (4 * i + 28))
    return out + ['add sp,#28', 'pop {r2-r8}', 'stm r0,{r2-r8}']


# The assembly file: row kernels modulo many.Q and many.P for degrees 128
# (pairs) and 256, then conj_mul and product16 from many, mantissas from here, and small_mul from one.
o = ['// written by kernels.py', '.syntax unified', '.thumb', '.fpu fpv4-sp-d16']
fn = many.fn
o += (
    fn('row128', row(many.Q, 1))
    + fn('row128_2', row(many.P, 1))
    + fn('row256', row(many.Q, 0))
    + fn('row256_2', row(many.P, 0))
)
o += (
    fn('conj_mul', many.conj(many.Q))
    + fn('product16', many.product())
    + fn('mantissas', mantissas())
    + fn('small_mul', one.small())
)
open(HERE + '/kernels.s', 'w').write('\n'.join(o) + '\n')
