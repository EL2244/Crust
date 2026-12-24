# Faults on the signer in frame.c. Usage: faults_run.py [skips] [bits] [lasting] [bugs]
#   skips    one instruction skipped once, at the first and at the last execution of each site in each phase after the leaf word
#   bits     one register or RAM bit flipped once, or one RAM bit stuck from the start of signing
#   lasting  one instruction of key derivation skipped at every execution, at enrollment and at approval
#   bugs     planted errors in the source of key derivation
# Each faulted reply is set beside a clean reply on the same message and noise, as in the differential attack of Groot
# Bruinderink and Pessl.
from host import *
from faults import *
import random, collections

os.chdir(HERE)
PROCS = int(os.environ.get('PROCS', 4))
NOIT = '-mllvm -ifcvt-limit=0'
R = random.Random(7)
SEED, OTHER, MSG, NOISE, IMG = (R.randbytes(32) for _ in range(5))
show = lambda name, c: print(name, dict(sorted(collections.Counter(c).items())), flush=True)


def gives_key(a, sk, good, out):
    """Whether (z - z') / (c - c') is a polynomial of s1, for the challenge in either reply, or eight bytes of the seed, of a key derived from it or of the seed of the masks were sent."""
    s = a.s
    xi = a.derive(SEED, 308, 0, 32, b'pq ml')
    e = H(xi + bytes([s.k, s.l]), 128)
    rnd = a.rnd(SEED, MSG, IMG, NOISE)
    child = lambda t: hashlib.sha256(struct.pack('<Q24xQ24x', t, a.net) + SEED).digest()
    secret = (
        SEED,
        child(307),
        child(308),
        xi,
        e[32:],
        a.derive(SEED, 308, 1, 32, b'pq ml'),
        a.derive(SEED, 307, 0, 64, b'pq eo'),
        rnd,
        H(sk[1] + rnd + s.mu(sk[2], MSG, CTX), 64),
    )
    if any(x[i : i + 8] in out for x in secret for i in range(0, len(x) - 4, 4)):
        return True
    g, h = a.parts(good)[2], a.parts(out.ljust(len(good), b'\0')[: len(good)])[2]
    z = lambda b: s.g1 - unpack(b[s.ct : s.ct + 32 * s.zb * s.l], s.zb)
    d = ntt(z(g) - z(h))
    for c in (ntt(s.ball(g[: s.ct]) - s.ball(h[: s.ct])), ntt(s.ball(g[: s.ct]))):
        if c.all() and ((d == c * ntt(sk[3]) % Q).all(1) & (sk[3] != 0).any(1)).any():
            return True
    return False


def kind(a, sk, good, r):
    o = r['out']
    if r['status'] == 9:
        return 'emulator failed'
    if o == good:
        return 'same'
    if not o:
        return 'trap or hang' if r['status'] else 'refused'
    if o == good[: len(o)]:
        return 'cut short'
    p, q = a.parts(good), a.parts(o[: len(good)])
    sig = q[2] != p[2][: len(q[2])]
    k = (
        'another valid signature'
        if sig and a.s.verify(p[1], MSG, CTX, q[2])
        else 'invalid signature' if sig else 'wrong salt or key' if len(o) <= len(good) else 'extra bytes'
    )
    return k + ', key found' * gives_key(a, sk, good, o)


def inside_it(t):  # IT blocks, where no skip is tried
    its = {pc for _, pc, _ in t.sites if t.asm(pc)[0].startswith('it')}
    return its | t.conditional()


def target(form, check, mode=1, **k):
    a = Account(form)
    t = Target(
        image(form, check, more=NOIT + k.get('more', ''), source=k.get('source', HERE + '/form.c'), name='f'),
        a.request(mode, SEED, MSG, NOISE, IMG),
        slack=5,
        procs=PROCS,
    )
    return a, t, a.keys(SEED)[1], t.clean['out']


KERNEL = ('kfo', 'ntt', 'intt', 'sha256_block', 'b3_short', 'b3_compress', 'block', 'il', 'ul', 'is')


def skips():
    for check in (1, 2, 3):
        a, t, sk, good = target('X', check)
        no = inside_it(t)
        S = sorted({(p, pc, n) for p, pc, k in t.sites if p >= 2 and pc not in no for n in (1, k)})
        S = [x for x in S if t.fn(x[1]) not in KERNEL] + R.sample([x for x in S if t.fn(x[1]) in KERNEL], 500)
        K = [kind(a, sk, good, r) for r in t.run([job(skip(*x)) for x in S])]
        show('form X check %d, %d single skips:' % (check, len(S)), K)
        show('  by function:', [t.fn(x[1]) + ': ' + k for x, k in zip(S, K) if 'signature' in k or 'found' in k])
        t.close()


def bits(n=1500):
    for check in (1, 3):
        a, t, sk, good = target('X', check)
        S = [x for x in t.sites if x[0] >= 2]
        w = [x[2] for x in S]
        lo = t.sym['signer_work']
        size = 14300
        when = lambda: (lambda x: (x[0], x[1], R.randrange(1, x[2] + 1)))(R.choices(S, w)[0])
        for name, J in (
            ('register flips', [job(reg(*when(), R.randrange(13), 1 << R.randrange(32))) for _ in range(n)]),
            (
                'flips in the work area',
                [job(mem(*when(), lo + R.randrange(size), 1 << R.randrange(8))) for _ in range(n)],
            ),
            (
                'stuck bits in the work area',
                [
                    job(stuck(2, lo + R.randrange(size), 1 << R.randrange(8), R.choice((CLEAR, SET))))
                    for _ in range(n // 3)
                ],
            ),
        ):
            show('form X check %d, %d %s:' % (check, len(J), name), [kind(a, sk, good, r) for r in t.run(J)])
        t.close()


def seat(a, lw, lw2, reply, reply2):
    """What a leaf word that passed the tests is worth. The second pair is for another seed."""
    if lw == a.leaf_word(SEED):
        return 'right leaf word'
    if len(reply) != 7251:
        return 'wrong leaf word, approval refused'
    pk = a.parts(reply)[1]
    if pk == a.parts(reply2)[1]:
        return 'open: the key does not depend on the seed'
    if a.accepts(lw, MSG, reply):
        s = a.s
        x = np.array([s.small(bytes(64), j) for j in range(s.k + s.l)])
        t = (s.times(s.matrix(pk[:32]), ntt(x[: s.l])) + x[s.l :]) % Q
        if pk[32:] == pack(t + 4095 >> 13, 10):
            return 'open: the secret vectors come from a constant'
        if len(set(pk[32:])) < 40:
            return 'open: t1 is nearly constant'
        return 'another key or salt, which right firmware does not recover'
    return 'no proof: the reply does not open the leaf word'


DERIVE = 'child derive key leaf_word salt tagged ml_seeds ml_keygen expand_s secret_poly add_s2 column row hash_expanded transpose entry pack t1_row signer_key kmac256_init kmac256_end cshake256_init string fill sp_seed sp_init sp_end sp_absorb sp_squeeze sp_block b3_init b3_update b3_final'.split()


def lasting():
    for form in 'XY':
        a, t, sk, good = target(form, 3, 2)
        no = inside_it(t)
        S = sorted({pc for _, pc, _ in t.sites if t.fn(pc) in DERIVE and pc not in no})
        go = lambda S, mode, sd: t.run(
            [job(skip(0, pc, 0), patch=(0, struct.pack('<II', mode, 0) + sd), phase=0) for pc in S]
        )
        E = go(S, 0, SEED)
        P = [
            (pc, r['out'])
            for pc, r in zip(S, E)
            if len(r['out']) == 32 and any(r['out']) and r['out'] != a.leaf_word(SEED)
        ]
        T = [pc for pc, _ in P]
        print(
            'form %s, %d lasting skips: %d export a wrong leaf word after the test of the key' % (form, len(S), len(P)),
            flush=True,
        )
        for mode, name in (
            (1, 'approval with two passes and verification'),
            (2, 'the same after the known-answer test'),
        ):
            K = [seat(a, lw, 0, r['out'], q['out']) for (pc, lw), r, q in zip(P, go(T, mode, SEED), go(T, mode, OTHER))]
            show('  ' + name + ':', K)
            show('    open seats by function:', [t.fn(pc) for pc, k in zip(T, K) if k[:4] == 'open'])
        t.close()


BUGS = [
    (
        'X',
        'form.c',
        'child(k, tag, seed); kmac256_init(h, (u8 *)k, 32, custom); wipe(k, 32);',
        'child(k, tag, seed); wipe(k, 32); kmac256_init(h, (u8 *)k, 32, custom);',
        'the KMAC key is wiped before use',
    ),
    ('X', 'form.c', 'sp_absorb(h, A.label, 32);', 'sp_absorb(h, A.label, 31);', 'the label loses a byte'),
    (
        'X',
        'mldsa.h',
        'sp_squeeze(&x->g, x->rho, 128);',
        'sp_squeeze(&x->g, x->rho, 32);',
        'only rho is expanded from xi',
    ),
    ('Y', 'expanded.h', 'masks[j] % Q - Q', 'masks[j] - Q', 'a mask above q is not reduced'),
    (
        'Y',
        'expanded.h',
        '-(field(t1, n, 10) << 13)',
        '-(field(t1, n, 10) << 13 & 0x1fff)',
        'the column of t1 is masked to 0',
    ),
    (
        'Y',
        'expanded.h',
        'const u8 *t1 = t1_row(x, i);',
        'const u8 *t1 = t1_row(x, 0);',
        'the column of t1 repeats row 0',
    ),
]


def forge(a, tr, Y, m):
    """A signature with no secret, for an expanded key whose last column is 0."""
    s = a.s
    z = np.random.default_rng(1).integers(-9999, 9999, (s.l, 256))
    w1 = s.split(s.times(Y[:, : s.l], ntt(z)))[0]
    return H(s.mu(tr, m, CTX) + pack(w1, s.wb), s.ct) + pack(s.g1 - z, s.zb) + bytes(s.omega + s.k)


def bugs():
    for i, (form, f, old, new, name) in enumerate(BUGS):
        d = 'build/bug%d/signing/page/device' % i
        m = 'build/bug%d/shared/mldsa-signer' % i
        os.makedirs(d, exist_ok=True)
        os.makedirs(m, exist_ok=True)
        assert f in ('form.c', 'account.h', 'mldsa.h', 'expanded.h', 'kat.h', 'kat_answers.h'), f
        for src, to, names in (
            (HERE, d, ('form.c', 'account.h')),
            (ML, m, ('mldsa.h', 'expanded.h', 'kat.h', 'kat_answers.h')),
        ):
            for n in names:
                s = open(src + '/' + n).read()
                assert n != f or old in s
                open(to + '/' + n, 'w').write(s.replace(old, new) if n == f else s)
        e = image(form, 3, source=d + '/form.c', name='b')
        a = Account(form)
        go = lambda mode, sd: (lambda r: (r['cnt'][0], r['out'][: r['cnt'][1]]))(
            em.run(e, a.request(mode, sd, MSG, NOISE, IMG))
        )
        lw = go(0, SEED)[1]
        r, k = go(1, SEED), go(2, SEED)
        v = seat(a, lw, 0, r[1], go(1, OTHER)[1])
        if form == 'Y' and r[1]:
            salt, pk, _ = a.parts(r[1])
            tr, Y = a.s.expand(pk)
            Y[:, 7] = 0
            E = encode(Y)
            if a.H(KZ, salt, a.H(KY, tr, E)) == lw and a.s.check(tr, decode(E), OTHER, CTX, forge(a, tr, Y, OTHER)):
                v = 'open to whoever has seen a reply: a forged signature meets the relation under this leaf word'
        print(
            'form %s, %s: test of the key %s, approval %s, known-answer test %s; %s'
            % (
                form,
                name,
                'passes' if any(lw) else 'fails',
                'refused' if r[0] else 'sent',
                'fails' if k[0] and not r[0] else 'passes',
                v,
            ),
            flush=True,
        )


if __name__ == '__main__':
    for x in sys.argv[1:] or ['bugs', 'lasting', 'skips', 'bits']:
        globals()[x]()
