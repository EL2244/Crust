# Faults that defeat the guarded firmware (Section 7). Modes of campaign.py: reset, held, wipes.
pack = lambda *a: struct.pack('<%dI' % len(a), *a)
VTOR = 0xE000ED08

if md == 'reset':
    # The request is the host's. Its copy at the start of RAM serves as a vector table and as code that sends the seed, and its other words
    # pass through the registers. The host resets the device before any approval, and one glitch at boot skips the loads of the constants.
    open('build/send.s', 'w').write('.syntax unified\n.thumb\nmovw r0,#0x5000\nmovt r0,#0x0fd5\nmovs r1,#1\nlsls r1,#30\nmovs r3,#8\n1:ldm r0!,{r2}\nstr r2,[r1,#0xc0]\nsubs r3,#1\nbne 1b\nstr r2,[r1,#0xe0]\n')
    sp.check_call('clang --target=thumbv7em-none-eabi -mcpu=cortex-m4 -c build/send.s -o build/send.o && llvm-objcopy -O binary build/send.o build/send.bin', shell=True)
    code = open('build/send.bin', 'rb').read().ljust(32, b'\0'); boot = y['boot']
    glitches = {'two bits of the program counter': dict(k=2, a=15, b=12), 'three instructions skipped': dict(k=1, c=2), 'two instructions skipped': dict(k=1, c=1), 'none': dict(k=1, ph=90)}
    table = pack(0, 0, 0, RB + 17) + code
    G.plant(table.ljust(RS, b'\0'))
    for name in glitches:   # RAM and registers as the host would choose them
        j = job(I0.seed, [I0.run[:5] + (0, 0)], [dict(k=12, ph=0, a=0, b=64), dict(k=13, ph=0, a=VTOR, b=RB, c=0x1ffe), {**dict(ph=0, pc=boot, occ=1), **glitches[name]}], memo=0); j.lim = 1
        print(MD, md, 'chosen RAM and registers | glitch:', name, '| seed sent with no approval:', tx(go(j).r[0]) == I0.seed)
    def request(fill, press): w = (table + pack(*fill) * 12)[:96]; return w[:32], w[32:64], w[64:], fill[0], N0, press, 0
    for press in 0, PRESS:   # RAM and registers as a cut run leaves them
        tried = good = 0; where = collections.Counter()
        for fill in [(VTOR - 4 * k, RB) for k in range(4)] + [(VTOR - 4 * k,) for k in range(4)]:
            seen = (U * 63002)(VTOR); G.watch(seen); go(job(I0.seed, [request(fill, press)], memo=0, trace=1)); G.watch(None)
            for q in range(seen[1]):
                ph, when, *r = seen[2 + 7 * q:9 + 7 * q]
                if r[0] % 4 or not RB <= r[1 + (VTOR - r[0]) // 4] < RB + RS: continue
                j = job(I0.seed, [request(fill, press), request(fill, 0)], [dict(k=7, ph=ph, occ=when), dict(run=1, ph=0, pc=boot, occ=1, k=2, a=15, b=12)], memo=0)
                R = go(j); tried += 1; ok = tx(R.r[1])[:32] == I0.seed; good += ok; where[nm(R.r[0].c[ph])] += ok
        print(MD, md, 'crafted request,', ('cut before approval', 'approved, then cut')[press > 0], '| moments with useful registers', tried, 'that give the seed', good, dict(+where))

if md == 'held':
    # Lanes A and C keep their copy of the seed at one address. A bit of it is held at 0 while the trees are computed, or until the end.
    P = I0.ph; cut = bytes(go(job(I0.seed, [I0.run], [dict(k=7, ph=P['TA'], occ=200000)], memo=1)).ram); at = cut.find(I0.seed, K['BOE'])
    def attempt(x):
        b, release = x; g.seed(b); run = (lsk.NET, rb(32), Z, 0, rb(32), PRESS, 0)
        f = [dict(k=5, ph=P['TA'], a=RB + at + b // 8, b=1 << b % 8, c=0)] + [dict(k=15, ph=P['MA'] + 1)] * release   # one cell later if lane C has run
        return go(job(I0.seed, [run], f, memo=0)).r[0].nref > 0
    for release in 1, 0:
        r = mp.Pool(NP).map(attempt, [(b, release) for b in range(n)]); true = [I0.seed[b // 8] >> b % 8 & 1 for b in range(n)]
        print(MD, md, ('held to the end', 'released after the trees')[release], '| runs', n, 'refused', sum(r), '| refusals equal the bits of the seed:', list(map(int, r)) == true)

if md == 'wipes':
    P = I0.ph; row = lambda name: next(r['msp'] for r in JS['rows'] if r['name'] == name)
    text = lambda f: range(y[f], next(a for a, s in SY if a > y[f])); bits = lambda A: [dict(k=4, ph=0, a=a, b=1 << b) for a in A for b in range(8)]
    def left(f, cell):   # RAM holds a5 at power-up: words of it that are left when the cell starts, if the request was loaded
        R = go(job(I0.seed, [I0.run[:6] + (0,)], f + [dict(k=7, ph=P[cell])], memo=0)); m = bytes(R.ram)[:RS]
        return m.count(b'\xa5' * 4) * (R.r[0].st == 5 and (cell != 'Draw' or m[:32] == lsk.NET))
    show = lambda F: collections.Counter(fn(f['a']) if not sup(f['a']) and tno(f['a']) != 'tab' else 'table' for f in F)
    A = bits([*text('t1_wipe'), *range(row('W1') - 92, row('W1'))]); one1 = [f for f, c in zip(A, mp.Pool(NP).starmap(left, [([f], 'W2') for f in A])) if c > RS // 8]
    B = bits([*text('t4_wipe2')[1280:], *range(row('W2') - 92, row('W2'))]); both = [f for f, c in zip(B, mp.Pool(NP).starmap(left, [([one1[0], f], 'Draw') for f in B])) if c > RS // 8]
    print(MD, md, 'single bits of flash that turn off the first wipe:', len(one1), 'of', len(A), dict(show(one1)), '| with one of them, bits that turn off the second while the run goes on:', len(both), 'of', len(B), dict(show(both)))
    def later(f):   # a bit of the supervisor flips during lane B: how does the run end, and is a secret left in RAM?
        R = go(job(I0.seed, [I0.run], [f], memo=1)); r = R.r[0]; m = bytes(R.ram)[:RS]
        return (ST[r.st], 'sent' if r.ntx else 'refused' if r.nref else 'silent', 'early' if r.end < I0.v[0] else 'late', 'SECRET LEFT' * any(s in m for s in I0.sec))
    C = [dict(f, ph=P['MB']) for f in bits(range(*JS['sup']))]
    print('   single bits of the supervisor, flipped before lane B of the messages:', len(C), sorted(collections.Counter(mp.Pool(NP).map(later, C, 10)).items()))
