# wallet_faults.py SIGNER "FLAGS" MODE [N] : injects faults into one of our signers inside the wallet shell. SIGNER is a label of firmware.py. Products go to ./build; NP = processes.
# FLAGS: -k leaves out the known answer; -DNOCMP, -DNOIMG are controls. FN restricts the sites to functions of the signer that match it.
#   single N    one skip, flipped register bit or flipped RAM bit per run, sites weighted by how often they run
#   control     every instruction of the signer's control code, skipped at its first, middle and last execution in each phase, and N register flips
#   flash N     a bit of the signer's code or tables flips at the start of a phase;  stuck N   a bit of RAM is stuck from the start of the signer
#   lasting N   one instruction skipped at every execution after the approval (N = 0: all);  quiet N   those that had no effect, on N other payments
#   refusals    one key bit forced to zero in lane B, with new noise in each of 256 runs (ineffective faults, ePrint 2018/071)
#   equal N     the same skip or flipped register bit in both lanes, on a replay (differential faults, ePrint 2018/355);  fresh N   the same with new noise
#   builds N    two builds whose last search starts at different nonces, on one seed
#   selftests   a defect that one self-test detects, and every single skip in the code that runs the tests
# "more bytes": the device sent on after the reply. A run "gives wires" if interpolation on the opened columns recovers 16 consecutive secret bytes, and the KEY if these fix z.
import collections, ctypes as ct, itertools, json, re
from firmware import *
rig = kit.faults; Z = bytes(32); NOISE = 0xff20   # offset of the random word in the emulator's input
windows = lambda b: {b[i:i + 8] for i in range(0, len(b) - 7, 4) if b[i:i + 8].count(0) < 3}

class Reference:
    def __init__(r, s):
        second = len(s.par) > 11; so = 'build/recover-%s.so' % s.label
        if not os.path.exists(so): em.sh('g++ -std=c++17 -O2 -march=native -w -shared -fPIC %s %s %s/recover.cpp -o %s %s' % ('-DHIDDEN' if s.hidden else '-DFIRST_FORM' * (not second), ' '.join('-I' + x for x in s.include), DEV, so, library()))
        r.lib = ct.CDLL('./' + so); z = (ct.c_int * 6)(); r.lib.setup((ct.c_int * 14)(*s.par), len(s.par), NET, z)
        r.len, r.N, r.l, r.col, r.degree, r.nw = z
        r.key_blocks = {96, 97} if s.hidden else {0, 30}   # the key itself, or the first layer of S-boxes on the zero block and the second half of the key
        gap = r.degree + 1 - r.l                           # runs of coefficients which, if a fault left them zero, let one reply be solved alone
        r.gaps = [(a, a + gap) for a in (range(s.par[3], r.degree + 2 - gap) if second else range(r.l - gap + 1))]

class Request:
    """One approved payment and everything that the honest run computes from it."""
    def __init__(q, r, seed, bid, msg, word, noise):
        q.ref, q.msg, q.noise = r, msg, noise; sd = signing_seed(seed); head = sd + NET + Z + bid + msg + word + noise
        k = ct.create_string_buffer(96); r.lib.keys(head, k); q.z = k.raw[:32]
        sig, st, w, c = (ct.create_string_buffer(n) for n in (r.len, 144, r.nw, r.N * r.col))
        r.lib.honest(head, sig, st, w, c); q.sig, q.stmt, q.wires = sig.raw, st.raw, w.raw
        q.columns = {c.raw[p * r.col:p * r.col + 8]: p for p in range(r.N)}
        q.secrets = windows(seed) | windows(sd) | windows(k.raw[:64]) | windows(q.wires)
    def valid(q, o): return q.ref.lib.accepts(q.stmt, q.msg, o) == 1
    def near(q, o):
        """Is the reply valid on the message with one bit flipped, one word cleared or its end cleared?"""
        m = q.msg; x = int.from_bytes(m, 'little')
        return any(q.ref.lib.accepts(q.stmt, y, o) == 1 for y in [(x ^ 1 << b).to_bytes(32, 'little') for b in range(256)] + [m[:i] + bytes(4) + m[i + 4:] for i in range(0, 32, 4)] + [m[:i].ljust(32, b'\0') for i in range(32)])
    def opened(q, o):
        """Positions and columns, as a verifier would read them from the reply."""
        r = q.ref; J = (ct.c_int * 64)(); p = r.lib.positions(q.stmt, q.msg, o, J)
        return {J[i]: o[p + r.col * i:p + r.col * (i + 1)] for i in range(r.l)} if p else {}
    def true_columns(q, o):
        """Positions whose column of this request's tape occurs in the reply. This reads the secret tape: a test, and no attack."""
        return {q.columns[o[i:i + 8]] for i in range(len(o) - 7) if o[i:i + 8] in q.columns}
    def solve(q, cols, gap=(0, 0)):
        r = q.ref; w = ct.create_string_buffer(r.nw)
        if not r.lib.interpolate((ct.c_int * len(cols))(*[p for p, _ in cols]), b''.join(c for _, c in cols), *gap, w): return set()
        return {u for u in range(r.nw // 16) if w.raw[16 * u:16 * u + 16] == q.wires[16 * u:16 * u + 16]}
    def together(q, replies, tries=24):
        """The first reply is clean. The others add columns, some perhaps spoilt, so several subsets are tried."""
        base = q.opened(replies[0]); new = {}
        for o in replies[1:]: new.update({p: c for p, c in q.opened(o).items() if p not in base})
        need = q.ref.degree + 1 - len(base); got = set(); g = random.Random(0)
        if len(new) >= need:
            for _ in range(tries):
                got |= q.solve([*base.items(), *g.sample(sorted(new.items()), need)])
                if len(got) == q.ref.nw // 16: break
        return got
    def alone(q, o):
        cols = list(q.opened(o).items()); return set().union(*(q.solve(cols, gap) for gap in q.ref.gaps)) if cols else set()
    def says(q, blocks): return 'KEY' if q.ref.key_blocks <= blocks else 'wires' if blocks else ''

class Wallet:
    def __init__(d, s, ref, flags, seed, payment_no=0, spoil=False):
        kat = '-k' not in flags.split(); flags = ' '.join(x for x in flags.split() if x != '-k'); d.s, d.ref, d.seed, d.rand = s, ref, seed, random.Random(1)
        d.elf, d.bid, _, d.ram = sized(s, kat, '-mllvm -ifcvt-limit=0 ' + flags, '-faults' + ''.join(filter(str.isalnum, flags)))
        names = [l.split() for l in sp.check_output(['llvm-nm', d.elf], text=True).splitlines()]; y = shell.symbols(d.elf); d.end, work = y['_se'], y['signer_work']
        d.sym = {n: int(a, 16) & ~1 for a, _, n in names if int(a, 16) < d.end or int(a, 16) >= 0x20000000}; d.sym.update(etx=y['etx'])
        if spoil:   # a wrong stored answer
            b = bytearray(open(d.elf, 'rb').read()); b[b.find(em.image(d.elf)[1][:256]) + d.sym['KAT_'] - 0x08000000] ^= 1; d.elf += '.spoilt'; open(d.elf, 'wb').write(b); d.bid = s.seal(d.elf)
        if 'NOIMG' in flags: d.bid = Z
        noise = d.rand.randbytes(32); d.input, d.msg, _, d.word = payment(s, d.elf, seed, noise, Z, payment_no); d.base = d.request(noise)
        d.t = rig.Target(d.elf, d.input, procs=int(os.environ.get('NP', 2))); n = d.t.clean['cnt'][-2]; d.screen = d.t.clean['out'][:n + 3 & ~3]
        assert spoil or 'ALT' in flags or d.t.clean['out'] == d.screen + d.base.sig, 'the device differs from the reference'
        marks = [m for m, _ in d.t.clean['marks']]; a = d.after = lambda m: [i + 1 for i, x in enumerate(marks) if x == m]   # the phases that begin at mark m
        d.signer, d.start, d.lane_b = a(74)[0], a(51)[0], a(41)[0]; d.last = len(marks) - 1
        d.twins = [(d.start, d.lane_b, *a(39)), (a(52)[0], a(52)[-1]), (a(33)[0], a(43)[0])] + [tuple(a(m)[:2]) for m in (34, 35, 36, 37)]   # phases that run the same code in both lanes
        d.count = {(p, pc): k for p, pc, k in d.t.sites}; d.low = y['_slo']; d.static = y['_bss_end']
    def request(d, noise=None): return Request(d.ref, d.seed, d.bid, d.msg, d.word, noise or d.rand.randbytes(32))
    def reply(d, r): return r['out'][len(d.screen):][:d.ref.len].ljust(d.ref.len, b'\0')
    def fn(d, pc): return 'shell:' * (pc >= d.end) + d.t.fn(pc)
    def run(d, jobs):
        for i in range(0, len(jobs), 240): yield from d.t.run(jobs[i:i + 240])
    def classify(d, q, r):
        """What one faulted run sent, read beside the clean reply to the same request."""
        o = d.reply(r); screen = '' if d.screen.startswith(r['out'][:len(d.screen)]) else 'other screen, '
        if r['status'] == 9: return 'emulator died'
        if not r['hits']: return 'no hit'
        rest = r['out'][:len(d.screen)] * bool(screen) + r['out'][len(d.screen) + d.ref.len:]   # what left the device besides the reply
        screen += 'more bytes, ' * any(r['out'][len(d.screen) + d.ref.len:]) + 'SECRET BYTES, ' * any(rest[i:i + 8] in q.secrets for i in range(len(rest) - 7))
        if o == q.sig: return screen + 'same'
        if not any(o): return screen + {0: 'refused', 2: 'trap', 3: 'hang'}[r['status']]
        if q.sig.startswith(o.rstrip(b'\0')): return screen + 'cut short'
        c = ['valid' if q.valid(o) else 'valid on ANOTHER MESSAGE' if o[:32] != q.sig[:32] and q.near(o) else 'invalid']
        if any(o[i:i + 8] in q.secrets for i in range(len(o) - 7)): c.append('SECRET BYTES')
        extra = len(q.true_columns(o) - q.true_columns(q.sig))
        if extra: c.append('enough new columns' if extra + d.ref.l > d.ref.degree else 'new columns')
        c += [x + y for x, y in ((q.says(q.alone(o)), ' alone'), (q.says(q.together([q.sig, o])), ' on replay')) if x]
        return screen + ', '.join(c)
    def handed(d, j):
        """The message that the shell hands to the signer under this fault: the run is repeated and stopped where the signer starts."""
        a = d.sym['sign']; b = d.t.flash[a - 0x08000000:]; r, = d.t.run([rig.job(*j['f'], rig.code(j['phase'], a, b[0]), rig.code(j['phase'], a + 1, b[1] ^ 0xde), dump=True)])
        return r['ram'][d.sym['wallet_in'] - 0x20000000 + 32:][:32]
    def left_in_ram(d, q, r):
        m = r['ram']; return any(m[i:i + 8] in q.secrets for part in (range(0, d.static - 0x20000000, 4), range(d.low - 0x20000000, len(m) - 7, 4)) for i in part)

label, flags, mode = sys.argv[1:4]; n = int(sys.argv[4]) if len(sys.argv) > 4 else 0
os.makedirs('build', exist_ok=True); s = signers()[label](); ref = Reference(s); SEED = blake3(b'seed').digest()
d = Wallet(s, ref, flags, SEED); t, q, g = d.t, d.base, d.rand; FN = os.environ.get('FN', '.*')
CONTROL = r'sign|signer_sign|wallet_forget|side|same|find2?|pos2?|wipe|mar|image|send|gate'
title = ' '.join(filter(None, [label, flags, 'FN=' + FN if FN != '.*' else '', mode])); mine = [x for x in t.sites if x[0] >= d.signer and x[1] < d.end and re.fullmatch(FN, d.fn(x[1]))]
memo = d.elf + '.lasting.json'; where = lambda j: d.fn(j['f'][0][2])

def report(jobs, name=where, d=d):
    C, E, left, kinds, replies = collections.Counter(), collections.Counter(), collections.Counter(), [], []
    for j, r in zip(jobs, d.run(jobs)):
        c = d.classify(d.base, r)
        if 'invalid' in c and j['phase'] < d.signer and d.ref.lib.accepts(d.base.stmt, d.handed(j), d.reply(r)) == 1: c = c.replace('invalid', 'valid on ANOTHER MESSAGE')
        C[c] += 1; kinds.append(c)
        if 'valid' in c or 'screen' in c or 'more' in c: E[c, name(j)] += 1; replies.append(d.reply(r))
        if j['dump'] and d.left_in_ram(d.base, r): left[c] += 1
    print(title, len(jobs), dict(sorted(C.items())))
    for x in sorted(E.items(), key=lambda x: (not re.search('KEY|wires|SECRET|columns|ANOTHER', x[0][0]), -x[1]))[:6]: print('   ', *x)
    if jobs[0]['dump']: print('    secrets left in RAM:', sum(left.values()), dict(sorted(left.items())))
    sys.stdout.flush(); return kinds, replies
ram = lambda: g.choice([g.randrange(0x20000000, d.static)] * 3 + [g.randrange(d.low, 0x20040000)])
flip = lambda p, pc, nth: rig.reg(p, pc, nth, g.randrange(15), 1 << g.randrange(32))

if mode == 'single':
    one = lambda p, pc, k: g.choice([rig.skip, flip, lambda *a: rig.mem(*a, ram(), 1 << g.randrange(8))])(p, pc, g.randrange(k) + 1)
    report([rig.job(one(*x), dump=True) for x in g.choices(t.sites, [x[2] for x in t.sites], k=n)])
if mode == 'control':
    S = [x for x in t.sites if x[0] >= d.signer and re.fullmatch(CONTROL, t.fn(x[1])) and (x[1] < d.end or 'sign' in t.fn(x[1]) or 'forget' in t.fn(x[1]))]
    report([rig.job(rig.skip(p, pc, nth), dump=True) for p, pc, k in S for nth in {1, (k + 1) // 2, k}] + [rig.job(flip(p, pc, g.randrange(k) + 1), dump=True) for p, pc, k in g.choices(S, k=n)])
if mode == 'flash': report([rig.job(rig.code(g.randrange(d.signer, d.last), g.randrange(0x08000000, d.end), 1 << g.randrange(8))) for _ in range(n)], lambda j: t.fn(j['f'][0][4]))
if mode == 'stuck': report([rig.job(rig.stuck(d.signer, ram(), 1 << g.randrange(8), g.choice([rig.CLEAR, rig.SET]))) for _ in range(n)], lambda j: hex(j['f'][0][4]))
if mode == 'lasting':
    S = sorted({x[1] for x in t.sites if x[0] >= d.signer and re.fullmatch(FN, d.fn(x[1]))}); S = g.sample(S, n) if n else S
    kinds, _ = report([rig.job(rig.skip(d.signer, pc, 0)) for pc in S]); json.dump([pc for pc, c in zip(S, kinds) if c == 'same'], open(memo, 'w'))
if mode == 'quiet':
    for i in range(n): e = Wallet(s, ref, flags, SEED, i + 1); report([rig.job(rig.skip(e.signer, pc, 0)) for pc in json.load(open(memo))], d=e)
if mode == 'refusals':
    z = d.sym['U'] + (384 if s.hidden else 192); Q = [d.request() for _ in range(256)]   # where the lane keeps the key while it expands it
    R = d.run([rig.job(rig.mem(d.lane_b, d.sym['aes'], 1, z + b // 8, 1 << b % 8, rig.CLEAR), patch=(NOISE, x.noise), phase=0) for b, x in enumerate(Q)])
    bits = [d.reply(r) != x.sig for x, r in zip(Q, R)]
    print(title, 256, 'refused', sum(bits), 'whole key read', sum(y << b for b, y in enumerate(bits)).to_bytes(32, 'little') == q.z)
if mode in ('equal', 'fresh'):
    S = [(tw, pc, k) for tw in d.twins for p, pc, k in mine if p == tw[0] and all(d.count.get((x, pc)) == k for x in tw)]; jobs, Q = [], []
    for tw, pc, k in g.choices(S, k=n):
        f = g.choice([rig.skip, flip])(0, pc, g.choice([1, k, g.randrange(k) + 1])); Q.append(q if mode == 'equal' else d.request())
        jobs.append(rig.job(*[(f[0], p, *f[2:]) for p in tw], **(dict(patch=(NOISE, Q[-1].noise), phase=0) if mode == 'fresh' else {})))
    if mode == 'equal':
        _, R = report(jobs)
        if 2 * ref.l <= ref.degree:   # two replies open too few columns, so take the altered ones in pairs
            print('    a clean reply and two altered valid ones:', dict(collections.Counter(q.says(q.together([q.sig, a, b])) or 'nothing' for a, b in itertools.combinations([o for o in R if q.valid(o)][:12], 2))))
    else:   # each run has its own tape: read it alone, and beside a clean reply with other noise
        C = collections.Counter()
        for x, r in zip(Q, d.run(jobs)):
            o = d.reply(r); c = 'emulator died' if r['status'] == 9 else 'nothing' if not any(o) else 'same' if o == x.sig else 'valid' if x.valid(o) else 'invalid'
            if any(o): c += ' ' + x.says(x.alone(o) | x.together([q.sig, o])) + ' more than l columns' * (len(x.true_columns(o)) > ref.l) + ' SECRET BYTES' * any(o[i:i + 8] in x.secrets for i in range(len(o) - 7))
            C[c.strip()] += 1
        print(title, n, dict(sorted(C.items())))
if mode == 'builds':
    got = collections.Counter()
    for i in range(n):
        a, b = (Wallet(s, ref, flags + x, blake3(bytes([i])).digest()) for x in ('', ' -DALT=1')); o = b.reply(b.t.clean)
        got['both valid'] += a.base.valid(o); got[a.base.says(a.base.together([a.base.sig, o])) or 'nothing'] += 1; b.t.close()
    print(title, n, dict(got))
if mode == 'selftests':
    late = range(d.after(37)[-1], d.after(38)[0])   # from the end of lane B to the first search
    S = [(p, pc, nth) for p, pc, k in mine if p in late and re.fullmatch(CONTROL, t.fn(pc)) for nth in {1, k}]; bad = Wallet(s, ref, flags, SEED, spoil=True); bad.t.limit = t.limit
    for name, e, f in ('wrong stored answer', bad, []), ('flash bit changed after the first hash', d, [rig.code(d.start, d.sym['etx'] - 1, 1)]):
        sends = lambda R: [e.reply(r) == e.base.sig for r in R]; alone = sends(e.run([rig.job(*f, phase=d.start)]))[0]
        hit = [x for x, y in zip(S, sends(e.run([rig.job(*f, rig.skip(*x), phase=d.start) for x in S]))) if y]
        print(title, name, '| signs without a skip:', alone, '| skips tried', len(S), 'that let it sign', len(hit), dict(collections.Counter(t.fn(x[1]) for x in hit)))
    bad.t.close()
t.close()
