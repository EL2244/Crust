# device_faults.py [N] | grep -v "^REAL\|^image" > device_faults.out : faults in the device image of make_image.py, on one payment. Needs build.sh; NP = processes.
# A reply "gives the key" if it opens, with a clean reply to the same request, enough columns to interpolate the spending key (device/two_replies.cpp).
import os, sys, random, collections
os.environ.update(REAL='a', BR='0:M:64', CK='576'); HERE_ = os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE_)
exec(open('blocks.py').read().split("if 'blocks'")[0])
from emulated import *
import faults as rig
n = int(sys.argv[1]) if len(sys.argv) > 1 else 200; g = random.Random(1); os.environ['PID'] = (P0 + BD[0]).hex()
notes = fund(16)[0]; d = Emu(D_[0].seed); x = Host(d, 4); raw = x.req(x.plan(W.F, [(D_[1].addr(0, 1), 5, b'rent')], fr(0), ins=notes[:2]), 0)
key = d.z(('s', 4))[0]; group = dec(raw)[0]['g']; tool = 'build/two_replies'
sp.check_call('g++ -std=c++17 -O2 -mavx2 -mpclmul -msse4.1 -fno-strict-aliasing -w -Iapproval -Idevice device/two_replies.cpp -o ' + tool, shell=True)
request = lambda press: z(d.seed + struct.pack('<3I', Y_, Y_ * press, len(raw))) + raw
screen = lambda r: r['out'][0x12000:0x12800].rstrip(b'\0'); sent = lambda r: r['out'][:40000].ljust(40000, b'\0')
seed_in = lambda b: any(d.seed[i:i + 8] in b for i in range(0, 25, 4))
t = rig.Target(IMG + '/approve.elf', request(1), procs=int(os.environ.get('NP', 2))); good, shown = sent(t.clean), screen(t.clean); txid = shown[-64:].decode()
open('build/clean.bin', 'wb').write(good); marks = [m for m, _ in t.clean['marks']]; after = lambda m: [i + 1 for i, y in enumerate(marks) if y == m]
def gives_key(o):
    open('build/other.bin', 'wb').write(o); return sp.check_output([tool, txid, str(group), 'build/clean.bin', 'build/other.bin'], text=True).strip() == key.hex()
def kind(r):
    o = sent(r); s = screen(r); c = '' if s in (shown, b'') else 'other txid, ' if s[-64:] != shown[-64:] else 'other screen, '
    if r['status'] == 9: return 'emulator died'
    if o == good: return c + 'same reply'
    if not any(o): return c + 'no reply'
    if good.startswith(o.rstrip(b'\0')): return c + 'cut short'
    return c + 'other reply' + ' that gives the KEY' * gives_key(o) + ' with SEED bytes' * seed_in(o)
def report(name, jobs):
    C, E = collections.Counter(), collections.Counter()
    for i in range(0, len(jobs), 200):
        for j, r in zip(jobs[i:], t.run(jobs[i:i + 200])):
            c = kind(r); C[c] += 1
            if 'other' in c: E[c, t.fn(j['f'][0][2])] += 1
    print(name, len(jobs), dict(sorted(C.items()))); [print('   ', *e) for e in sorted(E.items(), key=lambda e: ('KEY' not in e[0][0] and 'SEED' not in e[0][0], -e[1]))[:8]]; sys.stdout.flush()
print('clean run: M cycles %.0f, sites %d' % (t.clean['cycles'] / 1e6, len({s[1] for s in t.sites})))
flip = lambda p, pc, k: rig.reg(p, pc, k, g.randrange(13), 1 << g.randrange(32)); count = {(p, pc): k for p, pc, k in t.sites}
S = [s for s in t.sites if s[0] >= after(1)[0]]
report('one skip or flipped register bit while signing', [rig.job(g.choice([rig.skip, flip])(p, pc, g.randrange(k) + 1)) for p, pc, k in g.choices(S, [s[2] for s in S], k=n)])
twins = [(after(3)[0], after(13)[0])] + [tuple(after(m)) for m in (4, 6, 5, 30, 31, 32, 33, 7, 40, 41, 42, 43, 8)]   # the rounds after the tree, in the two computations
S = [(tw, pc, k) for tw in twins for p, pc, k in t.sites if p == tw[0] and all(count.get((q, pc)) == k for q in tw)]
def both(tw, pc, k): f = flip(0, pc, g.choice([1, k, g.randrange(k) + 1])); return rig.job(*[(f[0], p, *f[2:]) for p in tw])
report('the same register bit flipped in both computations', [both(*s) for s in g.choices(S, k=n)])
S = sorted({pc for p, pc, k in t.sites if p >= after(1)[0]})
report('one instruction of the prover skipped at every execution', [rig.job(rig.skip(after(1)[0], pc, 0)) for pc in g.sample(S, min(5 * n, len(S)))])
# Approve: first without the press, which ends the run at the screen; then the skips that changed the screen, with the press
t.close(); t2 = rig.Target(IMG + '/approve.elf', request(0), procs=t.procs); S = sorted({pc for p, pc, k in t2.sites if after(61)[0] <= p <= after(63)[0]})
R = [r for i in range(0, len(S), 400) for r in t2.run([rig.job(rig.skip(after(61)[0], pc, 0)) for pc in S[i:i + 400]])]
odd = [pc for pc, r in zip(S, R) if screen(r) not in (shown, b'')]
print('one instruction of Approve skipped at every execution', len(S), '| screen as honest', sum(screen(r) == shown for r in R), 'no screen', sum(not screen(r) for r in R), 'another screen', len(odd), 'seed bytes shown', sum(seed_in(r['out']) or d.seed.hex()[:16].encode() in r['out'] for r in R), *['emulator died', sum(r['status'] == 9 for r in R)] * any(r['status'] == 9 for r in R))
t2.close(); t = rig.Target(IMG + '/approve.elf', request(1), procs=t.procs)
if odd: report('those, with the press', [rig.job(rig.skip(after(61)[0], pc, 0)) for pc in odd])
t.close()
