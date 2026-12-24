# in_chain.py : one column of the page's table. The first stage of the logged design's chain at K = 256, on real group and approval proofs.
# AP=30 or 22 picks the approval proof, LEAN=1 the smaller build of the device. Build the chain first (run_chain.sh does).
import os, sys, statistics, time
CHAIN = os.path.dirname(os.path.abspath(__file__)) + '/../../systems/logged-design/chain'
sys.path.insert(0, CHAIN)
os.environ.update(BR='0:Q:256', REAL='la')
exec(open(CHAIN + '/blocks.py').read().split("say('REAL'")[0])      # full-size epochs, eight wallets, a funded chain
from emulated import Emu, m4, IMG

notes = fund(64)
device = Emu(D_[0].seed)
host = Host(device, 4)
payee = D_[1].addr(0, 1)
print('approval proof', AP, 'kB; smaller build' if ev('LEAN') else 'kB; faster build')

# The reference payment: two inputs, a payee with a memo, and change. The device's reply must equal the host library's.
cycles, same = [], 0
for i in range(4):
    plan = host.plan(W.F, [(payee, 1000 + i, b'rent')], fr(i), ins=notes[0][2 * i:2 * i + 2])
    request = host.req(plan, 0)
    reply, screen, refusal, c = m4(device.seed, request)
    assert reply and not refusal
    same += device.same(enc([reply, b'']), request)
    cycles.append(c)
static = int(open(IMG + '/ram').read())
print('device: replies equal to the host library %d of %d; million cycles %.1f to %.1f; RAM %d + stack %d = %.1f kB; sent %d B; reply %d B'
      % (same, len(cycles), min(cycles) / 1e6, max(cycles) / 1e6, static, m4.stack, (static + m4.stack) / 1e3, m4.sent, len(J(reply))))

# The same payment through host and device, mined; the link pads the reply.
release, plan = host.pay(W.F, [(payee, 1000, b'rent')], fr(9), ins=notes[0][:2])
print('upload %d B, of which group proof %d, approval proof %d; padded reply on the link %d B'
      % (len(release.wire()), len(release.b[0]), len(release.ab[0]), len(host.link[1])))
W.mine([join([rrel(release.wire())])])
print('mined; the payee holds', Host(D_[1], 0).bal(W.F))

# Requests that Approve must refuse, on this image: wrong sums, caps, keys and names.
q = host.plan(W.F, [(payee, 5, b'')], fr(10), ins=notes[0][6:8], n=4)
false = [dict(pid=Z32[:31]), dict(par=Z32[:8]), dict(bid=P.bid), dict(w=q.q['w'] - 1), dict(R=1), dict(R=3), dict(cap=9), dict(cap=q.q['w'] + 1),
         dict(lm=2**56), dict(kd=Z), dict(file=5), dict(seat=[None, 0]), dict(t=2), dict(br=BD[0][:31] + b'x')]
taken = sum(bool(m4(device.seed, enc(dict(dec(host.req(q, 0))[0], **k)))[0]) for k in false)
print('false requests signed: %d of %d; the honest one signed: %s' % (taken, len(false), bool(m4(device.seed, host.req(q, 0))[0])))

# A relay's check of one reply: Derive, unpacking and Check, one core, over 32 replies.
if 'time' in sys.argv:
    jobs = []
    for i in range(32):
        z_, k, m = G('z', i), G('k', i), G('m', i)
        stub, wire = P.approve(G('t', i), z_, k, m, 0)
        jobs.append((m, 0, stub, Lk(k, Fz(z_)), wire))
    t = []
    for _ in range(30):
        a = time.perf_counter()
        assert all(P.apcheck(*j) for j in jobs)
        t.append((time.perf_counter() - a) / len(jobs))
    print('time: relay check of one reply, ms: median %.3f, least %.3f' % (1e3 * statistics.median(t), 1e3 * min(t)))
