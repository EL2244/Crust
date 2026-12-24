# python3 planted.py > planted.out : the hidden-key signer with self-tests refuses a wrong key, and what it sends under one random skip or flipped register bit
import sys, os, random, collections
os.chdir(os.path.dirname(os.path.abspath(__file__)) + '/..'); os.makedirs('build', exist_ok=True); sys.path.insert(0, '../../../shared/aes-signer/device')
from firmware import *
g = random.Random(1); R = g.randbytes; rig = kit.faults
for label in 'h4', 'hs4', 'h8':
    s = signers()[label](); e, bid = s.link([kit.KIT + '/bare.c'], True, '-mllvm -ifcvt-limit=0', '-planted'); seed, msg, noise, word = R(32), R(32), R(32), R(32)
    key, sig, _ = s.reference([(seed, msg, noise, bid, word)])[0]; wrong = em.run(e, kit.request(1, seed, msg, noise, aux=R(32) + word))
    t = rig.Target(e, kit.request(1, seed, msg, noise, aux=key + word), procs=int(os.environ.get('NP', 2))); assert t.clean['out'][:len(sig)] == sig
    one = lambda p, pc, k: g.choice([rig.skip, lambda *a: rig.reg(*a, g.randrange(15), 1 << g.randrange(32))])(p, pc, g.randrange(k) + 1)
    sent = [r['out'] if r['status'] != 9 else None for r in t.run([rig.job(one(*x)) for x in g.choices(t.sites, [x[2] for x in t.sites], k=150)])]; t.close()
    print(label, '| bytes sent under a wrong key:', wrong['cnt'][1], '| one fault:', dict(sorted(collections.Counter('emulator died' if o is None else 'same' if o == sig else 'nothing' if not any(o) else 'other' for o in sent).items())), flush=True)
