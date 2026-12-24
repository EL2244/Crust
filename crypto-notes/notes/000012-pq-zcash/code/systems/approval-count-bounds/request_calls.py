# request_calls.py: the calls that the chain's reference device makes to test a request of n actions, each output but
# the change going to a new payee, and those of a scan of one more payment. A call on an input that was asked before is
# not counted again.
# Counted: permutations inside H; Keccak calls inside ML-KEM-1024, each of which ends in the same twelve rounds; calls
# of G.
# It needs the libraries of "bash build.sh base" in ../logged-design/chain. Proofs are ideal here, and steps.cpp covers
# the approval proof.
import os, sys

sys.path.insert(1, os.path.dirname(os.path.abspath(__file__)) + '/../logged-design/chain')
os.environ.update(BR='0:M:64', REAL='')
from parties import *
import primitives

# FIPS 203 at k = 4: H(ek) takes 12 blocks and the matrix 16 x 3, rarely 4; G and the nine calls of PRF take one each; J
# takes 12.
NEW_KEY, ENCAPS, DECAPS = 12 + 16 * 3 + 2, 1 + 9, 1 + 9 + 12
count, asked = {}, set()


def charge(kind, cost, *key):
    if key not in asked:
        asked.add(key)
        count[kind] = count.get(kind, 0) + cost


def wrap(name, note):
    f = getattr(primitives.L, name)
    setattr(primitives.L, name, lambda *a: (note(*a), f(*a))[1])


wrap('h2', lambda a, na, b, nb, w, o: charge('H', 1, a, b, w))
wrap('hl', lambda d, n, w, o, k: charge('H', max(0, -(-(n - 128) // 136)) + -(-k // 136), d, w, k))
wrap(
    'go',
    lambda a, role, d, n, o, k: (
        charge('G last', k, role, d),
        charge('G inner, on the request' if role == b'c.rq' else 'G inner', max(n - 1, 0) // 80, 'inner', role, d),
    ),
)
# zero coins: the test of ek
wrap('enc', lambda alg, ek, n, coins, *o: (charge('KEM', NEW_KEY, ek), any(coins) and charge('KEM', ENCAPS, ek, coins)))
wrap('dec', lambda key, ct, *o: charge('KEM', DECAPS, key, ct))


def measure(f, before=lambda: None):
    asked.clear(), before(), count.clear(), f()
    return ', '.join('%s %d' % x for x in sorted(count.items()))


chain, payer = Twin(), Device(b'a' * 32)
host = Host(payer, 4)
chain.mine(mint=[host.addr(G('handle', i), 12) + (10**9,) for i in range(256)])
chain.mine(n=MD + BACK)
notes = host.notes(chain.F)
payee = lambda i: (Device(G('payee', i)).addr(0, 1), 1000, b'')
for n in (2, 3, 16, 256):
    request = host.req(host.plan(chain.F, [payee(i) for i in range(n - 1)], G('fresh', n), ins=notes[:n]), 0)
    wallet_he = sys.modules['wallet'].he
    print('request of %d actions:' % n, measure(lambda: payer.approve(request), wallet_he.cache_clear))
one, two = (host.pay(chain.F, [payee(i)], G('fresh', i), ins=notes[2 * i : 2 * i + 2])[0].f for i in (0, 1))
stranger = Host(Device(b'c' * 32), 0).a
print('scan of a two-action payment to others:', measure(lambda: stranger.scan(two), lambda: stranger.scan(one)))
