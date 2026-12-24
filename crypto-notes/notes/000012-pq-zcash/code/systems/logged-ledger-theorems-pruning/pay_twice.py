# pay_twice.py: what the rule for paying once leaves to the user, on the chain's host and reference device (ideal
# proofs, toy windows).
# A user pays a debt, the host loses its files, and the user pays again. Each line says how often the payee is paid.
import os, sys

HERE_ = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(1, HERE_ + '/../logged-design/chain')
os.environ.update(BR='0:M:64', REAL='', BLANK='1')
from parties import *
import wallet

WAIT = 2 * LF + LA  # the wait of the rule: 6,144 blocks at full size
fresh = (G('fresh', i) for i in range(10**6))
payer, payee = Device(b'a' * 32), Device(b'b' * 32)
debt = [(payee.addr(0, 1), 77, b'debt')]
start = Twin()
start.mine(mint=[payer.addr(4, G('handle', i)[:12]) + (10**7,) for i in range(4)])
start.mine(n=MD + WAIT + BACK)
blocks = [b.B.raw for b in start.F.b]


def run(first={}, bound=None, mined_first=True, wait=True, reads=True, seen=0, blank_allowed=False):
    chain = Twin()
    for b in blocks:
        chain.add(b)
    wallet.BLANK = blank_allowed
    wiped = lambda: Host(Device(payer.seed), 4)
    host, height = wiped(), chain.F.t
    notes = host.notes(chain.F)
    try:
        one = host.pay(chain.F, debt, next(fresh), ins=notes[:1], **first)[0]
    except Bad as e:
        return 'the first request is refused (%s)' % e
    if mined_first:
        chain.mine([join([one])])
    if wait:
        chain.mine(n=WAIT + BACK)
    host = wiped()
    if not reads:
        OFF.add('h.paid')  # the user is shown the record and ignores it
    try:
        doubt = {} if bound is None else dict(ts=height + bound, seen=seen)
        two = host.pay(chain.F, debt, next(fresh), ins=notes[1:2], **doubt)[0]
    except Bad as e:
        return 'the retry is refused (%s)' % e
    finally:
        OFF.clear()
    chain.mine([join([two])])
    if not mined_first and fits(chain.F, one.f):
        chain.mine([join([one])])
    chain.mine()
    return 'paid %d times' % (Host(payee).bal(chain.F) // 77)


print('true bound, first payment mined, full wait:', run(bound=0))
print('true bound, first payment pending, no wait:', run(bound=0, mined_first=False, wait=False))
print('true bound, first payment never mined, full wait:', run(bound=0, mined_first=False))
print('no doubt declared:', run(mined_first=False, wait=False))
print('false or stale bound, one wait too low:', run(bound=-WAIT - BACK, mined_first=False, wait=False))
print('true bound, record shown and ignored:', run(bound=0, reads=False))
print('true bound, record counted as another debt:', run(bound=0, seen=1))
print('blank send record, reference device:', run(first=dict(blank=(0,)), bound=0))
print('blank send record, a device that signs it:', run(first=dict(blank=(0,)), bound=0, blank_allowed=True))
