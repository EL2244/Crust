"""Directed attacks on the toy ledger, each with its rule intact ('-') and broken.

README.md explains the switches.
"""
import random

from fuzz import WINDOW, Ledger, new_note

HONEST_DEPOSIT = 720   # what the honest owner deposits at the start


def base(mutation, seed=1):
    """An audit-mode ledger holding one exact honest deposit."""
    rng = random.Random(seed)
    ledger = Ledger('audit', mutation, rng)
    ledger.post([], [new_note(rng, 'h', HONEST_DEPOSIT, 0)], -HONEST_DEPOSIT, 'h', exact=True)
    return rng, ledger


def deficit(ledger):
    """What the honest deposit and the adversary's spendable leaves lack in the balance."""
    adversary = sum(leaf['value'] for leaf in ledger.adversary_spendable())
    return HONEST_DEPOSIT + adversary - ledger.balance()


def post_junk(ledger, rng):
    """A junk transaction with one output of value and cap 1, under a fresh random id."""
    out = new_note(rng, 'adv', 1, 1)
    ledger.post([], [out], 0, 'adv', junk_ids=[rng.getrandbits(60)])


# A checkpoint that starts in the future: the leaf is spent again and again.
for mutation in ('-', 'no_c_le_s0'):
    rng, ledger = base(mutation)
    leaf = new_note(rng, 'adv', 30, 30, True, 10**6)
    ledger.post([], [leaf], 0, 'adv', junk_ids=[1])
    spends = 0
    for _ in range(5):
        spends += bool(ledger.post([leaf], [], 30, 'adv', exact=True))
        for _ in range(WINDOW + 2):
            ledger.tick()
    print('future ck', mutation, 'spends', spends, 'deficit', HONEST_DEPOSIT - ledger.balance())

# Malformed transactions. Each makes a leaf worth 30 that is then spent as often as the ledger allows.
for name, switch in (('negative output', 'no_range'), ('negative cap', 'no_range'), ('paid future ck', 'paid_ck'),
                     ('chosen birth', 'free_birth'), ('input not a leaf', 'no_member')):
    for mutation in ('-', switch):
        rng, ledger = base(mutation)
        leaf = new_note(rng, 'adv', 30, 30, name == 'paid future ck', 10**6)
        if name == 'negative output':
            ledger.post([], [leaf, new_note(rng, 'void', -30, 0)], 0, 'adv', exact=True)
        elif name == 'negative cap':
            ledger.post([], [leaf, new_note(rng, 'void', 0, -30)], 0, 'adv', junk_ids=[1])
        elif name == 'input not a leaf':
            leaf.update(birth=0, exact=True)
        else:
            leaf.update({'birth': 10**6} if name == 'chosen birth' else {})
            ledger.post([], [leaf], -30, 'adv', exact=True)
        spends = 0
        for _ in range(5):
            spends += 'exact' in leaf and bool(ledger.post([leaf], [], 30, 'adv', exact=True))
            for _ in range(WINDOW + 2):
                ledger.tick()
        print(name, mutation, 'spends', spends, 'deficit', HONEST_DEPOSIT - ledger.balance())

# An honest underwriter approves a transaction with a bad tag, then a denial seizes its bond.
for mutation in ('-', 'tag_unchecked'):
    rng, ledger = base(mutation)
    leaf = new_note(rng, 'adv', 30, 0)
    ledger.post([], [leaf], -30, 'adv', exact=True)
    tx = ledger.post([leaf], [new_note(rng, 'adv', 30, 30)], 0, 'h', bad_tag=True)
    print('approve+deny', mutation, 'honest underwriter would include:', tx['witnessed'], end=' ')
    ledger.deny(ledger.entries[-1])
    print('seized', tx['status'] == 'void' and tx['witnessed'])

# Junk hit by the draws is excluded after the fact.
for mutation in ('-', 'excl_after_draws'):
    rng, ledger = base(mutation)
    for _ in range(300):
        post_junk(ledger, rng)
    passed = ledger.audit(list(ledger.bonds), set(), 'adv', 64)
    print('exclude', mutation, passed, 'deficit %.0f' % deficit(ledger))

# Drip: 8 segments of 20 junk among 200 cap each, 256 nonces per audit, then one merge of all.
for mutation in ('-', 'fixed_s'):
    rng, ledger = base(mutation)
    passed = 0
    for segment in range(8):
        first = len(ledger.bonds)
        for _ in range(90):
            ledger.post([], [new_note(rng, 'filler', 1, 2)], -1, 'adv')
            ledger.pool -= 1      # the filler's deposit backs its own note, which deficit() leaves out
        for _ in range(20):
            post_junk(ledger, rng)
        passed += ledger.audit(ledger.bonds[first:], set(), 'adv', 256)
    merged = ledger.audit([bond for bond in ledger.bonds if bond['pending']], set(), 'adv', 4096)
    print('drip', mutation, 'segments passed', passed, 'R %.0f' % ledger.reserve, 'merge', merged,
          'deficit %.0f' % deficit(ledger))
