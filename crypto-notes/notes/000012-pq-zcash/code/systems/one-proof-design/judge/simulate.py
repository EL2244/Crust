"""Runs the sibling from signatures up to a cover, extracts from the record alone, and tries forgeries."""
import random

from proof import ZERO, Format, check, extract, make_judge, prove, verify
from world import ONE, Circuit, World, add, const, mul

rng = random.Random(1)
rand = lambda n: [rng.getrandbits(16) for _ in range(n)]
DEPTH, SLOTS = 5, 8


def one_way(c, k):
    """f is real code, inside the signature's circuit: sixteen rounds of cubing on four words."""
    k = list(k)
    for r in range(16):
        t = add(k[0], k[1], {0: r + 1})
        k = k[1:] + [add(c.mul(c.mul(t, t), t), k[2])]
    return k


def native(fn, *args):
    c = Circuit(world.E)
    return c.evs(fn(c, *(c.news(a) for a in args)))


def signature(c, key, message):
    c.publish(one_way(c, c.news(key)) + c.news(message))


def export(c, state, below, claims):
    return c.call(("export",), state + below + claims)


def wallet(c, message, keys, proofs, note, index, path):
    """Four signature checks under the note's policy, membership, and an item over root, nullifier and message."""
    message, keys, note, x = c.news(message), [c.news(k) for k in keys], c.news(note), const(ZERO)
    for kd, p in zip(keys, proofs):
        x = export(c, x, const(ZERO), verify(c, SIG, kd + message, c.news(p)))
    node = c.call(("note",), c.call(("policy",), const(ZERO) + sum(keys, [])) + note + const(ZERO))
    nf = c.call(("nullifier",), node + note + const(ZERO))
    for h in range(DEPTH):
        left, right = c.swap(c.bit(index >> h & 1), node, c.news(path[h]))
        node = c.call(("tree",), const(ZERO) + left + right)
    c.publish(c.call(("item",), node + nf + message) + x)


def merge(child, tag):
    """Verifies children and exports the digest of their statements: a batch over wallet proofs, a cover over block proofs."""
    def program(c, objects, lie=False):
        digest, x = const(ZERO), const(ZERO)
        for statement, p in objects:
            statement = c.news(statement)
            x = export(c, x, statement[-8:], verify(c, child(), statement, c.news(p), lie))
            digest = c.chain((tag,), digest, statement[:-8])
        c.publish(digest + x)
    return program


def factor(c, challenge, item):
    y = {}
    for w in item:
        y = c.mul(add(y, w), challenge[1])
    return add(y, challenge[0])


def block(c, batches, lists, live, salt, challenge):
    """Verifies two batches, opens their lists, commits to lists and bits as Cm, and multiplies the live items."""
    x, cm, pi, challenge = const(ZERO), c.news(salt), ONE, c.news(challenge)
    for (statement, p), items, bits in zip(batches, lists, live):
        statement, digest, bits = c.news(statement), const(ZERO), [c.bit(b) for b in bits]
        x = export(c, x, statement[8:], verify(c, BATCH, statement, c.news(p)))
        for item, b in zip(items, bits):
            item = c.news(item)
            digest = c.chain(("list",), digest, item)
            pi = c.mul(pi, add(ONE, c.mul(b, add(ONE, factor(c, challenge, item)))))
        c.equal(digest, statement[:8])
        cm = c.call(("cm",), cm + digest + bits)
    c.publish(cm + challenge + [pi] + x)


def block_statement(items, cm):
    """What a validator computes from the block's list and Cm."""
    state = cm
    for item in items:
        state = world.E(("gamma",), state + item + ZERO)
    c, pi = Circuit(None), 1
    for item in items:
        pi = mul(pi, c.ev(factor(c, c.news(state[:2]), c.news(item))))
    return cm + state[:2] + [pi]


def make(f, *args, answer=None, judge=None, shown=None, statement=None, blob=()):
    c = f.run(answer or world.E, *args)
    proof, (seed, positions) = prove(world, judge or honest, f, c.val, shown and shown(c), statement)
    statement = statement or [c.val[v] for v in f.public]
    return statement, proof, (f, seed, positions, list(blob)), c


blank = lambda f: ([0] * len(f.public), [0] * f.length)
SIG = Format("signature", signature, 16, (ZERO[:4], ZERO), judged=False)
WALLET = Format("wallet", wallet, 64, (ZERO, [ZERO[:4]] * 4, [blank(SIG)[1]] * 4, ZERO, 0, [ZERO] * DEPTH))
BATCH = Format("batch", merge(lambda: WALLET, "list"), 256, ([blank(WALLET)] * SLOTS,))
BLOCK = Format("block", block, 256, ([blank(BATCH)] * 2, [[ZERO] * SLOTS] * 2, [[0] * SLOTS] * 2, ZERO, [0, 0]))
COVER = Format("cover", merge(lambda: BLOCK, "blocks"), 256, ([blank(BLOCK)] * 2,))
for f in (SIG, WALLET, BATCH, BLOCK, COVER):
    print(f"{f.name}: {f.nc} constraints, {len(f.gates)} gates, {2 * f.length} bytes")

world = World(b"simulation")
honest = make_judge(world)

accounts = [([rand(4) for _ in range(4)], rand(8)) for _ in range(1 << DEPTH)]
public = [[native(one_way, k) for k in keys] for keys, _ in accounts]
tree = [[world.E(("note",), world.E(("policy",), ZERO + sum(kd, [])) + note + ZERO) for kd, (_, note) in zip(public, accounts)]]
for h in range(DEPTH):
    tree.append([world.E(("tree",), ZERO + a + b) for a, b in zip(tree[h][::2], tree[h][1::2])])


def spend(i):
    message = rand(8)
    sigs = [make(SIG, k, message) for k in accounts[i][0]]
    args = (message, public[i], [s[1] for s in sigs], accounts[i][1], i, [tree[h][i >> h ^ 1] for h in range(DEPTH)])
    return args, [s[2] for s in sigs]


def batch(ws, **options):
    ws = ws + ws[-1:] * (SLOTS - len(ws))
    return make(BATCH, [w[:2] for w in ws], *options.pop("lie", ()), blob=[w[2] for w in ws], **options), [w[0][:8] for w in ws]


def close(batches, live, **options):
    salt, lists = rand(8), [b[1] for b in batches]
    cm = [BLOCK.run(world.E, [b[0][:2] for b in batches], lists, live, salt, [0, 0]).val[v] for v in BLOCK.public[:8]]
    items = [i for l, bits in zip(lists, live) for i, b in zip(l, bits) if b]
    wanted = block_statement(items, cm)
    made = make(BLOCK, [b[0][:2] for b in batches], lists, live, salt, wanted[8:10], blob=[b[0][2] for b in batches], **options)
    return made, items


def accepted(made, items):
    statement, proof, (f, _, _, blob), _ = made
    return statement[:11] == block_statement(items, statement[:8]) and check(world, f, statement, proof, blob)


spends = [spend(i) for i in range(26)]
wallets = [make(WALLET, *args, blob=blob) for args, blob in spends]
batches = [batch(wallets[i:i + SLOTS]) for i in range(0, 26, SLOTS)]
lives = [[1] * 8, [1, 0, 1, 1, 1, 1, 1, 0], [1] * 8, [1, 1, 0, 0, 0, 0, 0, 0]]
blocks = [close(batches[i:i + 2], lives[i:i + 2]) for i in (0, 2)]
cover = make(COVER, [b[0][:2] for b in blocks], blob=[b[0][2] for b in blocks])
print("honest wallet proofs accepted:", sum(check(world, WALLET, w[0], w[1], w[2][3]) for w in wallets), "of 26")
print("honest blocks accepted:", sum(accepted(*b) for b in blocks), "of 2; cover:", check(world, COVER, cover[0], cover[1], cover[2][3]))


def extraction(top):
    record = dict(world.record)
    record["by digest"] = {(tag, tuple(y)): inp for (tag, inp), y in world.record.items()}
    found = []
    faults = extract(record, top[2][0], top[0], top[1], found)
    return found, faults, len(world.record) - len(record["by digest"])


found, faults, collisions = extraction(cover)
witnesses = {tuple(z) for f, _, z in found if f is WALLET}
keys = {tuple(z[2:6]) for f, _, z in found if f is SIG}
print(f"record: {len(world.record)} entries, {collisions} collisions in a class")
print(f"extracted from the cover: {sum(tuple(w[3].val) in witnesses for w in wallets)} of 26 wallet witnesses, "
      f"{sum(tuple(k) in keys for a in accounts[:26] for k in a[0])} of 104 keys, "
      f"{sum(len(f.gates) for f, _, _ in found)} gates read, faults {sorted(set(faults))}")

# A thief has no key of account 30. It signs with its own keys, and lies about the gate that makes the note's commitment.
mine, message = [rand(4) for _ in range(4)], rand(8)
sigs = [make(SIG, k, message) for k in mine]
theft = (message, [native(one_way, k) for k in mine], [s[1] for s in sigs], accounts[30][1], 30,
         [tree[h][30 >> h ^ 1] for h in range(DEPTH)])
steal = lambda **options: make(WALLET, *theft, blob=[s[2] for s in sigs], **options,
                               answer=lambda tag, inp: tree[0][30] if tag == ("note",) else world.E(tag, inp))
for name, judge in (("honest", honest), ("trusting", make_judge(world, trusting=True))):
    b = close([batch([steal(judge=judge)], judge=judge), batches[0]], [[1] + [0] * 7, [1] * 8], judge=judge)
    print(f"false gate, {name} judge: block accepted {accepted(*b)}, faults extracted {sorted(set(extraction(b[0])[1]))}")


def owner_policy(c):
    """The table shown to the judge has the owner's policy in that gate, which makes every gate true."""
    z, ins = list(c.val), next(ins for tag, ins, _ in c.gates if tag == ("note",))
    for v, y in zip(ins, world.E(("policy",), ZERO + sum(public[30], []))):
        z[v] = y
    return z


for name, judge in (("with", honest), ("without", make_judge(world, link=False))):
    forged = steal(judge=judge, shown=owner_policy)
    b = close([batch([forged], judge=judge), batches[0]], [[1] + [0] * 7, [1] * 8], judge=judge)
    print(f"one table committed, another shown, judge {name} the link: wallet proof accepted",
          check(world, WALLET, *forged[:2], forged[2][3]), "| block accepted", accepted(*b))

# A wallet proof for another item fails one linear check, and a batch covers it with a false value of a table.
forged = make(WALLET, *spends[0][0], statement=[wallets[0][0][0] ^ 1] + wallets[0][0][1:], blob=spends[0][1])
at = WALLET.rows + WALLET.rq
parent = batch([forged], lie=(lambda v: v[:at] + [v[at] ^ v[at + 1]] + v[at + 1:],))[0]
print("false item: accepted alone", check(world, WALLET, *forged[:2], forged[2][3]),
      "| under a false table value", check(world, BATCH, *parent[:2], parent[2][3]),
      "| the same, tables not evaluated", check(world, BATCH, *parent[:2], parent[2][3], tables=False))

statement, proof, (_, _, _, blob), _ = blocks[0][0]
flips = [rng.randrange(len(proof)) for _ in range(40)]
print("flipped words of a block proof accepted:",
      sum(check(world, BLOCK, statement, proof[:i] + [proof[i] ^ 1] + proof[i + 1:], blob) for i in flips), "of 40")
print("block with a dead item put on the list accepted:", accepted(blocks[0][0], blocks[0][1] + [batches[1][1][1]]))
