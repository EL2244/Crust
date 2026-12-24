"""alter.py IN OUT [N] : copies the taken blocks of a chain file, puts N altered copies before each block with payments (one before each other block),
and records the verdict of ledger.py on all of them. Most alterations redo the header's digest of the columns, so that a later rule has to refuse them.
REAL and SEED as for the chain."""
import sys, os, json, random, copy, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../logged-design/chain'); os.environ.pop('DUMP', 0)
src = open(sys.argv[1], 'rb'); head = src.readline(); import config; config.NET.update(json.loads(head))
from ledger import *
N = int((sys.argv + [8])[3]); rnd = random.Random(ev('SEED', 1)); flip = lambda b, i: b[:i] + bytes([b[i] ^ 1 << rnd.randrange(8)]) + b[i + 1:]
def alter(raw):
    B = Blk(raw); c = list(B.col[:12]); how = rnd.choice('head raw col col col cut add seal seal seal nonce root tail stub drop'.split()); full = [i for i in range(12) if c[i]]
    if how == 'head': return how, flip(raw, rnd.randrange(B.n))
    if how == 'raw': return how, flip(raw, rnd.randrange(B.n, len(raw)))
    s = list(B.seals); j = rnd.randrange(len(s)) if s else None
    if how in ('seal', 'nonce', 'root', 'tail') and s:      # anywhere; nonce bits; first root and messages; openings of the last level
        x = s[j]; n = 2 + num(x[:2]); lo, hi = dict(seal=(0, len(x)), nonce=(0, n), root=(n, n + 2000), tail=(len(x) * 3 // 4, len(x)))[how]
        s[j] = flip(x, min(rnd.randrange(lo, max(hi, lo + 1)), len(x) - 1)); c[10] = J(leb(len(y)) + y for y in s)
    elif how == 'stub' and c[8]: c[8] = flip(c[8], rnd.randrange(len(c[8])))
    elif how == 'drop' and len(s) > 1: s[0], s[1] = s[1], s[0]; c[10] = J(leb(len(y)) + y for y in s)
    else:
        i = rnd.choice(full if how != 'add' else range(12)); k = rnd.randrange(len(c[i]) + 1); how = how if how in ('cut', 'add') else 'col'
        c[i] = c[i][:k] + rnd.randbytes(rnd.choice((1, 32))) + c[i][k:] if how == 'add' else c[i][:k] + c[i][k + rnd.choice((1, 32)):] if how == 'cut' and k < len(c[i]) else flip(c[i], min(k, len(c[i]) - 1))
        how += str(i)
    return how, raw[:B.n - 32] + cdg(c) + J(leb(len(x)) + x for x in c)
blocks = []
while x := src.read(4): raw = src.read(num(x)); blocks += [raw] * (not src.read(src.read(1)[0]))
kids = collections.Counter(b[4:36] for b in blocks); st = {Z32: Pruned()}; n = collections.Counter(); out = open(sys.argv[2], 'wb'); out.write(head); seen = set(blocks)
def put(raw, v): out.write(le(len(raw), 4) + raw + le(len(v), 1) + v.encode())
for raw in blocks:
    p = raw[4:36]; kids[p] -= 1; S = st.get(p)
    if not S: continue
    for _ in range(N if Blk(raw).fs else 1):
        how, y = alter(raw)
        if y in seen: continue
        seen.add(y)
        try: S.add(y); S.undo(); v = ''
        except Bad as e: v = str(e) or 'bad'
        put(y, v); n['taken ' + how if not v else 'refused'] += 1
    S = copy.deepcopy(S) if kids[p] else st.pop(p); B = S.add(raw); st[B.hd] = S; put(raw, '')
print('blocks', len(blocks), 'altered', sum(n.values()), dict(sorted(n.items())))
