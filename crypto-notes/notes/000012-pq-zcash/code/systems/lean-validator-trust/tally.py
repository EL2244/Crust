"""tally.py FILES CHAIN.. : blocks, block proofs and shapes in chain files; FILES is the folder that export_files.py wrote."""
import sys, json, collections, os
Js = [int(l.split(',')[0]) for l in open(os.path.dirname(os.path.abspath(__file__)) + '/../../shared/logged-design/seal_shapes.txt')]
n = collections.Counter(); names = collections.Counter(); shapes = set(); seen = set()
def leb(b, o):
    x = k = 0
    while True:
        x |= (b[o] & 127) << k; k += 7; o += 1
        if b[o - 1] < 128: return x, o
for p in sys.argv[2:]:
    f = open(p, 'rb'); net = json.loads(f.readline()); n['chains'] += 1; r0 = net['BR'][0]['rules']
    while x := f.read(4):
        b = f.read(int.from_bytes(x, 'little')); bad = f.read(f.read(1)[0])
        if b in seen: continue
        seen.add(b); n['blocks'] += 1; n['refused' if bad else 'taken'] += 1
        if bad: continue
        t = int.from_bytes(b[:4], 'little') - 1; br = [y for y in net['BR'] if y['t0'] <= t][-1]; o = 196; c = []
        for _ in range(12): k, o = leb(b, o); c.append(b[o:o + k]); o += k
        kinds = []; o = 0
        while o < len(c[1]):      # step and approval proof of each group
            w = int.from_bytes(c[1][o:o + 9], 'little'); o += 9; a = (w >> 66 & 3) + 2; R = min((a + 1) // 2, 2)
            if a > 4: y = int.from_bytes(c[1][o:o + 2], 'little'); o += 2; a, R = y & 4095, (y >> 12) + 1
            o += 7 * (w >> 70 & 1) + 4 * (w >> 68 & 1)
            for _ in range(a + (w >> 69 & 1)): o = leb(c[1], o)[1]
            names[p, t // r0['E']] += a * os.path.exists(p[:-2] + 'json')      # chains with no rival blocks
            e = max(t - (t - w) % 2**15 - r0['LAG'], 0) // r0['E']; s = [K >= e for K in br['K']].index(True); kinds += [('pair%d' if g < R else 'full%d') % s for g in range((a + 1) // 2)]
        if not kinds: continue
        ns, o = leb(c[9], 0); k, o = leb(c[9], o + 2); order = [int.from_bytes(c[9][o + 2 * i:o + 2 * i + 2], 'little') for i in range(k)] or list(range(len(kinds))); o += 2 * k + 1; n['with proofs'] += 1; n['proofs'] += ns
        for _ in range(ns):
            k, o = leb(c[9], o); o = leb(c[9], o)[1]; sites = 0
            for y, m in collections.Counter(kinds[i] for i in order[:k]).items():
                q = int.from_bytes(open('%s/%s/%s' % (sys.argv[1], br['bd'], y), 'rb').read(4), 'little'); sites += m * (q if m < 3 else -(-q // 64) * 64)
            order = order[k:]; shapes.add(min(J for J in Js if J >= sites))
print(*('%s %d,' % x for x in n.items()), 'shapes %d,' % len(shapes), 'most nullifiers in an epoch', max(names.values(), default=0))
