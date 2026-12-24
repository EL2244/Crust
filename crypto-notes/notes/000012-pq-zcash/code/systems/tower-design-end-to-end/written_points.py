# A toy of Lemma 9, with B-bit digests and transcript steps only: a verifier on a statement not yet shown reads a point
# that the simulator wrote only after a hit, that is, a new digest equal to a value that an older call rules out.
# Two controls should fail: "nodig" does not count repeated digests as hits, and "nostm" leaves the statement out of the
# transcript.
import random, collections


def play(seed, B, mut=''):
    R = random.Random(seed)
    FD = {'V': 0, 'S': 1}
    WR = {'V': 3, 'S': 2}
    LEN = 5
    f = {}
    order = []
    place = {}
    wr = {}
    shown = set()
    st = dict(hit=0)
    seen = []

    def call(x):  # x=(state,word,num,nonce); f lazily sampled, value=(digest,pass bit)
        if x in f:
            return f[x]
        s, w, n, _ = x
        pl = None
        if n == 0:
            pl = next((k for k in FD if FD[k] == s), None)
        else:
            for y in order:
                if y in place and f[y][0] == s and y[2] == n - 1:
                    pl = place[y]
                    break
        v = (R.randrange(1 << B), R.randrange(2))
        if pl is not None:
            bar = {(f[y][0] if y in place else y[0]) for y in order if y in place or y[2] > 0}
            if mut == 'nodig':
                bar = {y[0] for y in order if y not in place and y[2] > 0}
            if v[0] in bar:
                st['hit'] = 1
            place[x] = pl
        f[x] = v
        order.append(x)
        return v

    def fp(x):
        return wr[x] if x in wr else call(x)

    bad = read = 0
    for _ in range(14):
        k = R.choice('VS')
        stm = R.randrange(4)
        if R.random() < 0.45:  # Sim
            shown.add((k, stm))
            s = FD[k]
            ch = []
            for n in range(LEN):
                w = stm if n == 0 and mut != 'nostm' else R.randrange(2)
                if n == WR[k]:
                    for x in [x for x in wr if x[:3] == (s, w, n)]:
                        del wr[x]
                z = next((z for z in range(4) if fp((s, w, n, z))[1]), None)
                if z is None:
                    break
                if n == WR[k]:
                    wr[(s, w, n, z)] = (R.randrange(1 << B), 1)
                ch.append((w, z))
                s = fp((s, w, n, z))[0]
            seen.append(ch)
        else:  # verifier on a hostile string
            s = FD[k]
            src = R.choice(seen) if seen else []
            r = 0
            for n in range(LEN):
                w, z = src[n] if n < len(src) and R.random() < 0.8 else (R.randrange(2), R.randrange(4))
                if n == 0 and mut != 'nostm':
                    w = stm
                r |= (s, w, n, z) in wr
                s = fp((s, w, n, z))[0]
            if r and (k, stm) not in shown:
                read += 1
                bad += not st['hit']
    return read, bad, st['hit']


for mut in ('', 'nodig', 'nostm'):
    for B in (4, 6, 9, 12):
        c = collections.Counter()
        for s in range(4000):
            a, b, h = play(s, B, mut)
            c['read'] += a
            c['read, no hit'] += b
            c['plays hit'] += h
        print(mut or "rule", B, dict(c), flush=True)
