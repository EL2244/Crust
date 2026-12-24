# Random histories under the listing rule. G, w and dl are the limit on open proofs, the window and the pruning depth.
# A block holds up to P proofs, each naming up to two records, and reorganizations reach at most dl below the highest
# tip.
import random


def run(seed, G=4, P=5, dl=4, w=3, N=300, policy=True):
    R = random.Random(seed)
    ch = []
    held = set()
    top = 0
    uid = 0
    stuck = 0
    norec = 0
    mx = 0

    def state(c):
        op = []
        first = {}
        for h, b in enumerate(c, 1):
            for i, L in b:
                for r in L:
                    if r in op:
                        op.remove(r)
                        first[r] = h
                op.append(i)
        return op, first

    for t in range(N):
        if R.random() < 0.2:
            ch = ch[: max(top - dl, len(ch) - R.randint(1, dl), 0)]
        op, first = state(ch)
        h = len(ch) + 1
        # no stall: a one-proof block with m<=1 exists and its body is held
        if len(op) == G and not any(r in held for r in op):
            stuck += 1
        if any(r not in held for r in op):
            norec += 1
        while 1:
            b = []
            o = list(op)
            win = [r for r, f in first.items() if h - f < w]
            u = uid
            for j in range(R.choice([0, 0, 1, 1, 2, P])):
                c = o + win
                L = R.sample(c, min(len(c), R.randint(0, 2)))
                u += 1
                b.append((u, L))
                o = [r for r in o if r not in L] + [u]
            if len(o) <= G:
                break
        uid = u
        ch.append(b)
        top = max(top, len(ch))
        mx = max(mx, len(o))
        # bodies open at the new height; without the policy some arrive bare
        held |= {r for r in o if policy or R.random() < 0.7}
        op, first = state(ch)
        held -= {r for r, f in first.items() if f <= top - dl}
    return stuck, norec, mx


for pol in (True, False):
    x = [run(s, policy=pol) for s in range(150)]
    print(
        'policy',
        pol,
        'stuck',
        sum(a[0] for a in x),
        'open body missing',
        sum(a[1] for a in x),
        'max open',
        max(a[2] for a in x),
        'of',
        150 * 300,
    )
