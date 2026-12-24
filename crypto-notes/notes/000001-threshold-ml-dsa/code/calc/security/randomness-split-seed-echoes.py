"""One copy beside f cheaters breaks a broadcast of windows that is built from echoes, under all rules.

Run: python3 randomness-split-seed-echoes.py   (numpy)
Parties and network are those of variants/split_callers_inputs.py, whose head says what is real and what is ideal.
A cheater signs two valid windows with other tokens. T - f honest parties get the first, and the other f get the second.
The second also goes to one party of the first group, or to a process that starts from its disk as it was before its echo.
That process hears the words on the second window too. The judge lets all honest messages arrive, counts the windows that honest nodes deliver for the slot, and tests that one node takes a certificate which another refuses.
"""
import importlib
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "variants"))
toy = importlib.import_module("_split_callers_lead")      # the toy of the folder variants


def play(seed, N, copied):
    net = toy.World(seed)
    c = toy.Chain(net.open(N))
    era = c.era()
    c.keys(era)
    x, first, rest = net.C[0], net.good[:net.T - net.f], net.good[net.T - net.f:]
    c.windows(era, skip=(x,))
    one, two = c.cheat(era, x), c.cheat(era, x, how="down")
    other = toy.twin(c.p[first[-1]]) if copied else c.p[first[-1]]
    c.cast(one, first)
    words = c.spread([c.p[i].echo(**two) for i in rest] + [other.echo(**two)] + [c.says(i, k, *c.slot(two)) for i in net.C for k in ("echo", "ready")], rest)
    c.spread([other.hear(**w) for w in words], rest)
    cert = c.cert(c.votes(era), c.with_cheaters())
    c.settle()
    read = [p.read(**cert) for p in c.p.values()]
    return len({p.disk["done"].get(c.slot(one)[0]) for p in c.p.values()} - {None}) == 2, any(isinstance(r, bytes) for r in read) and None in read


for N in (4, 7):
    for copied in (False, True):
        two, split = map(sum, zip(*(play(k, N, copied) for k in range(4))))
        print("N = %d, %s: two windows delivered for one slot in %d of 4 runs, a seed beside a refusal in %d" % (N, "one copy" if copied else "no copy", two, split))
