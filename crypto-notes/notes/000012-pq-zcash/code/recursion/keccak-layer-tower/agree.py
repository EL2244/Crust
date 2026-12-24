#!/usr/bin/env python3
# agree.py: reads lines "NAME rounds [..]" (run.sh rounds) and checks that the program grinds every round at least as certify.py counts,
# with the same seeds, raw or expanded, the same Keccak calls and the same lengths of messages (the last layer's shortened messages are counted in full by the program).
import ast, os, sys
from shape import *
results = []
for line in sys.stdin:
    name, _, data = line.split(' ', 2)
    tw, layers = parse(open(os.path.dirname(os.path.abspath(__file__)) + '/tower/params/%s.txt' % name).read())
    (rounds, calls, peak), T, n = ast.literal_eval(data), tower(tw, layers, True), 0
    ok = len(rounds) == len(T) and calls == [x['calls'] for x in T[1:]]
    for i, (x, got) in enumerate(zip(T, rounds)):
        ok &= len(x['rounds']) == len(got)
        for c, (bits, g, seed, raw) in zip(x['rounds'], got):
            short = i == len(layers) - 1 and c['name'] in ('z', 'positions')
            ok &= g >= c['g'] - 1e-6 and seed == c.get('seed', 0) and raw == c.get('as_is', 0) and (bits == c['bits'] or short and bits > c['bits']); n += 1
    print('%s: %d rounds %s, peak memory %.1f GB' % (name, n, 'agree' if ok else 'DIFFER', peak * 1024 / 1e9))
    results.append(ok)
sys.exit(not results or not all(results))
