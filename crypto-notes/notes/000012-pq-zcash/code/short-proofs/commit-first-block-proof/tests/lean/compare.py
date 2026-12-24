# compare.py name shape circuit proofs flips dir : runs the C++ check and the Lean verifier on the records of a file of
# proofs, on their wires, and on copies with one bit flipped, and counts the verdicts.
import random, struct, subprocess, sys
name, shape, circuit, proofs, flips, W = sys.argv[1:]
check = ['bin/check-hooks', W + '/program', open(W + '/pin').read().strip()]
data = open(proofs, 'rb').read()
count, size = struct.unpack('<2I', data[:8])
head, records = data[:48], [data[48 + i * (size + 32):48 + (i + 1) * (size + 32)] for i in range(count)]
subprocess.run(check + ['W', proofs, '0', W + '/wires'], check=True)
wires = open(W + '/wires', 'rb').read()
wires = [wires[i * len(wires) // count:(i + 1) * len(wires) // count] for i in range(count)]
cases = [('r', r) for r in records] + [('w', w) for w in wires]
random.seed(1)
for i in range(int(flips)):
    kind, b = random.choice(cases[:2 * count])
    p = random.randrange(len(b))
    cases.append((kind, b[:p] + bytes([b[p] ^ 1 << random.randrange(8)]) + b[p + 1:]))
lines, theirs = '', []
for i, (kind, b) in enumerate(cases):
    path = '%s/case%d' % (W, i)
    open(path, 'wb').write(b)
    lines += '%s %s\n' % (kind, path)
    if kind == 'w':
        theirs.append(subprocess.run(check + ['c', path], capture_output=True).returncode == 0)
    else:
        open(W + '/one', 'wb').write(head + b)
        theirs.append(subprocess.run(check + ['r', W + '/one', '0'], capture_output=True, text=True).stdout.startswith('1'))
out = subprocess.run(['bin/lean/agreement', 'verify', shape, circuit, W + '/layout'], input=lines, capture_output=True, text=True).stdout.split('\n')
ours = [l.split()[0] == '0' for l in out[1:-1]]
agree = sum(a == b for a, b in zip(ours, theirs))
codes = '' if int(flips) else '; codes ' + ' '.join(sorted({l.split()[0] for l in out[1:count + 1]}))
print('  %s: %s; both accept %d, both refuse %d, differ %d%s' % (name, out[0], sum(a and b for a, b in zip(ours, theirs)),
      sum(not a and not b for a, b in zip(ours, theirs)), len(cases) - agree, codes))
