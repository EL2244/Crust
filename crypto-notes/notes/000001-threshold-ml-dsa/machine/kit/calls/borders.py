"""borders.py MOULIN: calls of procedures on long arrays, which vary.c leaves out, as lines for ../drv. The places that a procedure clears are filled before."""
import re, sys
size = {n: [int(b) * int(k) for b, k in re.findall(r'\{(\d), \d, (-?\d+)\}', a)[:-1]] for n, a in re.findall(r'\{"(\w+)", 0, \d+, \d+, (.*?), prog_call', open(sys.argv[1] + '/gen/c/prog_procs.c').read())}
def line(name, numbers, *arrays): print('proc', name, *('%x' % x for x in numbers), *(x.ljust(k, b'\0').hex() or '-' for x, k in zip(arrays + (b'',) * 9, size[name])))
words = lambda *v: b''.join(x.to_bytes(8, 'little') for x in v); ones = lambda n: words(1) * (n // 8)
def head(kind, f, g, n, place=1): h = bytearray(608); h[1:11] = kind, place, f, g, 32, 2, 5, 5 * (kind == 3), n, place; h[16:26] = 0, 1, 2, 3, 4, 128, 129, 130, 131, 132; return bytes(h)
line('j_set', [0, 3, 0], bytes(68))
for kind in 1, 3: line('j_file', [0, 3, 80000], bytes(80000) + ones(40000), bytes(120000), head(kind, 1, 1, 7))
line('j_seal', [0, 3, 2, 0, 1, 0, 64], bytes(4096), b'U' * size['j_seal'][1], b'', head(1, 1, 1, 5))
line('j_say', [9, 12, 6, 1, 0, 70000], ones(90000), b'', head(3, 1, 2, 5))
line('j_key4', [], ones(260000), bytes(200000))
line('j_claim2', [1, 0, 1000], b'', ones(8192), words(*range(size['j_claim2'][2] // 8)), words(3, 1))
for n, place in (5, 1), (6, 6): line('j_nextR', [], bytes(900000), ones(2400000), b'', head(3, 1, 1, n, place), b'', b'', bytes(90000))
line('j_p3', [], ones(3000000), head(4, 1, 1, 14), words(2, 1), words(3, 1), words(5, 1), words(*[0] * 15, 250, 0, 0, 0, 0, 36))
text = open(sys.argv[1] + '/gen/c/prog.c').read(); top, low, high = map(int, re.search(r'p_vfrom\((\d+), z, \d+\);\n.*p_vin\((\d+), (\d+), z', text).groups()); step = int(re.search(r'u = \(x \+ \d+\) / (\d+);', text)[1])
for v in low - 1, low, high - 1, high: line('assemble', [0], b'', bytes(20) + ((top - v) % 8380417).to_bytes(4, 'little'))
for x in 5 * step - 1, 5 * step, 5 * step + 1:
    for w in range(3, 8): line('hints', [], b'', x.to_bytes(4, 'little'), bytes([w]))
h = bytearray(608); h[16:144] = range(128); line('j_ppoly', [0, 2048, 4096, 128, 62, 1, 1, 1, 16291530649], ones(8192), bytes(h))
for k in range(size['j_off'][0] // 8): line('j_off', [9], words(*[5] + [j == k for j in range(1, size['j_off'][0] // 8)]))
