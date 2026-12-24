"""texts.py BUILD WORK [COUNT]: the test of namings as the calling program runs it (printed C; PRINT: another print), under the address and undefined-behaviour sanitizers, on changed texts, against a model with regular expressions. BUILD: that of ../binary."""
import sys, os, re, random, subprocess as S
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); from link import sha, text, ARCH
B, W = map(os.path.abspath, sys.argv[1:3]); os.makedirs(W); os.chdir(W); R = random.Random(1)
open('t.c', 'w').write('#define main tool\n#include "moulin.c"\n#undef main\nint main(void) { unsigned long long d; char x[129]; hid_ = malloc(sizeof hid); desk = malloc(checks_room); while (scanf("%llu", &d) == 1) {\n'
  '  if (named(d) && (sheet[S_ME] = said[68] - 1, named(d))) printf("%s %d %d %d %d %.*s\\n", hex(x, said + 2, 64), said[66], said[67] - 192, said[68], said[69], (int)said_len - 70, said + 70); else puts("no"); fflush(stdout); } }\n')
F = f'gcc -std=gnu99 -w -g -O1 -fsanitize=address,undefined -fno-sanitize-recover=all {os.environ.get("DEFS", "")}'
S.run(f'{F} -I{os.environ.get("PRINT", H + "/../gen-caller")} -c {H}/../caller/checks.c && {F} -I{H}/../caller -I{B}/names -I{H}/../binary/gen/{ARCH} t.c {H}/../caller/system.c checks.o {B}/glue.o {B}/image.o -Wl,--gc-sections -o t', shell=True, check=True)
def model(x, d):
    w, n = rb'[!-~]+(?: [!-~]+)*', rb'(?:0|[1-9]\d*)'; g = b' '.join([n] * 4)
    m = re.fullmatch(b'owner %s\nuse %s\nfamily %s\nsizes (%s(?:, %s)*)\nnumber %d\nkey (-|[0-9a-f]{128})\n((?:%s\n)*)' % (w, w, w, g, g, d, w), x)
    if not m or len(x) > 32768 or max(map(len, x.split(b'\n'))) > 400 or max(map(len, m[3].split(b'\n'))) > 100: return 'no'
    s = [list(map(int, y.split())) for y in m[1].split(b', ')]; p = m[3].split(b'\n')[:-1]; q = [y[len(b'%d ' % i):] for i, y in enumerate(p)]
    if len(s) > 16 or not all(1 <= f < T and f < b <= max(T, 2 * f + 1) <= N <= 128 for T, f, N, b in s): return 'no'
    if len(p) != s[d % len(s)][2] or not all(y.startswith(b'%d ' % i) for i, y in enumerate(p)) or len(set(q)) < len(q): return 'no'
    return '%s %d %d %d %d %s' % (sha(x).hex(), *s[d % len(s)], q[-1].decode())
bits = [b'', b' ', b'  ', b'\n', b'\n\n', b'\r', b'\t', b'\0', b'\x7f', b'\x80', b'\xff', b'\x1b', b',', b', ', b'0', b'1', b'9', b'-', b'+', b'00', b'256', b'257', b'64', b'65', b'128', b'129', b'999', b'1000', b'A', b'f', b', 2 1 3 3', b'x' * 90, b'x' * 390, b'x' * 394, b'0x', b'key -\n', b'%s%n']
def size(): f = R.choice([1, 1, 2, 9, 42, 63]); N = R.choice([2 * f + 1, 128, R.randint(2 * f + 1, 128)]); T = R.randint(f + 1, N); return '%d %d %d %d' % (T, f, N, R.randint(f + 1, max(T, 2 * f + 1)))
p = S.Popen('./t', stdin=S.PIPE, stdout=S.PIPE, text=True); n = yes = bad = 0
for n in range(1, 1 + int((sys.argv + ['20000'])[3])):
    d = R.choice([0, 1, 7, 9, 10 ** 9, R.randrange(10 ** 9), R.randrange(10 ** 9), R.choice([2 ** 33, 2 ** 64 - 1])]); x = text(d, ', '.join(size() if R.random() < .5 else '2 1 3 2' for _ in range(R.choice([1, 1, 2, 5, 12, 16, 17]))), R.choice(['-', R.randbytes(64).hex()]), who=R.choice(['p', 'a b ', 'y' * 93, 'y' * 95, 'y' * 97])).encode()
    for _ in range(R.choice([0, 1, 1, 1, 2, 3])):
        l = x.split(b'\n'); k = R.random(); i = R.randrange(len(x) if k < .3 else min(len(x), 90)); j = R.randrange(len(l))
        if k < .7: x = x[:i] + R.choice(bits) + x[i + R.choice([0, 0, 1, 2]):]
        elif k < .8: x = b'\n'.join(l[:j] + l[j + 1:])
        elif k < .85: x = b'\n'.join(l[:j + 1] + l[j:])
        elif k < .9: x = x + b''.join(b'%d q%d\n' % (i, i) for i in range(len(l) - 7, len(l) - 7 + R.choice([1, 9, 200])))
        elif k < .93: x = b'\n'.join(l[:-2] + [l[-2:][0].split(b' ')[0] + b' ' + l[j].split(b' ', 1)[-1], b''])
        elif k < .96: x = x[:i]
        else: x = (x * 99)[:R.choice([32767, 32768, 32769]) - 1] + b'\n'
        x = x or b'\n'
    x = x if n % 500 else b''; open(f'{d}.text', 'wb').write(x); p.stdin.write(f'{d}\n'); p.stdin.flush(); a = p.stdout.readline()[:-1]; os.remove(f'{d}.text'); yes += a != 'no'
    if a != model(x, d): bad += 1; print('FAIL', d, a[-40:], model(x, d)[-40:], x[:200], flush=True)
    if bad > 4 or not a: break
print('ok  ' if not bad else 'FAIL', n, 'texts,', yes, 'taken,', bad, 'differ'); sys.exit(bad)
