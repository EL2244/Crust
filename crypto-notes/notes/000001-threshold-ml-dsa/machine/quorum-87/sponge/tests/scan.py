"""scan.py TREE OUT: where round constants, rotations and calls of keccak_f stand in both binaries, by the disassembler of LLVM."""
import os, re, struct, subprocess, sys
sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
from parts import parts
s, rc, bad = 1, [], 0
for r in range(24):
    c = 0
    for j in range(7): c |= (s & 1) << ((1 << j) - 1); s = (s << 1 ^ (s >> 7) * 0x71) & 255
    rc.append(c)
for arch, triple, turn in (('x64', 'x86_64', r'(ro[lr]|rc[lr]|sh[lr]d|vprol|vpror)'), ('a64', 'aarch64', r'(ror|extr|xar|rax1|bcax|eor3|sli|sri)\b|.*, ror #')):
    d = sys.argv[1] + '/binary/gen/' + arch; img, at = parts(d); o = sys.argv[2] + '/' + arch + '.o'
    subprocess.run(['llvm-mc', '-triple=' + triple + '-linux-gnu', '-filetype=obj', d + '/image.s', '-o', o], check=True)
    subprocess.run(['llvm-objcopy', '--wildcard', '-N', '$*', o], check=True)
    text = subprocess.run(['llvm-objdump', '-d', '--no-show-raw-insn', '--mattr=' + ('+sha3' if arch == 'a64' else '+avx2'), o], capture_output=True, text=True, check=True).stdout
    part = lambda a: next(n for n, (p, l) in at.items() if p <= a < p + l)
    code = at['m_out1'][0]      # tables stand before
    wide = [c for c in rc if bin(c).count('1') > 3]      # constants with few bits are common numbers
    where = {part(m.start()) for c in wide for m in re.finditer(re.escape(struct.pack('<Q', c)), img)}
    low = {part(m.start()) for c in wide if c >> 31 & 1 for m in re.finditer(re.escape(struct.pack('<I', c % 2 ** 32)), img)}
    turns, reads, callers = {}, set(), {}
    for a, ins in re.findall(r'^ *([0-9a-f]+):\s+(.*)$', text, re.M):
        a = int(a, 16)
        if a < code: continue
        n = part(a)
        if re.match(turn, ins): turns[n] = turns.get(n, 0) + 1
        if '<m_keccak_rc' in ins: reads.add(n)
        if re.search(r'<m_keccak_f[>+]', ins) and n != 'm_keccak_f': callers[n] = callers.get(n, 0) + (1 if '<m_keccak_f>' in ins else 1000)
    table = img[at['m_keccak_rc'][0]:][:192] == struct.pack('<24Q', *rc)
    ok = table and where == low == {'m_keccak_rc'} and set(turns) == reads == {'m_keccak_f'} and callers == {'m_sponge_absorb': 1, 'm_sponge_squeeze': 2}
    print('%s: keccak_f at %d; %d constants only in %s; table named in %s; rotations %s; calls from %s: %s' % (arch, at['m_keccak_f'][0], len(wide), sorted(where | low), sorted(reads), turns, callers, 'one text' if ok else 'LOOK')); bad |= not ok
sys.exit(bad)
