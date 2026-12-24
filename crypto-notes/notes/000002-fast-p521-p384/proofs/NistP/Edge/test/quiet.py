#!/usr/bin/env python3
"""quiet.py: seeded leaks for the checker of constant time (lake build quietx first).  Each changes a text in one place; both the plan of
the unchanged text and a new search have to refuse it, the search for the stated reason.  The unchanged texts pass by the same path."""
import concurrent.futures, glob, os, re, subprocess, sys, tempfile
here = os.path.dirname(os.path.realpath(__file__))
root = os.path.join(here, '../../..')
tool = os.path.join(root, '.lake/build/bin/quietx')
BRANCH, INDEX, LENGTH = 'branch on a secret|\\.(ne|eq|lt|le|gt|ge) of', 'index from a secret', 'length from a secret|copy|fill|\\.(lt|le|gt|ge) of'

def after(anchor, reason, *lines):      # a line put behind the anchor
    return [(anchor, anchor + '\n' + l, reason) for l in lines]

T = '  u64 t0 = h[5];\n  u64 t1 = ~bit_mask(t0, 63);'
B = 'void fastp_body(u8 out[96], const u8 k[48], const u64 table[384]) {'
C = after(T, BRANCH, 'if (t0) h[0] = 1;', 'if (t0 != 0) { h[0] = 1; }', 'h[0] = t0 ? 1 : 2;', 'h[0] = t0 && flip;', 'h[0] = t0 || flip;', 'h[0] = !t0;',
          'h[0] = t0 < 5;', 'h[0] = t0 == flip;', 'h[0] = (int64_t)t0 >= 0;', 'for (size_t j = 0; j < (t0 & 3); j++) h[0] = 1;', 'while (flip) flip >>= 1;',
          'for (size_t j = 0; j < 4; j++) { if (h[j]) break; }', 'switch (t0 & 1) { case 0: h[0] = 1; break; default: break; }', 'if (flip) return;',
          'h[0] = ctz(t0);', 'h[0] = clz(t0 | 1);', 'if (hide(t0)) h[0] = 1;', 'row[0] = t0; if (row[0]) h[0] = 1;', 'u64 z = 0; z = t0; if (z) h[0] = 1;',
          'u64 z = 0; for (size_t j = 0; j < 2; j++) { if (z) h[0] = 1; z = t0; }', 'h[0] = bit_mask(flip, (int)(t0 & 63));', 'copy(row, table, t0 & 3);',
          'lookup(row, table, 12, t0 & 7, 1);', 'carry z = (carry)(t0 & 1); (void)addc(&z, 0, 0); if (z) h[0] = 1;') + \
    after(T, INDEX, 'h[0] = table[t0 & 7];', 'row[t0 & 7] = 0;', 'copy(row, &table[t0 & 7], 6);', 'h[0] = *(table + (flip & 1));', 'h[0] = table[is_zero(t0) & 1];',
          'const u64 *z = table; z += t0 & 1; h[0] = *z;', 'h[0] = table[(u8)t0 >> 5];') + \
    after(T, 'sh[lr] of', 'h[0] = t0 >> (flip & 63);', 'h[0] = (u64)1 << (t0 & 63);', 'h[0] = sar(flip, t0 & 63);', 'h[0] = shrd(1, 2, (int)(t0 & 31) + 1);') + \
    after(T, '(div|mod) of', 'h[0] = t0 / 3;', 'h[0] = 7 % (t0 | 1);', 'h[0] = t0 % 8;') + \
    after(T, 'c[tl]z of', 'h[0] = (u64)__builtin_ctzll(t0 | 8);', 'h[0] = (u64)__builtin_clzll(t0 | 8);') + \
    after(T, 'secret size|array', '{ u64 z[(t0 & 3) + 1]; in_memory(z); }') + after(B, 'secret size', 'in_memory(__builtin_alloca(k[0]));') + \
    [(B, 'void edge_elsewhere(void);\n' + B + ' edge_elsewhere();', 'a call of|the name edge_elsewhere'),
     ('  entry(q, table, h, h[0]);', '  sum_vt(q, h);', '_vt'),
     ('memcpy(out, q, 96);', 'memcpy(out, q, k[0] & 31);', LENGTH), ('memcpy(out, q, 96);', 'memset(out, k[0], 96);', 'fill'), ('memcpy(out, q, 96);', 'if (memcmp(out, q, 96)) memcpy(out, q, 96);', 'a call of'),
     ('return b ^ (mask & (a ^ b));', 'return mask ? a : b;', BRANCH), ('return is_negative(~x & (x - 1));', 'return 0 - (u64)(x == 0);', BRANCH),
     ('d[i] |= table[n * j + i] & mask;', 'd[i] |= table[n * (index & 3) + i] & mask;', INDEX), ('d[i] = choose(mask, s[i], d[i]);', 'if (mask) d[i] = s[i];', BRANCH),
     ('return hide((u64)(((u128)x - y) >> 64));', 'return 0 - (u64)(x < y);', BRANCH)]
SHAKE = [('if (len) shake256_copy(s->block + s->at, in, len), s->at += len;', 'if (len) shake256_copy(s->block + s->at, in, len), s->at += len + (*in & 0);', 'stored'),
         ('    if (len >= n) {', '    if (len >= n || in[0]) {', BRANCH), ('e[0] ^= shake256_rc[r]; }', 'e[0] ^= shake256_rc[e[1] & 15]; }', INDEX),
         ('s->block[s->at] = 0x1f, s->block[SHAKE256_RATE - 1] |= 0x80;', 's->block[s->a[0] & 15] = 0x1f, s->block[SHAKE256_RATE - 1] |= 0x80;', INDEX),
         ('s->block[s->at] = 0x1f, s->block[SHAKE256_RATE - 1] |= 0x80;', 's->block[s->at] = 0x1f, ((uint8_t *)s)[376] = (uint8_t)s->a[0];', 'stored'),
         ('uint64_t w = (s->a[shake256_place[at / 8]]', 'uint64_t w = (s->a[shake256_place[s->a[0] & 7]]', INDEX)]
F = 'shake256_finish(&h);'
SPONGE = [('shake256_absorb(&h, msg, len);', 'shake256_absorb(&h, msg, key[0]);', BRANCH), (F, 'memcpy((uint8_t *)&h + 376, key, 1); ' + F, 'copy'),
          (F, 'h.at = key[0] & 63; ' + F, 'stored'), (F, 'fastp_outside((uint8_t *)&h + 340, key); ' + F, 'arguments of')]
shake, tmp = root + '/../examples/schnorr/shake256.h', tempfile.mkdtemp()
SETS = [('', '', [here + '/quiet.c'], 0, C), ('fastp_outside', 'schnorr521_hash', [here + '/sponge.c', shake], 0, SPONGE), ('fastp_outside', 'schnorr521_hash', [here + '/sponge.c', shake], 1, SHAKE)]
heads = sorted(glob.glob(here + '/../include/*.h'))

def one(job):
    n, (far, entries, files, i, (old, new, reason)) = job
    text = open(files[i]).read()
    assert old in text, old
    os.makedirs('%s/%d' % (tmp, n))
    changed = '%s/%d/%s' % (tmp, n, os.path.basename(files[i]))
    open(changed, 'w').write(text.replace(old, new, 1))
    r = subprocess.run([tool, 'gcc13 x86 optimised __edge_generic', far, entries, *files, *heads, '--', *files[:i], changed, *files[i + 1:], *heads], capture_output=True, text=True)
    out = (r.stdout + r.stderr).strip()
    refused = out.startswith('old plan false, new plan false') or out.startswith('uncaught exception')      # by the checker, or already by the parser
    good = out == 'old plan true, new plan true: none' if old == new else refused and re.search(reason, out)
    if not good: print('NOT AS EXPECTED', repr(new), '->', out[:300])
    return bool(good)

with concurrent.futures.ThreadPoolExecutor(16) as pool:
    jobs = [s[:4] + (m,) for s in SETS for m in [(s[4][0][0], s[4][0][0], '')] + s[4]]
    results = list(pool.map(one, enumerate(jobs)))
print('%d of %d cases as expected: three unchanged texts pass, the leaks are refused for the stated reason' % (sum(results), len(jobs)))
sys.exit(not all(results))
