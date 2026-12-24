#!/usr/bin/env python3
"""parts.py PACKAGE: writes parts.go, copies of pieces of modulus.go that the proofs name.  Not trusted: each is checked against the code."""
import os, re, sys
here = os.path.dirname(os.path.realpath(__file__))
s = open(sys.argv[1] + '/modulus.go').read()
fn = lambda n: re.search(r'(?ms)^func \(md \*modulus\) %s\(.*?^}\n' % n, s)[0]
u = fn('update').replace(') update(', ') updateX(').replace('inv uint64)', 'inv uint64, z *[4]uint64, xs, ys uint64)')
u = re.sub(r'(?m)^\txs, ys := .*\n', '', u)
u = re.sub(r'(?<!\(m\[i\]) ?\^ ?veil', '', u).replace('= veil, veil', '= 0, 0')      # on limbs without the alternating-bit mask
u = re.sub(r'(?m)^(\tj, k := .*\n)', r'\1\tz[0], z[1] = j, k\n', u)
u = re.sub(r'(?m)^(\t\tif i > 0 {\n)', r'\t\tif i == 0 {\n\t\t\tz[2], z[3] = alo&mask60, blo&mask60\n\t\t}\n\1', u)
body = re.search(r'(?ms)^\tfor range md.passes {\n(.*?)^\t\tif public', fn('inverseGeneric'))[1]
p = 'func (md *modulus) pass(pf, pg, pd, pe *limbs, s *[1]int64) {\n\tf, g, d, e, t := *pf, *pg, *pd, *pe, s[0]\n' + body + '\t*pf, *pg, *pd, *pe, s[0] = f, g, d, e, t\n}\n'
i = fn('inverseGeneric')
loop = re.search(r'(?ms)setLimbs\(l \*limbs\) \*words {\n(.*?)^\treturn', s)[1].replace('l[', 'd[').replace('w[', 'z[').replace('*w', 'z')
p += '\nfunc leave(d *limbs) (z words) {\n' + loop.replace('^veil', '') + '\treturn z\n}\n'
p += '\n' + re.search(r'(?ms)^func \(l \*limbs\) setWords\(.*?^}\n', s)[0].replace('setWords', 'enter').replace(' ^ veil', '')
p += '\nfunc (md *modulus) tail(pf, pd *limbs) words {\n\tf, d := *pf, *pd\n\tvar e limbs\n' + re.search(r'(?ms)^\te = md.limbs\n.*?(?=^\treturn)', i)[0] + '\tfor i := range d {\n\t\td[i] ^= veil\n\t}\n\tz := leave(&d)\n\treturn md.reduce(&z)\n}\n'
p += '\n' + re.sub(r'return md.reduce\(\(\*words\)\((.*?)\)\)', r'return words(\1)', fn('mul').replace(') mul(', ') mulX('))
w = ''.join(f'func exactX_{m}(a, b *limbs, t *matrix, z *[4]uint64, xs, ys uint64) {{ {m}.updateX(a, b, *t, 0, z, xs, ys) }}\n'
            f'func modX_{m}(a, b *limbs, t *matrix, z *[4]uint64, xs, ys uint64) {{ {m}.updateX(a, b, *t, {m}.inv, z, xs, ys) }}\n' for m in ('p384m', 'n384m', 'p521m', 'n521m'))
open(here + '/parts.go', 'w').write('// Written by parts.py. Parts of the functions of the package, for the proofs. Statements speak of none of them.\n\npackage fastp\n\nimport (\n\t"math/bits"\n\t"runtime"\n)\n\n' + u + '\n' + p + '\n' + w)
