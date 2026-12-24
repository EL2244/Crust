#!/usr/bin/env python3
"""elements_faults.py PACKAGE [K..], from proofs/: injects one fault at a time into a copy of the package and runs generator and proofs on it; each has to fail, and the unchanged copy (0) to pass."""
import glob, os, re, shutil, subprocess, sys
N = f'Seeded{os.getpid()}'      # several can run at once
W, S, C = 'NistP/GoSmall/Words', 'NistP/GoSmall/' + N, N
seeds = [('p384.go', a, b) for a, b in [('h1<<32|h0>>32', 'h1<<32|h0>>31'), ('t[5], top, c)', 't[5], top, 0)'), ('mask<<1, c', 'mask, c'), ('1<<64-2, c', '1<<64-1, c'),
          ('c-1)', '-c)'), ('z[2]&^mask', 'z[2]&mask'), ('group[4*j+2]&-m2', 'group[4*j+2]&-m3'), ('t[12*int', 't[6*int'), ('t[step*j] = w', 't[j] = w'), ('w[:6]', 'w[1:7]')]] + \
        [('p521.go', a, b) for a, b in [('17<<58 - 2', '17<<58 - 1'), ('s4.add(r1).sub(p1)', 's4.add(r1).sub(p2)'), ('a4, 4*a5)', 'a4, 2*a5)'), ('const m = 8 * mask58', 'const m = 4 * mask58'),
          ('over.ripple(c+1)', 'over.ripple(c)'), ('x[5]+y[5]', 'x[5]+y[4]'), ('z[8] ^= mask & (mask58 >> 1)', 'z[8] ^= mask & mask58'), ('index-4', 'index-3'), ('e[9:18]', 'e[8:17]'),
          ('c.hi<<7 | c.lo>>57', 'c.hi<<6 | c.lo>>57')]] + \
        [('planes.go', a, b) for a, b in [('over*f.fold[k]', 'over'), ('k != last', 'k != 0'), ('& f.mask[k]', '& mask48'), ('(b+1)&sign', 'b&sign'), ('e[limbs:][:limbs]', 'e[:limbs]'), ('return f.p.reduce(&w)', 'return w'),
          ('(b+1)&sign', '(b+1+f.pace.mul)&sign')]] + \
        [('avx2_amd64.go', a, b) for a, b in [('for range 3 {', 'for range 2 {'), ('int32(pair', 'uint32(pair'), ('w.halve(&f.p.m)', 'w.shiftRight(1)'), ('w.add(&w, &w)', 'w.add(&w, &words{})'), ('w>>32-sign', 'w>>32'),
          ('b>>32<<32', 'b<<32'), ('from[at+2]', 'from[at+1]'), ('h*(y-x)', 'h*(y-x-1)'), ('k < 2*f.planes-1 {\n\t\tx', 'k < 2*f.planes {\n\t\tx'), ('h*half+', 'h*half*0+')]] + \
        [('trios_arm64.go', a, b) for a, b in [('l[0] += carry', 'l[1] += carry'), ('2 << 48', '1 << 48'), ('int64(l[k])>>48', 'l[k]>>48'), ('for range 3 {', 'for range 2 {'), ('^sign)-sign', '^sign)+sign'), ('58 - k/8', '58'),
          ('f.limbs == 9', 'f.limbs+int(f.sve) == 9')]] + \
        [('comb.go', 'e[len(e)-1]', 'e[len(e)]'), ('p384.go', 't[step*j] = w\n\t}', 't[step*j] = w\n\t}\n\tt[len(t)-1] = x[5]'), ('p521.go', 'c[8] >> 48', 'c[8] >> 47'),
          ('p521.go', 'z[j] ^= mask & mask58', 'if mask != 0 {\nz[j] ^= mask58\n}'), ('trios_arm64.go', 'l[0] += carry', 'if carry != 0 {\nl[0]++\n}')]
seeds = [(None, None, None)] + seeds
if len(sys.argv) > 2: seeds = [seeds[int(i)] for i in sys.argv[2:]]
bad = 0
for f, a, b in seeds:
    for d in '.lake/build/lib/lean/', '.lake/build/ir/': shutil.rmtree(d + S, ignore_errors=True)
    shutil.rmtree(S, ignore_errors=True); shutil.rmtree(C, ignore_errors=True); shutil.copytree(W, S); shutil.copytree(sys.argv[1], C)
    if f:
        t = open(f'{C}/{f}').read()
        assert a in t, a
        open(f'{C}/{f}', 'w').write(t.replace(a, b, 1))
    for x in glob.glob(S + '/*.stages'): t = open(x).read(); open(x, 'w').write(t.replace('code NistP.GoSmall.Words.', f'code NistP.GoSmall.{N}.'))
    run = lambda c: subprocess.run(c, shell=True, capture_output=True, text=True)
    why = 'generator' if run(f'python3 {S}/planes.py ../../../{C} && bash {S}/dump.sh {C} && python3 {S}/gen.py elements planes vamd64 varm64').returncode else None
    for x in glob.glob(S + '/**/*.lean', recursive=True):
        t = open(x).read()
        if re.search(r'/(Link|Kernel|KernelRead).lean', x): t = 'import NistP.GoSmall.Words.' + os.path.basename(x)[:-5] + '\n'
        if x.endswith('Time.lean'): t = re.sub(r'/--.*\n(?=theorem (modulus|bits) )|.*(Modulus|Bits)[.RC].*\n', '', t)
        if not re.search('Read|Starts', x): t = re.sub('kernel_(decide|eval)', 'native_decide', t)      # a test of the checks, not a proof
        open(x, 'w').write(re.sub(r'(import|code) NistP.GoSmall.Words.(Elements|Planes[BCM]|Time|Va)', rf'\1 NistP.GoSmall.{N}.\2', t))
    why = why or next((m for m in ('ElementsScans', 'PlanesMain', 'Varm64Main', 'Vamd64Main', 'Woven', *(f'Entries{f}{c}' for f in ('Planes', 'Pairs', 'Trios') for c in (384, 521)), 'Time') if run(f'lake build NistP.GoSmall.{N}.{m}').returncode), None)
    bad += bool(why) != bool(f); print(why or 'ACCEPTED', '|', a, '->', b, flush=True)
shutil.rmtree(S); shutil.rmtree(C); shutil.rmtree('.lake/build/lib/lean/' + S, ignore_errors=True); shutil.rmtree('.lake/build/ir/' + S, ignore_errors=True)
print(len(seeds) - bad, 'of', len(seeds), 'as expected'); sys.exit(bad > 0)
