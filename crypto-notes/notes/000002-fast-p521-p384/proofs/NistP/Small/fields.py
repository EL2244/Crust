"""The fields over assembly, for the generators: format, values of cpu without TUNED that choose the field, and the constants that the machine does not ask for."""
ifma, x86, a64 = [109, 129], [109, 119, 129], [109, 119]
fields = {
    'ifma521': ('X86.formatIfma521', [3, 35, 163, 515, 579, 1539, 8707], ifma), 'ifma384': ('X86.formatIfma384', [3, 35, 163, 515, 579, 1539, 8707], ifma),
    'ifma128521': ('X86.formatIfma521', [16387, 16963], ifma), 'ifma128384': ('X86.formatIfma384', [16387, 16963], ifma),
    'avx2521': ('(Avx2.format521 dg)', [34, 162], x86), 'avx2384': ('Avx2.format384', [34, 162], x86),
    'mulx521': ('X86.formatMulx521', [2, 66, 1026, 8194], x86), 'mulx384': ('formatMulx384', [2, 66, 1026, 8194], x86),
    'neon521': ('neon521', [4, 12, 20, 28, 268, 284], a64), 'neon384': ('neon384', [4, 12, 20, 28], a64), 'words384': ('words384', [268, 284], a64),
    'sve521': ('sve521', [2052, 2060, 2068, 2076, 2316, 2332], a64), 'sve384': ('sve384', [2052, 2060, 2068, 2076, 2316, 2332], a64),
}
# values of cpu that choose a field in builds that leave another out
spare = {'mulx384': [(34, 'FASTP_NO_AVX2'), (162, 'FASTP_NO_AVX2')], 'mulx521': [(34, 'FASTP_NO_AVX2')], 'avx2384': [(35, 'FASTP_NO_IFMA')], 'avx2521': [(35, 'FASTP_NO_IFMA')],
         'neon384': [(2052, 'FASTP_NO_SVE')], 'neon521': [(2052, 'FASTP_NO_SVE')], 'words384': [(2316, 'FASTP_NO_SVE')]}
def chosen(f, a):
    """The bits of cpu on which function a branches over field f, and their values: those that choose the field, and TUNED."""
    m, vs = {'none': (0, [0]), 'ifma': (16385, [16385]) if '128' in f else (16385, [1]), 'avx2': (35, [34]), 'mulx': (35, [2]), 'neon': (2308, [4, 260][:1 + (f[-3:] == '521')]), 'word': (2308, [260]), 'sve3': (2052, [2052]), 'sve5': (2052, [2052])}[f[:4]]
    if f[:4] != 'none' and '128' not in f: m |= 65536      # without TUNED
    for b in [65536]:
        if not m & b: m, vs = m | b, [v | x for v in vs for x in (0, b)]
    return m, vs
def choosing(f):
    """The bits of cpu that choose field f and their values, with TUNED free."""
    m, vs = chosen(f, 1)
    return sorted({(m & 65535, v & 65535) for v in vs})
def places(vs):
    """All places for the first value, and with more than two values one place for each further one."""
    return [(v, k) for j, v in enumerate(vs) for k in (range(8) if j == 0 or len(vs) < 3 else [j])]
def cases(f):
    """The values of cpu with TUNED that choose field f, as bits and their values, by the tests of choose_set."""
    m, vs = chosen(f, 1)
    tests = {'i': (32, (1024, (64, (8192, 0, 0), 0), 0), (128, 0, 0)), 's': (262144, 0, 0), 'n': (256, 0, (262144, (128, 0, 0), 0)), 'w': (262144, (128, 0, 0), 0), 'm': (512, 0, 0), 'a': (512, (256, 0, 0), 0)}[f[0]]
    def leaves(t, m, v): return [(m, v)] if not t else leaves(t[1 + bool(v & t[0])], m, v) if m & t[0] else leaves(t[1], m | t[0], v) + leaves(t[2], m | t[0], v | t[0])
    return [x for v in vs for x in leaves(tests, m | 65536, v | 65536)]
tuned = {f: sorted(cases(f)) for f in fields if '128' not in f}
def stocked(f):
    """The modules with the expected trees: fields whose dumps have the same shapes share them."""
    return 'Narrow' if '128' in f or f == 'avx2384' else {'i': 'Wide', 'n': 'Arm', 's': 'Arm'}.get(f[0], 'Stock')
def words(f):
    """For each word CHOICE but 0 over field f, a value of cpu and the word (after Whole/gen.py)."""
    import os
    if f not in tuned: return []
    heads = open(os.path.dirname(os.path.realpath(__file__)) + f'/Whole/head-{f}.txt').read().splitlines()
    return sorted((v, w) for w, v in {int(l.split()[169], 16): v for l, (m, v) in zip(heads, tuned[f])}.items() if w)
def sets(f):
    """For each set of routines but PLAIN over field f, which the crate keeps in its curve, a value of cpu and the word CHOICE."""
    import os
    if f not in tuned: return []
    heads = open(os.path.dirname(os.path.realpath(__file__)) + f'/Whole/head-{f}.txt').read().splitlines()
    return sorted((v, int(l.split()[169], 16)) for l, (m, v) in zip(heads, tuned[f]) if not (f[0] in 'am' and v & 512 or f[0] == 'n' and not v & 256))
# what Cpu::detect gives with TUNED (Cpu.told; on Apple's cores by reading)
detected = [69634, 65570, 65826, 69635, 70147, 70211, 78339, 71171, 69667, 69795, 67868, 330012, 327964, 65820, 65948, 327948, 65698]
def crate(f):
    """For each value v of sets(f): v, the values in detected that choose the same set, and the word CHOICE."""
    return [(v, [u for u in detected if u & m == v], w) for v, w in sets(f) for m, x in tuned[f] if x == v]
