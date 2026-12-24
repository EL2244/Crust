#!/usr/bin/env python3
"""Plants faults in the C files of the portable target and expects the proofs to fail; the first run of each module has no fault.
The modules that depend on the changed file are compiled again in a copy. Run after lake build. port_faults.py [WORD..] runs the modules named so."""
import json, os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from glob import glob
top = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CASES = {  # module under Proof/Port: file, and the faults; the first occurrence is replaced
    'Run/pack12Lanes': ('kem_portable', [('opaque(15)', 'opaque(10)'), ('16384', '49152'), ('held >>= 8', 'held >>= 7')]),
    'Run/prepareLanes': ('kem_portable', [('zeta[64 + i / 2]);\n    b->c[257', 'zeta[65 + i / 2]);\n    b->c[257'), ('(int16_t)-times', '(int16_t)times'), ('{2761,', '{2762,')]),
    'Run/unpack12Lanes': ('kem_portable', [('Q - 1 - a->c[i]', 'Q - a->c[i]'), ('i < 256; i++)\n    above', 'i < 255; i++)\n    above')]),
    'Run/select2Lanes': ('kem_portable', [('differ >> 32', 'differ >> 33'), ('word(c2 + i)', 'word(c + i)'), ('& ~differ', '& differ')]),
    'Hand/Kem': ('kem_portable', [('d1 < Q', 'd1 <= Q'), ('bytes[1] >> 4 | bytes[2] << 4', 'bytes[1] >> 4 | bytes[2] << 3'), ('count < 256 ? count : 256', 'count')]),
    'Run/One136_2': ('keccak_portable', [('0x8000000080008008', '0x8000000080008009'), ('61, 56, 14', '61, 56, 15'), ('(x + 4) % 5', '(x + 3) % 5'),
        ('i < 24', 'i < 22'), ('count, 17', 'count, 16'), ('in += 8', 'in += 4'), ('memcpy(s, a,', 'if (a[0] & 1) a[1] ^= 0; memcpy(s, a,')]),
    'Run/Dsa/pack_eta2Lanes': ('dsa_portable', [('eta - s[j]', 'eta + s[j]'), ('eta == 2 ? 3 : 4);\n}', 'eta == 2 ? 4 : 4);\n}'), ('held >>= 8', 'held >>= 7')]),
    'Run/Dsa/prepare_t0Lanes': ('dsa_portable', [('4096 - x[j]', '4095 - x[j]'), ('packed, 13', 'packed, 12'), ('window[512 + j] = window[j]', 'window[512 + j] = window[256 + j]')]),
    'Run/Dsa/windows4Lanes': ('dsa_portable', [('x[j]) >> opaque(31)', 'x[j] + 1) >> opaque(31)'), ('16 * x[t + 128]', '16 * x[t + 127]')]),
    'Run/Dsa/ntt_smallLanes': ('dsa_portable', [('{-3572223,', '{-3572224,'), ('f[j] - t;', 'f[j] + t;'), ('quotient * Q', 'quotient * (Q + 1)')]),
    'Hand/Dsa': ('dsa_sample_portable', [('a[count] < Q', 'a[count] <= Q'), ('& 127', '& 255')]),
    'Hand/Eta': ('dsa_sample_portable', [('15 : 9', '16 : 9'), ('13 * b', '12 * b'), ('i < 272', 'i < 274')]),
    'Hand/Ball': ('dsa_sample_portable', [('<= first + n', '< first + n'), ('signs >>= 1', 'signs >>= 2'), ('if (n < tau) return 0;', '')]),
    'Run/Top512a': ('portable', [('0x602', '0x603'), ('seed + 32, 32);\n}', 'seed, 32);\n}'), ('if (!memcmp(made->h', 'if (memcmp(made->h'),
        ('memmove(w->mh, m, 32);\n  memcpy', 'memmove(w->mh, m, 32); if (m[0] & 1) w->g[0] = 0;\n  memcpy'), ('w, (size_t)4480', 'w, (size_t)8192')]),
    'Run/Dsa/Top_keygen44': ('portable', [('0x1f0404', '0x1f0405'), ('(memset(s, 0, 256), s)', 's'), ('b < 4 && count', 'b < 3 && count'),
        ('if (!whole)\n    forget(sk', 'memcmp(seed, seed + 8, 8); if (!whole)\n    forget(sk')]),
}
imports = {}
def visit(m):
    if m not in imports and os.path.exists(f'{top}/{m}.lean'):
        imports[m] = [x.replace('.', '/') for x in re.findall(r'^import (\S+)', open(f'{top}/{m}.lean').read(), re.M)]
        for x in imports[m]: visit(x)
def above(m, root, order):
    """The modules from root up to m, in the order of compilation; whether m depends on root."""
    if m not in order: order[m] = sum([above(x, root, order) for x in imports.get(m, [])]) > 0 or m == root
    return order[m]
path = subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=top, capture_output=True, text=True).stdout.strip()


def run(case):
    name, fault = case
    file, order = CASES[name][0], {}
    above(f'Proof/Port/{name}', 'Gen/Text/' + ('portable' if file == 'portable' else 'Units'), order)
    with tempfile.TemporaryDirectory(dir=f'{top}/.lake') as d:
        subprocess.run(['cp', '-rs', f'{top}/.lake/build/lib/lean', f'{d}/lib'], check=True)
        shutil.copytree(f'{top}/Gen/Text', f'{d}/Gen/Text')
        text = open(f'{d}/Gen/Text/{file}.c').read()
        assert fault is None or fault[0] in text, fault
        open(f'{d}/Gen/Text/{file}.c', 'w').write(text.replace(*fault, 1) if fault else text)
        said = 'ACCEPTED'
        for m in [m for m, again in order.items() if again]:
            for place in d, f'{d}/lib': os.makedirs(os.path.dirname(f'{place}/{m}'), exist_ok=True)
            shutil.copy(f'{top}/{m}.lean', f'{d}/{m}.lean')
            for f in glob(f'{d}/lib/{m}.*'): os.remove(f)
            compiled = json.load(open(f'{top}/.lake/build/ir/{m}.setup.json'))['dynlibs']
            lean = subprocess.Popen(['timeout', '1800', 'lake', 'env', 'env', f'LEAN_PATH={d}/lib:{path}', 'lean', '--tstack=4000000', '-DautoImplicit=false',
                *(f'--load-dynlib={x}' for x in compiled), '-R', d, '-o', f'{d}/lib/{m}.olean', f'{d}/{m}.lean'], cwd=top, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            first = next((line for line in lean.stdout if re.search(r':\d+:\d+: error', line)), None)
            if first: lean.terminate()
            if lean.wait() or first:
                said = f'refused in {m}' if first and m.startswith('Proof/') and 'timeout' not in first else f'ERROR in {m}: {first or lean.returncode}'
                break
    print(name, fault, said, flush=True)
    return said


chosen = [n for n in CASES if all(w in n for w in sys.argv[1:])] or sys.exit('no such module')
for n in chosen: visit(f'Proof/Port/{n}')
cases = [(n, f) for n in chosen for f in [None] + CASES[n][1]]
out = list(zip(cases, ThreadPoolExecutor(int(os.environ.get('JOBS', 8))).map(run, cases)))
faults, controls = [said.startswith('refused') for (_, f), said in out if f], [said == 'ACCEPTED' for (_, f), said in out if not f]
print(f'{sum(faults)} of {len(faults)} faults refused, {sum(controls)} of {len(controls)} controls accepted')
sys.exit(not all(faults + controls))
