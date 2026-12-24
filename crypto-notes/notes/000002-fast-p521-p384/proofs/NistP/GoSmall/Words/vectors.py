#!/usr/bin/env python3
"""vectors.py PACKAGE (relative to this directory), after driver.py: writes vectors_ARCH.go, vARCH.jobs and vARCH.stages for the Go text of the fields for vector code.
The constants of pairing are compared by driver.py check; the parts of functions are not trusted."""
import os, re, shutil, subprocess, sys, tempfile
os.chdir(os.path.dirname(os.path.realpath(__file__)))
src = sys.argv[1]
read = lambda f: open(f'{src}/{f}').read()
fn = lambda f, t, n: re.search(r'(?ms)^func \(f \*%s\) %s\(.*?^}\n' % (t, n), read(f))[0]
P = {'384': 2**384 - 2**128 - 2**96 + 2**32 - 1, '521': 2**521 - 1}
tables = lambda bits, c, n: [2 ** ((m + 1) * -(-bits // c) // n - m * -(-bits // c) // n - 1) for m in range(n)]
sizes = lambda c, name, head: sorted({head, 32, *tables(int(c), *map(int, re.search(r'"P-%s/%s": +{dimensions{(\d+), (\d+)}' % (c, name), read('ecdsa.go')).groups()))})
go, jobs, stages, lean = {}, {}, {}, {}
RING = 'fmt ring 1 2^379 2^237 2^95 2^474 2^332 2^190 2^48 2^427 2^285 2^143\n'


def stage(a, name, f, c, ins, outs, line='r = a'):
    stages[a] += f'stage {name} {f}\n  mod p{c}\n' + ''.join(f'  in {x}\n' for x in ins) + ''.join(f'  out {x}\n' for x in outs) + f'  {line}\nend\n'


def job(a, name, text, letters, key=None):
    go[a] += text + '\n'; jobs[a] += f'{name} {key or name} {letters}\n'


below = lambda c, k, at=0: [f'a r64 i{at}x{7 if c == "384" else 9} : ' + ('0..2^64-1x6 0..7' if c == '384' else '0..2^64-1x8 0..4095'), f'bound a 0..{k}*p{c}-1']
nine = lambda c, k: ['r r64 i0x9 : 0..2^64-1', f'bound r 0..{k}*p{c}-1']


def start(a, imports):
    A = 'V' + a
    go[a], jobs[a], lean[a] = f'// Written by vectors.py. Do not edit.\n\npackage fastp\n\n{imports}', '', ''
    stages[a] = f'table v{a}.jobs.fn\nkernel\ncode NistP.GoSmall.Words.{A}Code NistP.GoSmall.Words.{A}.code\nnamespace NistP.GoSmall.Words.{A}\n' + RING


def once(a, c, most):
    job(a, f'once{c}', f'func once{c}(z, x *words) {{ *z = reducer{c}.reduce(x) }}', 'o i')
    if c == '384': job(a, 'once384z', 'func once384z(z *words, x *[7]uint64) {\n\tvar y words\n\tcopy(y[:], x[:])\n\t*z = reducer384.reduce(&y)\n}', 'o i')
    for k in range(2, most + 1): stage(a, f'once{c}_{k}', f'once{c}{"z" * (c == "384")}_c', c, below(c, k), nine(c, k - 1))


def entries(a, form, c, var, l, k, name, head, vec):
    """l limbs in arrays of k words"""
    for n in sizes(c, name, head):
        job(a, f'entry{form}{c}_{n}', f'func entry{form}{c}_{n}(x, y *[{k}]uint64, t *[{2 * l * n}]uint64, digit uint64) {{ {var}.entry(x, y, t[:], uint16(digit)) }}', 'fault x x i w')
    neg = f'code.negate{form}{c}'
    open(f'Entries{form}{c}.lean', 'w').write(f'-- Written by vectors.py. Do not edit.\nimport NistP.GoSmall.Words.V{a}Main\nset_option Elab.async false\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
        f'namespace NistP.GoSmall.Words.V{a}\nopen Isa Trace\n' + ''.join(
        f'\n/-- STATUS: entry gives one out of {n}, with the sign of the digit. -/\ntheorem entry{form}{c}_{n} : ActsOn text job.entry{form}{c}_{n}.sum (Named {l} {k} {n}) (Enters {vec} params{c}.p {k} {2 * l * n}) :=\n'
        f'  enters checked job.entry{form}{c}_{n}.mem (g := code.entry{form}{c}_{n}) (f := code.entry{form}{c}_{n}_fault) (id := {neg}.id) (neg := {neg}) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negate{form}{c}_eval\n'
        for n in sizes(c, name, head)) + f'\nend NistP.GoSmall.Words.V{a}\n')
    lean[a] += f' | "{form.lower()}{c}" => {sizes(c, name, head)}'


with tempfile.TemporaryDirectory() as t:      # the formats of trios have the numbers of limbs that stand below
    shutil.copytree(src, t, dirs_exist_ok=True, ignore=shutil.ignore_patterns('*_test.go', 'testdata'))
    open(t + '/z_test.go', 'w').write('package fastp\nimport "testing"\nfunc TestTrios(t *testing.T) {\n\tfor s := range uint64(2) {\n\t\tif trios384(s).limbs != 8 || trios521(s).limbs != 9 {\n\t\t\tt.Fail()\n\t\t}\n\t}\n}\n')
    subprocess.run('GOARCH=arm64 go test -exec qemu-aarch64 -count=1 .', shell=True, cwd=t, check=True, capture_output=True)
# amd64: planes
a = 'amd64'; start(a, 'import "math/bits"\n\n')
go[a] += fn('planes.go', 'format', 'merge').replace(' merge(', ' carried(').replace('f.p.reduce(&w)', 'w')
for c, l, f, fresh, loose, mask in (('384', 8, 'r48', '0..9*2^45x8', '0..3*2^48-1x8', '0..2^48-1x8'), ('521', 11, 'ring', '0..2^48+2^13x4 0..2^47+2^13x7', '0..2^49-2x4 0..2^48-2x7', '0..2^48-1x4 0..2^47-1x7')):
    once(a, c, 4)
    job(a, f'splitPlanes{c}', '', 'x i', f'format.split@planes{c}')
    job(a, f'carriedPlanes{c}', f'func carriedPlanes{c}(z *words, x *[11]uint64) {{ l := *x; *z = planes{c}.carried(&l) }}', 'o i')
    job(a, f'mergePlanes{c}', '', 'o x', f'format.merge@planes{c}')
    job(a, f'negatePlanes{c}', f'func negatePlanes{c}(z, x *[{l}]uint64, sign uint64) {{\n\tfor k, b := range planes{c}.bias[:{l}] {{\n\t\tz[k] = x[k]^sign + (b+1)&sign\n\t}}\n}}', 'o i w')
    entries(a, 'Planes', c, f'planes{c}', l, 11, 'ifma', 8, f'(planes {str(c == "521").lower()})')
    stage(a, f'splitPlanes{c}', f'splitPlanes{c}', c, ['a r64 i11x6'] if c == '384' else below(c, 1, 11), [f'r {f} i0x{l} : {mask}'])
    stage(a, f'carriedPlanes{c}', f'carriedPlanes{c}', c, [f'a {f} i0x{l} : {loose}'], nine(c, 2))
    stage(a, f'negatePlanes{c}', f'negatePlanes{c}', c, [f'a {f} i0x{l} : {fresh}', f's mask i{l}'], [f'r {f} i0x{l} : {loose}'], 'r = sel(s, 0 - a, a)')
# amd64: pairs
m = fn('avx2_amd64.go', 'pairing', 'merge')
go[a] += m[:m.index('\tfor range 3')].replace(' merge(l *[10]uint64)', ' summed(l *[20]int64)').replace('for j, pair := range l[:f.planes]', 'for j := range f.planes').replace('int64(int32(pair>>(32*h)))', 'l[k]') + '\treturn w\n}\n'
for c, l, w in ('384', 8, 24), ('521', 10, 26):
    two = [2 * (P[c] >> w * k & (2**w - 1 if k < 2 * l - 1 else 2**64 - 1)) for k in range(2 * l)]
    go[a] += f'var pairs{c} = pairing{{p: &reducer{c}, planes: {l}, width: {w}, halved: {str(c == "521").lower()}, twoP: [20]int64{{{", ".join(map(str, two))}}}}}\n'
    job(a, f'limbs{c}', f'func limbs{c}(z *[{2 * l}]int64, w *words) {{\n\tfor k := range z {{\n\t\tz[k] = pairs{c}.limb(w, k)\n\t}}\n}}', 'o i')
    job(a, f'pack{c}', f'func pack{c}(z *[{l}]uint64, x *[{2 * l}]int64) {{\n\tfor j := range z {{\n\t\tz[j] = uint64(x[j] | x[j+{l}]<<32)\n\t}}\n}}', 'o i')
    job(a, f'unpack{c}', f'func unpack{c}(z *[20]int64, x *[10]uint64) {{\n\tfor k := range z {{\n\t\tz[k] = int64(int32(x[k%{l}] >> (32 * (k / {l} % 2))))\n\t}}\n}}', 'o i')
    if c == '521':
        job(a, 'half521', 'func half521(z, x *words) { *z = *x; z.halve(&reducer521.m) }', 'o i')
        job(a, 'twice521', 'func twice521(z, x *words) { z.add(x, x) }', 'o i')
        stage(a, 'half521', 'half521', c, below(c, 1), ['r r64*2 i0x9 : 0..2^64-1', 'bound r 0..p521-1'])
        stage(a, 'twice521', 'twice521', c, below(c, 1), nine(c, 2), 'r = 2 a')
    job(a, f'splitPairs{c}', '', 'x i', f'pairing.split@pairs{c}')
    job(a, f'summed{c}', '', 'o i', f'pairing.summed@pairs{c}')
    job(a, f'mergePairs{c}', '', 'o i', f'pairing.merge@pairs{c}')
    job(a, f'negatePairs{c}', f'func negatePairs{c}(z, x *[{l}]uint64, sign uint64) {{\n\tfor j := range z {{\n\t\tw := x[j] ^ sign\n\t\tz[j] = uint64(uint32(w-sign)) | (w>>32-sign)<<32\n\t}}\n}}', 'o i w')
    entries(a, 'Pairs', c, f'pairs{c}', l, 10, 'avx2', 4, f'(Trace.pairs {str(c == "521").lower()})')
    top = w + (c == '521')
    stage(a, f'limbs{c}', f'limbs{c}', c, below(c, 1), [f'r r{w} i0x{2 * l} : 0..2^{w}-1x{2 * l - 1} 0..2^{top}-1'])
    stage(a, f'summed{c}', f'summed{c}', c, [f'a r{w} i0x{2 * l} : -2^{w}-2^20..2^{w}+2^20x{2 * l - 1} -2^{top}-2^20..2^{top}+2^20'], nine(c, 4))
TEST = """package fastp
import ("crypto/elliptic"; "testing")
func TestWoven(t *testing.T) {
	for _, c := range []elliptic.Curve{elliptic.P384(), elliptic.P521()} {
		k, _ := GenerateKey(c)
		k.SignRaw([]byte{1})
		q, _ := k.PublicKey().ECDH()
		k.ECDH(q)
		p, _ := NewPeer(q)
		k.ECDHWith(p)
	}
}
"""
with tempfile.TemporaryDirectory() as t:      # the calls of woven in a run
    shutil.copytree(src, t, dirs_exist_ok=True, ignore=shutil.ignore_patterns('*_test.go', 'testdata'))
    text = re.sub(r'(func \(f \*pairs\) woven\(.*\n)', r'\1\tprint("woven ", f.planes, " ", x, " ", y)\n\tfor _, o := range from {\n\t\tprint(" ", o)\n\t}\n\tprintln()\n', read('avx2_amd64.go'))
    open(t + '/avx2_amd64.go', 'w').write(text); open(t + '/z_test.go', 'w').write(TEST)
    out = subprocess.run('GODEBUG=cpu.avx512f=off go test -count=1 -v . 2>&1', shell=True, cwd=t, capture_output=True, text=True, check=True).stdout
woven = sorted({(int(l), int(x), int(y), tuple(map(int, o.split()))) for l, x, y, o in re.findall(r'woven (\d+) (\d+) (\d+) (.*)', out)})
text = ''
for l, x, y, o in woven:
    c, n = {8: '384', 10: '521'}[l], len(o)
    name = f'woven{c}_{x}_{y}_{n}'
    go[a] += f'var order_{name} = [{n}]uint16{{{", ".join(map(str, o))}}}\n'
    job(a, name, f'func (f *pairs) {name}(t *[{2 * l * n}]uint64) {{ f.woven(t[:], {x}, {y}, order_{name}[:]) }}', 'i o', f'pairs.{name}@pairs{c}')
    text += (f'\ntheorem {name}_eval (F w) : Weaves (Trace.pairs {str(l == 10).lower()}) {x} {y} {list(o)} w (code.{name}.eval F w) := weaves_sound rfl (by kernel_decide) F w'
             f'\n/-- STATUS: woven copies the points of the space into the table in the given order. -/\ntheorem {name} : Acts text job.{name}.sum (Weaves (Trace.pairs {str(l == 10).lower()}) {x} {y} {list(o)}) :=\n'
             f'  Acts.of checked job.{name}.mem fun F hF x => by rw [hF _ code.{name} rfl]; exact {name}_eval F x\n')
for c, l in ('384', 8), ('521', 10):
    V = f'(Trace.pairs {str(l == 10).lower()})'
    text += (f'\ntheorem woven{c} : ∀ e ∈ wovenCalls, e.1 = {l} → ∃ u, Acts text u (Weaves {V} e.2.1 e.2.2.1 e.2.2.2) ∧ {{ u with id := 0, fault := none }} = wovenSum "{c}" e := by\n'
             '  simp only [wovenCalls, List.forall_mem_cons]\n  exact ⟨' + ''.join(f'fun _ => ⟨_, woven{c}_{x}_{y}_{len(o)}, by decide +kernel⟩, ' if k == l else 'nofun, ' for k, x, y, o in woven) + 'nofun⟩\n'
             f'theorem weaves{c} : ∀ e ∈ wovenCalls, e.1 = {l} → ∀ w, ∃ r, Weaves {V} e.2.1 e.2.2.1 e.2.2.2 w r := by\n  simp only [wovenCalls, List.forall_mem_cons]\n  exact ⟨'
             + ''.join(f'fun _ w => ⟨_, woven{c}_{x}_{y}_{len(o)}_eval default w⟩, ' if k == l else 'nofun, ' for k, x, y, o in woven) + 'nofun⟩\n')
open('Woven.lean', 'w').write('-- Written by vectors.py. Do not edit.\nimport NistP.GoSmall.Words.Vamd64Main\nimport NistP.GoSmall.Words.VectorSizes\nset_option Elab.async false\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
    f'namespace NistP.GoSmall.Words.Vamd64\nopen Isa\n{text}\nend NistP.GoSmall.Words.Vamd64\n')
# arm64: trios
a = 'arm64'; start(a, '')
m = fn('trios_arm64.go', 'trioFormat', 'merge')
go[a] += re.sub(r'(?s)\tfor range 3 .*?\t}\n', '', m).replace(' merge(', ' carried(')
once(a, '384', 4)
for c, l, f, r in ('384', 8, 'r48', '-2^48-2^44..2^48+2^44x8'), ('521', 9, 'r58', '-2^57-2^7..2^57+2^7x8 -2^56-2^7..2^56+2^7'):
    go[a] += f'var trio{c} = trioFormat{{limbs: {l}}}\n'
    job(a, f'splitTrios{c}', '', 'x i', f'trioFormat.split@trio{c}')
    job(a, f'carriedTrios{c}', f'func carriedTrios{c}(z *words, x *[9]uint64) {{ l := *x; *z = trio{c}.carried(&l) }}', 'o i')
    job(a, f'mergeTrios{c}', '', 'o x', f'trioFormat.merge@trio{c}')
    job(a, f'negateTrios{c}', f'func negateTrios{c}(z, x *[{l}]uint64, sign uint64) {{\n\tfor k := range z {{\n\t\tz[k] = (x[k] ^ sign) - sign\n\t}}\n}}', 'o i w')
    entries(a, 'Trios', c, f'trio{c}', l, 9, 'neon', 4, f'trios{c}')
    stage(a, f'splitTrios{c}', f'splitTrios{c}', c, ['a r64 i9x6'] if c == '384' else below(c, 1, 9), [f'r {f} i0x{l} : ' + ('-1..2^48-1x8' if c == '384' else r)])
    stage(a, f'carriedTrios{c}', f'carriedTrios{c}', c, [f'a {f} i0x{l} : {r}'], nine(c, 4 if c == '384' else 1))
    stage(a, f'negateTrios{c}', f'negateTrios{c}', c, [f'a {f} i0x{l} : {r}', f's mask i{l}'], [f'r {f} i0x{l} : {r}'], 'r = sel(s, 0 - a, a)')
for a in go:
    open(f'vectors_{a}.go', 'w').write(go[a]); open(f'v{a}.jobs', 'w').write(jobs[a]); open(f'v{a}.stages', 'w').write(stages[a])
open('VectorSizes.lean', 'w').write('-- Written by vectors.py. Do not edit.\nnamespace NistP.GoSmall.Words\n/-- The numbers of entries of public tables. -/\ndef tableSizes : String → List Nat' + ''.join(lean.values()) + ' | _ => []\n/-- The calls of woven: planes, first x, first y, the point for each entry. -/\ndef wovenCalls : List (Nat × Nat × Nat × List Nat) := ' + str([(l, x, y, list(o)) for l, x, y, o in woven]) + '\nend NistP.GoSmall.Words\n')
