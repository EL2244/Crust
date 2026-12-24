#!/usr/bin/env python3
"""driver.py PACKAGE: writes driver.go, the constants of the package as literals and calls with fixed lengths; then has Go compile it
beside the package and compare the constants with what the package computes.  driver.py PACKAGE check: only the last."""
import glob, os, re, shutil, subprocess, sys, tempfile
here, src = os.path.dirname(os.path.realpath(__file__)), sys.argv[1]
C = ('384', '521')
# the shapes of all configs, whatever they are built for: name -> curve, columns, count, secret
SHAPES = {}
curve = lambda c, name: f'newCurve(elliptic.P{c}(), nil, crypto.SHA512, []config{{{{name: "{name}", newField: newField{c}}}}})'
for c, name, a in re.findall(r'"P-(384|521)/(\w+)": +{(.*)},', open(src + '/ecdsa.go').read()):
    for kind, (cols, n) in zip(('public', 'secret', 'publicOnce', 'secretOnce'), re.findall(r'{(\d+), (\d+)}', a) + [(-(-int(c) // 6), 1)] * 2):
        SHAPES[f'{kind[:6]}{c}x{cols}x{n}'] = f'{curve(c, name)}.{kind}'
LIVE = {f'{k}{c}{w}': f'*{curve(c, name)}.{k}' for w, name in (('m', 'go'),) for c in C for k in 'pn'}

# the moduli of the configs with assembly on amd64, each with the state from which its inversions start
UNITS = {f'{k}{c}{w}': (f'newCurve(elliptic.P{c}(), nil, p{c}().hash, configs{c}[:1+slices.IndexFunc(configs{c}, func(c config) bool {{ return c.name == "{name}" }})]).{k}', f) for w, name, f in (('i', 'ifma', 'first'), ('a', 'avx2', 'first30')) for c in C for k in 'pn'}


def go(files, run, arm=False):
    with tempfile.TemporaryDirectory() as t:
        shutil.copytree(src, t, dirs_exist_ok=True, ignore=shutil.ignore_patterns('*_test.go', '.git', 'testdata'))
        for n, s in files.items(): open(f'{t}/{n}', 'w').write(s)
        r = subprocess.run(['go', 'test', '-count=1', '-v', '-run', run, '.'] + ['-exec', 'qemu-aarch64 -cpu max'] * arm, cwd=t, env={**os.environ, **({'GOARCH': 'arm64', 'CGO_ENABLED': '0'} if arm else {})}, capture_output=True, text=True)
        if r.returncode: sys.exit(r.stdout + r.stderr)
        return r.stdout


head = 'package fastp\n\nimport (\n\t"crypto"\n\t"crypto/elliptic"\n\t"fmt"\n\t"reflect"\n\t"slices"\n\t"strings"\n\t"testing"\n)\n\nvar _ crypto.Hash\n\n' + '''// lit writes all that the reader takes for words: no such field is left out.
func lit(v reflect.Value) string {
	t, l := v.Type(), []string{}
	if t.PkgPath() != "" && t.PkgPath() != "fastp" {
		return ""
	}
	switch t.Kind() {
	case reflect.Int, reflect.Int64:
		return fmt.Sprint(v.Int())
	case reflect.Uint, reflect.Uint64, reflect.Uintptr:
		return fmt.Sprintf("%#x", v.Uint())
	case reflect.Array, reflect.Slice:
		for i := range v.Len() {
			l = append(l, lit(v.Index(i)))
		}
	case reflect.Struct:
		for i := range v.NumField() {
			if s := lit(v.Field(i)); s != "" && t.Field(i).Name != "pace" {
				l = append(l, t.Field(i).Name+": "+s)
			}
		}
	}
	if len(l) == 0 || l[0] == "" {
		return ""
	}
	return strings.ReplaceAll(t.String(), "fastp.", "") + "{" + strings.Join(l, ", ") + "}"
}
var _ = slices.Max[[]int]

func of(p any) string { return lit(reflect.ValueOf(p).Elem()) }
'''
WORDS = {**SHAPES, **{f'curve{c}': f'p{c}()' for c in C}, **{f'planes{c}': f'format{c}' for c in C}}
PAIRS = ''.join(f'\tif f, g := configs{c}[slices.IndexFunc(configs{c}, func(x config) bool {{ return x.name == "avx2" }})].newField(8).(*pairs).pairing, pairs{c}; '
    f'*f.p != reducer{c} || f.planes != g.planes || f.width != g.width || f.halved != g.halved || f.twoP != g.twoP {{\n\t\tt.Error("pairs{c}")\n\t}}\n' for c in C)
if len(sys.argv) == 2:
    p = ''.join(f'\tfmt.Printf("var {k} = %#v\\n", {v})\n' for k, v in LIVE.items())
    p += ''.join(f'\tfmt.Println("var {k} =", of({v}))\n' for k, v in WORDS.items())
    out = [l.replace('fastp.', '') for l in go({'z_test.go': head + 'func TestPrint(t *testing.T) {\n' + p + '}\n'}, 'TestPrint').split('\n') if l.startswith('var ')]
    out = [re.sub(r', units:false.*', '}', l) for l in out]      # zero, as the comparison shows
    out = [re.sub(r'^(var curve(\d+) .*)}$', r'\1, n: &n\2m}', l) for l in out]
    out += [f'var reducer{c} = modulus{{m: ' + re.search(rf'var p{c}m = modulus{{m:(.*?}})', '\n'.join(out))[1] + '}' for c in C]
    text = '// Written by driver.py. Do not edit.\n\npackage fastp\n\n' + '\n'.join(out) + '\n\n' + open(here + '/calls.go.txt').read()
    for k in SHAPES:
        c, n = map(int, re.search(k + r' = shape{columns: (\d+), teeth: \d+, count: (\d+)', text).groups())
        text += ''.join(f'func digits_{k}_{m}(d *[{c}]uint16, u *words) {{ {k}.digits(d[:], u, {m}, {str(k[0] == "s").lower()}) }}\n' for m in range(n))
    for c in C:
        text += ''.join(f'func leftmost{c}_{n}(e *words, b *[{n}]byte) {{ curve{c}.leftmost(e, b[:]) }}\n' for n in range(1, 129))
    open(here + '/driver.go', 'w').write(text)
    p = ''.join(f'\tfmt.Println("var {k} =", strings.TrimSuffix(of({v}), "}}")+", {f}: &{k}First, {"first30" if f == "first" else "first"}: nil}}")\n\tfmt.Println("var {k}First =", of({v}.{f}))\n' for k, (v, f) in UNITS.items())
    out = [l for l in go({'z_test.go': head + 'func TestPrint(t *testing.T) {\n' + p + '}\n'}, 'TestPrint').split('\n') if l.startswith('var ')]
    calls = lambda l: ''.join(f'func units{x}_{k}(z, x *words) {{ *z = {k}.inverseByUnits(x, {b}) }}\n' for k in l for x, b in (('', 'false'), ('Public', 'true')))
    for a, s in ('amd64', '\n'.join(out) + '\n\n' + calls(UNITS)), ('arm64', calls(LIVE)):
        open(f'{here}/units/{a}.go', 'w').write('// Written by driver.py. Do not edit.\n\npackage fastp\n\n' + s + 'func lane(s *division) (z words) { s.d(&z); return z }\n' * (a == 'amd64'))
t = ''.join(f'\tif {k} != {v} {{\n\t\tt.Error("{k}")\n\t}}\n' for k, v in LIVE.items())
t += ''.join(f'\tif s := {v}; s.columns != {k}.columns || s.teeth != {k}.teeth || s.count != {k}.count {{\n\t\tt.Error("{k}")\n\t}}\n' for k, v in SHAPES.items())
t += ''.join(f'\tif c := p{c}(); c.size != curve{c}.size || c.bits != curve{c}.bits {{\n\t\tt.Error("{c}")\n\t}}\n' for c in C)
t += ''.join(f'\tif f, g := format{c}, planes{c}; f.p != g.p || f.p != reducer{c} || fmt.Sprint(f.at, f.order, f.fold, f.mask, f.bias) != fmt.Sprint(g.at, g.order, g.fold, g.mask, g.bias) {{\n\t\tt.Error("format{c}")\n\t}}\n' for c in C)
t += ''.join(f'\tif m := {v}; of(m) != of(&{k}) || of(m.{f}) != of({k}.{f}) || (m.first == nil) != ({k}.first == nil) || (m.first30 == nil) != ({k}.first30 == nil) {{\n\t\tt.Error("{k}")\n\t}}\n' for k, (v, f) in UNITS.items())
t += ''.join(f'\tif m, g := *{v}, {k[:4]}m; func() bool {{ m.passes, m.units, m.first, m.first30 = g.passes, g.units, g.first, g.first30; return m != g }}() {{\n\t\tt.Error("{k}")\n\t}}\n' for k, (v, f) in UNITS.items())      # else as in Go
t += ''.join(f'\tif !reflect.DeepEqual(p{c}().{k}, newCurve(elliptic.P{c}(), nil, p{c}().hash, configs{c}).{k}) {{\n\t\tt.Error("{k}{c}")\n\t}}\n' for c in C for k in 'pn')
go({'units_amd64.go': open(here + '/units/amd64.go').read(), **{os.path.basename(f): open(f).read() for f in glob.glob(here + '/*.go') if 'parts' not in f and 'arm64' not in f}, 'z_test.go': head + 'func TestSame(t *testing.T) {\n\tfmt.Println()\n' + t + PAIRS * os.path.exists(here + '/vectors_amd64.go') + '}\n'}, 'TestSame')
t = ''.join(f'\tfor i := range configs{c} {{\n\t\tm, live := *newCurve(elliptic.P{c}(), nil, p{c}().hash, configs{c}[:i+1]).{k}, *p{c}().{k}\n\t\tif m.units, live.units = false, false; m != {k}{c}m || m != live {{\n\t\t\tt.Error(i)\n\t\t}}\n\t}}\n' for c in C for k in 'pn')
go({'driver.go': re.sub(r'(?m)^(?!package |var [pn]\d+m ).*', '', open(here + '/driver.go').read()),      # on arm64 all configs have the same moduli
    'z_test.go': 'package fastp\n\nimport (\n\t"crypto/elliptic"\n\t"testing"\n)\n\nfunc TestSame(t *testing.T) {\n' + t + '}\n'}, 'TestSame', True)
print('the constants agree')
