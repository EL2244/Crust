#!/usr/bin/env python3
"""record.py (in the Lean package, after a build): a second reading.  Runs a copy of the package in which each primitive prints its call, and looks for
the same calls along a path of the tree that Check/SsaRun.lean gives.  Each run has to succeed; the drivers that TestRecord does not name are not compared."""
import os, re, shutil, subprocess, sys, tempfile
here = os.path.dirname(os.path.realpath(__file__))
out = os.path.realpath('.lake/calls'); shutil.rmtree(out, ignore_errors=True); os.makedirs(out, exist_ok=True)
PLACES = re.compile(r'element\d+\.(mul|sqr|add|sub|setWords|words|put|pick|scan|negate)')
NAMES = re.compile(r'words\.(setBytes|fillBytes|add|sub|isZero|halve|setLimbs)|limbs\.setWords|modulus\.(inRange|mul|inverseGeneric|inverseByUnits|reduce)|curve\.leftmost|shape\.digits|touch|(format|pairing|trioFormat)\.(split|merge|entry)|pairs\.woven')
forms = sorted(f[:-5] for f in os.listdir(here + '/Ssa'))
TEST = r'''package fastp

import (
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"fmt"
	"os"
	"strings"
	"testing"
	"unsafe"
)

type region struct{ from, to uintptr }

var (
	regions []region
	seen    map[int]int
	log     strings.Builder
	depth   = 1
	keep    []any
)

func reg[T ~[]E, E any](s T) T {
	p := uintptr(unsafe.Pointer(unsafe.SliceData(s)))
	regions, keep = append(regions, region{p, p + uintptr(len(s))*unsafe.Sizeof(s[0])}), append(keep, s)
	return s
}

func regSpace[T any](f *T) *T { reg(unsafe.Slice(f, 1)); return f }

type whole struct{ p unsafe.Pointer }

func where(p unsafe.Pointer) string {
	for i, r := range regions {
		if a := uintptr(p); r.from <= a && a < r.to {
			if _, ok := seen[i]; !ok {
				seen[i] = len(seen)
			}
			return fmt.Sprintf(" %d:%d", seen[i], (a-r.from)/8)
		}
	}
	return " ?"
}

func rec(name string, args ...any) func() {
	if depth++; depth == 1 {
		log.WriteString(name)
		for _, a := range args {
			switch x := a.(type) {
			case *element384:
				log.WriteString(where(unsafe.Pointer(x)))
			case *element521:
				log.WriteString(where(unsafe.Pointer(x)))
			case whole:
				log.WriteString(strings.Split(where(x.p), ":")[0])
			case *uint64:
				log.WriteString(where(unsafe.Pointer(x)))
			case []uint64:
				log.WriteString(where(unsafe.Pointer(&x[0])))
			case int, uint64:
				fmt.Fprint(&log, " ", x)
			}
		}
		log.WriteString("\n")
	}
	return func() { depth-- }
}

type recHash struct{ savedHash }

func (h recHash) Reset()                                { defer rec("hashReset")(); h.savedHash.Reset() }
func (h recHash) Write(b []byte) (int, error)           { defer rec("hashWrite", len(b))(); return h.savedHash.Write(b) }
func (h recHash) AppendBinary(b []byte) ([]byte, error) { defer rec("hashSave")(); return h.savedHash.AppendBinary(b) }
func (h recHash) UnmarshalBinary(b []byte) error        { defer rec("hashLoad")(); return h.savedHash.UnmarshalBinary(b) }

func must[T any](x T, err error) T {
	if err != nil {
		panic(err)
	}
	return x
}

func yes(ok bool) {
	if !ok {
		panic("refused")
	}
}

func TestRecord(t *testing.T) {
	form(os.Getenv("FORM"))
	for _, ec := range []elliptic.Curve{elliptic.P384(), elliptic.P521()} {
		c, _ := curveOf(ec)
		key := must(ecdsa.GenerateKey(ec, rand.Reader))
		k := must(NewPrivateKey(key))
		q := must(key.PublicKey.Bytes())
		digest := make([]byte, 48)
		digest[9] = 1
		sig := must(k.SignRaw(digest))
		e := c.digest(digest)
		run := func(name string, f func()) {
			f()
			log.Reset()
			seen, depth = map[int]int{}, 0
			f()
			depth = 1
			os.WriteFile(os.Getenv("OUT")+"/P"+ec.Params().Name[2:]+os.Getenv("FORM")+"."+name+".go.calls", []byte(log.String()), 0o644)
		}
		d := k.Bytes()
		held := func() { var x words; new(limbs).setWords(x.setBytes(d)) } // as the drivers make keys
		first := func() { g := generator{h: newHash(c.hash)}; g.setKey(); g.wipe() } // and the first states
		dh := must(key.PublicKey.ECDH())
		for name, s := range map[string]*shape{"public": c.public, "secret": c.secret} {
			run(name+"Comb", func() { c.newComb(s, q, nil) })
		}
		run("peerComb", func() { c.newComb(c.secret, q, &words{7}) })
		for name, s := range map[string]*shape{"public": c.publicOnce, "secret": c.secretOnce} {
			run(name+"OnceComb", func() { w := s.work.Get().(*work); yes(c.seen(w, q, &words{7})); w.get(2); w.get(3); w.get(4); w.get(5); s.work.Put(w) })
		}
		kept := must(NewPublicKey(&key.PublicKey))
		peer := must(NewPeer(dh))
		run("verify", func() { yes(kept.VerifyRaw(digest, sig)) })
		run("verifyOnce", func() { yes(VerifyBytes(ec, q, digest, sig)) })
		run("ecdhKept", func() { held(); must(k.ECDHWith(peer)) })
		run("ecdhOnce", func() { held(); must(k.ECDHBytes(q)) })
		run("sign", func() { w := c.secret.work.Get().(*work); n := e; new(limbs).setWords(&e); must(k.signWith(w, c.secret.base(), &n, &e, make([]byte, 2*c.size))); c.secret.work.Put(w) })
		run("wholeSign", func() { k := must(ParsePrivateKey(ec, d)); first(); must(k.SignRaw(digest)) })
		run("wholeEcdhOnce", func() { must(must(ParsePrivateKey(ec, d)).ECDH(dh)) })
		run("wholeEcdhBytes", func() { must(must(ParsePrivateKey(ec, d)).ECDHBytes(q)) })
		run("wholeVerify", func() { yes(must(NewPublicKey(&key.PublicKey)).VerifyRaw(digest, sig)) })
		run("wholeEcdh", func() { must(must(ParsePrivateKey(ec, d)).ECDHWith(must(NewPeer(dh)))) })
		run("wholePublic", func() { must(ParsePrivateKey(ec, d)).PublicKey() })
		run("wholePoint", func() { must(ParsePrivateKey(ec, d)).PublicKeyBytes() })
		run("point", func() { held(); k.makePoint() })
		run("wholeVerifyOnce", func() { yes(VerifyRaw(&key.PublicKey, digest, sig)) })
		g := &generator{h: newHash(c.hash)}
		run("nonce", func() {
			held()
			first()
			g.nonce(new(words), k, &e, make([]byte, 32))
		})
		run("copied", func() { k := must(NewPrivateKey(key)); k.Bytes(); first(); new(words).setLimbs(&k.d); g.nonce(new(words), k, &e, make([]byte, 32)) })
		run("generate", func() { k := must(GenerateKey(ec)); k.Bytes(); first(); new(words).setLimbs(&k.d); g.nonce(new(words), k, &e, make([]byte, 32)) })
	}
}
'''
def instrument(m):
    recv, rtype, name, params = m[2], m[3], m[4], m[5]
    full = (rtype + '.' if rtype else '') + name
    if NAMES.fullmatch(full): return m[0] + f' defer rec("{full}")();'
    if not PLACES.fullmatch(full): return m[0]
    names = [p.split()[0] for p in params.split(',') if p.strip() and not p.endswith(' uint64')]
    return m[0] + f' defer rec("{full}", {", ".join([recv] + names)})();'
with tempfile.TemporaryDirectory() as t:
    shutil.copytree(here + '/../../../../go', t + '/s')
    for f in os.listdir(t + '/s'):
        if f.endswith('_test.go'): os.remove(f'{t}/s/{f}')
        elif f.endswith('.go'):
            s = open(f'{t}/s/{f}').read()
            s = re.sub(r'^func (\((\w+) \*?(\w+)\) )?(\w+)\(([^)]*)\)[^{\n]*\{', instrument, s, flags=re.M)
            s = re.sub(r'make\((field\d+, [^)]*|\[\]uint64, [^)]*)\)', r'reg(\g<0>)', s)
            s = re.sub(r'return (&(planes|pairs|trios)\{.*\})', r'return regSpace(\1)', s)
            s = re.sub(r'return (sha512\.New\d*\(\)\.\(savedHash\))', r'rec("hashReset")(); return &recHash{\1}', s)
            for unit, params in re.findall(r'^func (\w+)\(((?:w \*\w*[sS]pace|[\w, ]+ \*element384|z, t \*uint64)[^)]*)\)$', s, flags=re.M):      # the units in assembly
                names = [p.split()[0] for p in params.split(',')]
                shown = ['whole{unsafe.Pointer(w)}' if x == 'w' else x for x in names if x != 'pace']
                s = re.sub(rf'(?<!func )(?<![.\w]){unit}\b(?=[,(}}\n])', unit + 'Rec', s)
                s += f'\nfunc {unit}Rec({params}) {{ defer rec("{unit}", {", ".join(shown)})(); {unit}({", ".join(names)}) }}\n'
                if '"unsafe"' not in s and names[0] == 'w': s = s.replace('package fastp\n', 'package fastp\nimport "unsafe"\n', 1)
            open(f'{t}/s/{f}', 'w').write(s)
    open(t + '/s/record_test.go', 'w').write(TEST)
    for x in '_amd64', '_arm64': shutil.copy(f'{here}/dump{x}_test.go.txt', f'{t}/s/dump{x}_test.go')
    open(t + '/s/choose_test.go', 'w').write('package fastp\nimport "slices"\n' + re.search(r'(?s)func choose.*?\n}\n', open(here + '/dump_test.go.txt').read())[0])
    for form in sorted({x[4:] for x in forms}):
        arm = form in ('Trios', 'Six')
        subprocess.run(f'GOGC=off GOMAXPROCS=1 QEMU_CPU=max,sve=off,sme=off go test -vet=off {"-exec qemu-aarch64" * arm} -count=1 -run TestRecord .', shell=True, cwd=t + '/s', check=True, env=dict(os.environ, OUT=out, FORM=form, GOARCH='arm64' if arm else 'amd64'))
for f in os.listdir(out):
    if f.split('.')[0] not in forms: os.remove(f'{out}/{f}')
open('.lake/record.lean', 'w').write(''.join(f'import NistP.GoSmall.Trace.Ssa.{x}\n' for x in forms) + r'''import NistP.GoSmall.Check.SsaTry
import NistP.GoSmall.Check.TraceFields
open NistP.GoSmall.Trace
def paths : Tree → List (List Call)
  | .ret c _ => [c]
  | .fork c _ a b => (paths a ++ paths b).map (c ++ ·)
  | .more => []
def shown' (F : Forms) (calls : List Call) : String := Id.run do
  let mut (regions, seen, out) := ((#[] : Array (Nat × Nat)), (#[] : Array (Sum Nat Nat)), "")
  let mut made : List (Nat × Nat) := []      -- tables, with their first cells
  for c in calls do
    if let (true, [.cells a n]) := (c.name == "make" || c.name == "pooled", c.args) then
      regions := regions.push (a, a + n)
    if let (true, .cells a _ :: _) := (c.name.endsWith " done", c.args) then made := (c.first, a) :: made
    unless c.kind matches .prim do continue
    if ["lent", "length", "len", "cut", "==", "!=", "&", "|", "^", ">>", "<<", "+", "uint64", "-uint64", "uint8", "word", "byte"].contains c.name || c.name.endsWith " done" then continue
    out := out ++ c.name
    if c.name == "hashWrite" then if let .items n := c.args[1]! then out := out ++ s!" {n}"
    let space := ((F.vec.units ++ ["scan"]).map (· ++ F.vec.suffix)).contains c.name && F.vec.planes != 0
    let unit := space || c.name.endsWith "Words" && !c.name.contains '.' || c.name == "scanThree"
    if c.name.startsWith "element" || unit then
      let mut skip := 0
      for (x, i) in (if space then c.args.dropWhile (· matches .items _) else c.args).zipIdx do
        if skip > 0 then skip := skip - 1; continue
        let (key, off) ← match x with
          | .cell a | .cells a _ => if space && 0 < i then continue else let k := regions.findIdx fun r => r.1 ≤ a && a < r.2; pure (Sum.inl k, a - regions[k]!.1)
          | .tab h o _ => pure (((made.lookup h).map fun a => Sum.inl (regions.findIdx fun r => r.1 ≤ a && a < r.2)).getD (.inr h), o)
          | .int n => out := out ++ s!" {n}"; continue
          | .const n => do
            if unit then out := out ++ s!" {n}"
            continue
          | .items n => skip := n; continue
          | _ => continue
        unless seen.contains key do seen := seen.push key
        out := out ++ if space && i == 0 then s!" {seen.idxOf key}" else s!" {seen.idxOf key}:{off}"
    out := out ++ "\n"
  out
#eval show IO Unit from do
  for (name, P, F) in [''' + ', '.join(f'("{x}", {x}.package, {x}.forms)' for x in forms) + r'''] do
    for e in [''' + ', '.join(sorted({'"%s"' % f.split('.')[1] for f in os.listdir(out)})) + r'''] do
      let .ok (t, _) := Ssa.tryRun (Ssa.link F.prims false P) (Ssa.start P ("main_" ++ e)) 20 | IO.println s!"{name} {e}: not read"; continue
      let b ← IO.FS.readFile s!".lake/calls/{name}.{e}.go.calls"
      let found := (paths t).map (shown' F)
      let first (a : String) := ((a.splitOn "\n").zip (b.splitOn "\n")).zipIdx.find? fun x => x.1.1 != x.1.2
      IO.println s!"{name} {e}: {(b.splitOn "\n").length - 1} calls, {if found.contains b then "the same" else s!"differ: {found.map first}"}"
''')
r = subprocess.run(['lake', 'lean', '.lake/record.lean'], capture_output=True, text=True)
lines = re.findall(r'^P\d+\w+ \w+: .*', r.stdout, re.M)
print('\n'.join(lines) or r.stdout)
sys.exit(r.returncode or len(lines) != len(os.listdir(out)) or any('the same' not in l or ': 0 calls' in l for l in lines))
