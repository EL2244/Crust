#!/usr/bin/env python3
"""faults.py [WORD..] (under lake env, in the Lean package, after a build): plants one fault at a time in the executable specification, in Link or in a definition of
note 000014, in a copy.  The changed module has to compile, without its test vectors, and a theorem has to fail, in this folder or in what it imports.  The first case changes nothing
and has to pass.  With WORDs, only the cases that contain one."""
import concurrent.futures, glob, os, re, subprocess, sys, tempfile
sys.path.insert(0, 'tools-machine'); import refusal; from fresh import NOTES, home
CASES = [l.split('|') for l in r'''
NistP.Protocol.Standards.Link|namespace NistP.Tie|namespace NistP.Tie
NistP.Protocol.Standards.Link|m.map (·.toBitVec)|m.reverse.map (·.toBitVec)
NistP.Protocol.Standards.Link|x < 2 ^ (8 * len) then ofLib (integerToOctets x len h)|x < 2 ^ (8 * len) then ofLib (integerToOctets x len h).reverse
NistP.Protocol.Standards.Link|P384 params384|P384 params521
NistP.Protocol.Standards.Link|Sha 48 Fips180.SHA384|Sha 48 Fips180.SHA512
NistP.Protocol.Standards.Link|.drop 1)|.drop 0)
NistP.Protocol.Standards.Link|(0x04 :: toLib m)|(0x03 :: toLib m)
NistP.Protocol.Standards.Link|(.invalid, zeros len)|(.infinity, zeros len)
NistP.Protocol.Standards.Link| ∧ deriveInteger T v = deriveInteger T (whole (toLib h))| ∧ deriveInteger T v ≤ deriveInteger T (whole (toLib h))
NistP.Protocol.Standards.Link|(fun _ => k)|(fun _ => d)
NistP.Protocol.Standards.Link|a := -3|a := 3
NistP.Protocol.Standards.Link|some (element x, element y)|some (element x, -element y)
NistP.Protocol.Standards.Link|M.map .ofBitVec|M.reverse.map .ofBitVec
NistP.Protocol.Standards.Link|octetsToInteger (toLib m)|octetsToInteger (toLib m).reverse
NistP.Protocol.Standards.Link|Sha 64 Fips180.SHA512|Sha 64 Fips180.SHA512_256
NistP.Protocol.Standards.Link|.toList ++ toLib x)|.toList ++ (toLib x).reverse)
NistP.Protocol.ApiExec|(.infinity, zeros c.bytes)|(.invalid, zeros c.bytes)
NistP.Protocol.EcdsaExec|e + r * d|e + r + d
NistP.Protocol.EncodingExec|else if t = 4 then|else if t = 5 then
NistP.Protocol.Sha2|rotr x 61|rotr x 62
NistP.Protocol.Sha2|0x6c44198c4a475817|0x6c44198c4a475816
NistP.Protocol.Sha2|m.length + 17|m.length + 16
NistP.Protocol.Sha2|^^^ 0x5c|^^^ 0x5d
NistP.Protocol.Keccak|56, 14]|56, 15]
NistP.Protocol.Keccak|136 0x1f|136 0x06
NistP.Protocol.Rfc6979|.2⟩ 0 []|.2⟩ 1 []
NistP.Protocol.SignExec|0 data) 1 data|0 data) 2 data
NistP.Protocol.Der|n < 128|n < 129
Standards.Curve|let x := l ^ 2 - x₁ - x₂|let x := l ^ 2 - x₁ + x₂
Standards.Fips180|SHR 6 x|SHR 7 x
Standards.Sec1|(e + r * dU)|(e + r + dU)
Standards.Sec1|T.add (T.mul u₁ T.G) (T.mul u₂ QU)|T.add (T.mul u₂ T.G) (T.mul u₁ QU)
Standards.X690|i < 128 then [.ofInt 8 i]|i < 127 then [.ofInt 8 i]
Standards.Sp800186|0xb3312fa7|0xb3312fa6
Standards.Sec1|let E := bitsToOctets (whole E')|let E := bitsToOctets (whole E'.reverse)
Standards.Sp80056a|D.mul (D.h * dA) QB|D.mul (D.h + dA) QB
Standards.Rfc6979|V.toList ++ [0x01] ++ X|V.toList ++ [0x02] ++ X
Standards.Fips202|512 (M ++ [1, 1, 1, 1])|512 (M ++ [1, 1, 1, 0])
'''.strip().split('\n')]
here = 'NistP.Protocol.Standards.'
source, built = lambda m: home(m) + m.replace('.', '/') + '.lean', lambda m: home(m) + '.lake/build/lib/lean/' + m.replace('.', '/') + '.olean'
order, imports = [], {}
def visit(m):
    if m not in imports:
        imports[m] = re.findall(r'^import ((?:NistP|%s)\.\S+)' % '|'.join(NOTES), open(source(m)).read(), re.M)
        for i in imports[m]: visit(i)
        order.append(m)
for f in sorted(glob.glob(here.replace('.', '/') + '*.lean')): visit(f[:-5].replace('/', '.'))

def case(changed, old, new):
    text = open(source(changed)).read()
    if text.count(old) != 1: return 'no verdict', 'the text to replace does not occur once'
    text = re.sub(r'(?s)/-! ## Test vectors.*(?=\nend NistP)|#guard [^\n]*', '', text.replace(old, new))
    with tempfile.TemporaryDirectory(dir='.lake') as d:
        stale, env = {changed}, dict(os.environ, LEAN_PATH=os.path.abspath(d) + ':' + os.environ['LEAN_PATH'])
        for m in order:
            out = '%s/%s.olean' % (d, m.replace('.', '/')); os.makedirs(os.path.dirname(out), exist_ok=True)
            if m != changed and not stale & set(imports[m]): os.symlink(os.path.abspath(built(m)), out); continue
            stale.add(m); open(out[:-5] + 'lean', 'w').write(text if m == changed else open(source(m)).read())
            r = subprocess.run(['lean', '-DautoImplicit=false', '-DmaxHeartbeats=400000', '-M', '8000', '-R', d, '-o', out, out[:-5] + 'lean'], capture_output=True, text=True, env=env)
            if r.returncode:
                r.stdout = re.sub(r'.*(unknown constant|memory).*', '', r.stdout)      # what follows another error, and Lean's limit on memory
                v, why = refusal.verdict(r)
                return ('no verdict' if m in (changed, here + 'Link') else v), m + ', ' + why
    return 'accepted', ''

cases = [c for c in CASES if c[1] == c[2] or not sys.argv[1:] or any(w in '|'.join(c) for w in sys.argv[1:])]
with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS', 4))) as pool: res = list(pool.map(lambda c: case(*c), cases))
for (m, old, new), (v, why) in zip(cases, res): print('%s: %s -> %s: %s %s' % (m, old, new, v, why))
sys.exit(any(not refusal.expected(v, c[1] != c[2]) for c, (v, _) in zip(cases, res)))
