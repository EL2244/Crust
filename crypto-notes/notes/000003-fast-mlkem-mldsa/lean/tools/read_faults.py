#!/usr/bin/env python3
"""Faults in a text: c_read gets the text and the program of the unchanged text, and the kernel must refuse the pair.
Faults in the definitions under the claim reading: run by #eval on six files and on Witness/Read.lean, they must give another result
than the theorems state. Run after lake build."""
import os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
TEXT = [  # replaced in keccak_portable.c
    ('', ''), ('0x8000000080008008', '0x8000000080008009'), ('61, 56, 14', '61, 56, 15'), ('(x + 4) % 5', '(x + 3) % 5'), ('(x + 4) % 5', '(x - 4) % 5'),
    ('i < 24', 'i <= 24'), ('in += 8', 'in -= 8'), ('s, in, count, 17', 's, in, 17, count'), ('count, 21); }\n', 'count, 21); }\nstatic void more(void) {}\n'),
    ('memcpy(s, a,', 'memmove(s, a,'), ('static const int8_t', 'static const int16_t'), ('keccak_one136', 'keccak_one137'),
]
DEFINITIONS = {  # the first occurrence is replaced
    'Basic': [('', ''), ('Nat.beq a.code b.code', 'Nat.beq a.length b.length'), ('Nat.beq a.toNat b.toNat', 'Nat.ble a.toNat b.toNat'), ('⟨0, 1⟩', '⟨0, 0⟩'),
        ('Nat.ble a.toNat b.toNat = true', 'Nat.blt a.toNat b.toNat = true'), ('within 48 57', 'within 48 56'), ('within 97 122', 'within 97 121'),
        ('c.isLower || c.within 65 90', 'c.isLower || c.within 66 90'), ('s.code * 256 + c.toNat', 's.code * 256 + c.toNat / 2'), ('(a.code - 1) <<<', 'a.code <<<'),
        ('l.foldl append empty', 'l.reverse.foldl append empty'), ('⟨n % 256⟩ :: l', '⟨n % 128 / 2 * 2⟩ :: l'), ('s.code >>> (8 * n)', 's.code >>> (8 * n + 8)'),
        ('+ 256 ^ (s.length - n)⟩', '⟩'), ('s.dropEnd (s.length - p.length) == p', 's == p'), ('s.drop (s.length - p.length) == p', 's == p'),
        ('s.toList.contains c', 's.toList.tail.contains c'), ('(p.length - 1) []', 'p.length []'), ('else a ≤ b', 'else b ≤ a'),
        ('⟨48 + n % 10⟩ :: l', 'l'), ('decimal (n + 1) n', 'decimal 1 n'), ('r.get? (i / 2 - 1)', 'r.get? (i / 2)'), ('then node y l r', 'then node y r l'),
        ('(r.set (i / 2 - 1) y)', '(r.set (i / 2) y)'), ('x :: y :: weave l r', 'y :: x :: weave l r'), ('| l, _ => l\ndef toList', '| _, _ => []\ndef toList'),
        ('.yield b => each f l b', '.yield b => pure b'), ('a.size + 1, a.tree', 'a.size + 2, a.tree'), ('a.more b.toList', 'a.more b.toList.reverse'),
        ('a.size == 0', 'true'), ("range' i (j - i)", "range' (j + 1) 2"), ('foldl (· ++ ·) {}', 'foldr (fun a b => b ++ a) {}'), ('% 256 == 255', '% 256 == 254'),
        ('(i / 256) t.rest', '(i / 256) 32'), ('(Nat.blt i t.size)', '(Nat.blt (i + 1) t.size)'), ('then x.2 else', 'then none else'),
        ('then .node (k, v) l r', 'then .node x l r'), ('(put k v r (i / 2))', 'r'), ('⟨put k none t.tree (place k)⟩', 't'), ('t[k]?.getD v', 'v'),
        ('loop f k (i + 1) b', 'loop f k i b'), ('(r.stop - r.start) r.start', 'r.stop r.start'), ('| 0, _, _ => stop', '| 0, _, b => pure b'),
        ('capped stop f k (i + 1) b', 'capped stop f k i b'), ('(codes s).foldl Text.push t', '(codes s).foldl Text.push {}')],
    'Out': [('.fn f => .fn f.out | .unset', '.fn _ => .unset | .unset'), ('.pad n => .pad n', '.pad n => .pad (n + 1)'), ('.cast s t a.out', '.cast t s a.out'),
        ('.store n a.out b.out', '.store n b.out a.out'), ('.copy o a.out', '.copy (!o) a.out'), ('.loop a.out b.out', '.loop a.out .unset'), ('.brk => .brk', '.brk => .cont'),
        ('f.2.params, f.2.vars', 'f.2.vars, f.2.params'), ('(d.1, d.2.map', '(8, d.2.map'), ('switches (.of sw)', '[]')],
}


def text(old, new):
    open('Witness/planted.c', 'w').write(open('Gen/Text/keccak_portable.c').read().replace(old, new))
    open('Witness/Planted.lean', 'w').write('import Gen.Text.Units\nimport NistP.Read.Text\nimport NistP.Read.Stage\nnamespace PQ\nc_text t "planted.c"\n'
                                            'c_read a "narrow:domain" t Port.keccakText\nend PQ\n')
    r = subprocess.run('rm -f .lake/build/lib/lean/Witness/Planted.*; lake build Witness.Planted', shell=True, capture_output=True, text=True)
    subprocess.run('rm -f Witness/planted.c Witness/Planted.lean .lake/build/lib/lean/Witness/Planted.*', shell=True, check=True)
    return 'accepted' if r.returncode == 0 else 'refused' if '(kernel) declaration type mismatch' in r.stdout else r.stdout[-300:]


witness = open('Witness/Read.lean').read()
rows = re.findall(r'(?m)^c_read \w+ (".*?") (\w+) ?(\w*)$', witness)
files = [re.search(r'c_read \w+ (".*?") Source.(\w+) (\S+)', open(f'Proof/Read/{f}.lean').read()).groups()
         for f in 'keccak_portable kem_portable dsa_portable dsa_sample_portable init neon'.split()]
RUN = ('import NistP.Read.Out\nimport Gen.Text.Units\nimport Gen.Text.Api\nimport Gen.Text.neon\n' +
       re.sub(r'(?m)^(import|c_read|theorem|end) .*\n', '', witness) + 'def main : IO Unit := do\n  IO.println (facts.all id)\n' +
       ''.join(f'  IO.println (NistP.Read.program {s} {t} == {"some " + p if p else "none"})\n' for s, t, p in rows) +
       ''.join(f'  IO.println (NistP.Read.program {s} [← IO.FS.readFile "Gen/Text/{f}.c"] == some {p})\n' for s, f, p in files) + '#eval main\n')
path = subprocess.run('lake env printenv LEAN_PATH', shell=True, capture_output=True, text=True, check=True).stdout.strip()


def definition(case):
    m, (old, new) = case
    with tempfile.TemporaryDirectory() as d:
        shutil.copytree(os.getcwd() + '/base/.lake/build/lib/lean/NistP', f'{d}/NistP', copy_function=os.symlink)
        env = dict(os.environ, LEAN_PATH=f'{d}:{path}')
        for x in ['Basic', 'Copy/Core', 'Copy/Cpp', 'Copy/Switches', 'Copy/ReadC', 'Out'][5 * (m == 'Out'):]:
            t = open(f'base/NistP/Read/{x}.lean').read()
            assert x != m or old in t, old
            for e in ('olean', 'ilean'): os.remove(f'{d}/NistP/Read/{x}.{e}')
            open(f'{d}/NistP/Read/{x}.lean', 'w').write(t.replace(old, new, 1) if x == m else t)
            r = subprocess.run(['lean', '-R', d, '-o', f'{d}/NistP/Read/{x}.olean', f'{d}/NistP/Read/{x}.lean'], env=env, capture_output=True, text=True)
            if r.returncode: return 'does not compile: ' + r.stdout[-300:]
        open(f'{d}/Run.lean', 'w').write(RUN)
        r = subprocess.run(['lean', '--tstack=1000000', '-M4000', f'{d}/Run.lean'], env=env, capture_output=True, text=True)
        out = r.stdout.split()
        if r.returncode or len(out) != 1 + len(rows) + len(files) or not set(out) <= {'true', 'false'}: return 'stopped: ' + ' '.join(out)[-300:]
        return 'refused' if 'false' in out else 'accepted'


cases = [(m, c) for m, l in DEFINITIONS.items() for c in l]
with ThreadPoolExecutor(int(os.environ.get('JOBS', 8))) as pool: found = list(zip(cases, pool.map(definition, cases)))
found += [(('text', c), text(*c)) for c in TEXT] if 'definitions' not in sys.argv else []
good = [r == ('refused' if old else 'accepted') for (_, (old, _)), r in found]
for (m, (old, new)), r in found: print(f'{m}: {old!r} -> {new!r}: {r}')
faults = [g for g, ((_, (old, _)), _) in zip(good, found) if old]
print(f'{sum(faults)} of {len(faults)} faults refused, {sum(good) - sum(faults)} of {len(good) - len(faults)} controls accepted')
sys.exit(not all(good))
