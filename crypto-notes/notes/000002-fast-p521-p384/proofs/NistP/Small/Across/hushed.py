#!/usr/bin/env python3
"""hushed.py: after beyond.py: sign8 forgets in all of the work area, with a stand-in and over the machine of the model.  Not trusted."""
import glob, os, re
os.chdir(os.path.dirname(os.path.realpath(__file__))); os.makedirs('Hushed', exist_ok=True)
made = set()
def put(name, text):
    text = text.replace('beyond.py', 'hushed.py'); made.add(path := f'Hushed/{name}.lean')
    if not os.path.exists(path) or open(path).read() != text: open(path, 'w').write(text)
for path in sorted(glob.glob('Beyond/Text/*Forgets.lean')):
    cap = os.path.basename(path)[:-12]; f, arm = cap.lower(), cap[0] in 'NSW'
    s, w = open(path).read(), open(f'Beyond/{cap}Whole.lean').read()
    text, top = '', ''
    for n, says, proof in re.findall(r'theorem drops9_(\d+) (.*?) \(fun j => .*?\) :=\n(.*?)\n', s):
        text += f'/-- STATUS: sign8 forgets d, k and the digests ({n} bytes) in all of the work area, with the stand-in. -/\ntheorem clears9_{n} {says.replace("@DropsFor", "@HushesFor")} :=\n{proof}\n'
        h, P, E, claim, M, u = re.search(r'theorem drops9_%s (\(h : ForeignOn \(@Asked \((\.eights \w+)\) (\(.*?\)) .*?) :\n(.*?) fun j => .*?\n.*?\(rest := some _\) (\(\(eights_\w+ hl (\d+) .*\)) h\n' % n, w).groups()
        Z = (f'hushing64 (D := Dumps.{f}) {u} {n} (hushed_{f} hl {u} {n}) (sorts_{f}.2.1 {n} (by decide)).2.2 fun m h v => A64.reads_{f} hl m h {u} v {n} (by decide)' if arm else
             f'hushing86 (hushed_{f} hl {u} {n}) (sorts_{f}.2.1 {n} (by decide)).2.2 (sorts_{f}.2.2.2.2.2.2 {n} (by decide)) fun v h => (X86.eight_{f} hl v h {n} (by decide)).1')
        top += (f'/-- STATUS: the text of `{cap}.clears9_{n}` forgets in all of the work area, over the machine of the model. -/\ntheorem clears9_{n} (b : Veiled {E} place) {h} :\n{claim.replace("drops", "clears")} fun _ => false :=\n'
                f'  letI := Paces{P}; {cap}.clears9_{n}.crossed_on (rest := some _) {M} (({Z}).loose (by kernel_decide)) b h\n')
    put(cap, s[:s.index('/-- STATUS')].replace('\nnamespace', '\nimport NistP.Small.Across.QuietEightStand\nnamespace', 1) + text + s[s.rindex('\nend '):])
    head = re.sub(r'import NistP.Small.Across.Beyond.Text.*\n', '', w[:w.index('/-- STATUS')]).replace('\nnamespace', f'\nimport NistP.Small.Across.QuietEight\nimport NistP.Small.Across.Hushed.{cap}\nnamespace', 1)
    put(cap + 'Whole', head + top + w[w.rindex('\nend '):])
for p in set(glob.glob('Hushed/*.lean')) - made: os.remove(p)
