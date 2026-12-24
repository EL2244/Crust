#!/usr/bin/env python3
"""Writes Proof/Kem/Run: for each ML-KEM routine in ../code/asm a module that executes it symbolically and one that proves its contract."""
import hashlib, os, re
top = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KD = {2: (10, 4), 3: (10, 4), 4: (11, 5)}


def jobs(name, file):
    """The ways in which the routine is called: suffix -> job. Those marked Kept share the execution of the one before."""
    base, n = re.fullmatch(r'(.*?)(\d*)', name).groups()
    n, x86 = int(n or 0), file != 'neon'
    ks = [k for k in KD if n in KD[k]]
    if base == 'select': return {str(k) * x86: ('select', 32 * (k * KD[k][0] + KD[k][1])) for k in (KD if x86 else [n])}
    if name == 'key_row': return {str(k): f'keyRow T {k}' for k in KD}
    if name == 'row_inverse': return {f'{k}{s}': f'rowFirst T {k}{a}' for k in KD for s, a in (('', ''), ('Kept', ' true'))}
    if name == 'prepare' and x86: return {'': 'prepare T', 'Kept': 'prepare T true'}
    if file == 'avx512' and base == 'compress': return {f'_{k}': f'encrypt{"U" if n > 5 else "V"} T {k} {n}' for k in ks}
    if file == 'avx512' and base == 'recover':
        return {f'_{k}{s}': f'decrypt T {k} {n}{a}' for k in ks for s, a in (('', ''), ('Kept', ' true'))}
    if base == 'compress': return {'': f'compress{"U" if n > 5 else "V"} {n}'}
    if name.endswith('_with'): return {'': 'middle' if name[0] == 'm' else f'rowFirst T {name[3]}'}
    whole = dict(pack12='pack12 T', unpack12='unpack12', prepare='prepare T', forward='forwardRest T', to_factor='toFactor T',
                 to_order='toOrder T', noise2='noise2', noise3='noise3', middle='middle', bytes2='noiseBytes 2 2',
                 bytes3='noiseBytes 3 3', bytes16='noiseBytes 2 4')
    if name in whole: return {'': whole[name]}
    return {'': dict(noise_ntt='noiseNtt T', noise_prepare='noisePrepare T', expand_ntt='expandNtt T', expand_prepare='expandPrepare T',
                     key_row='keyRow T', expand='expandFirst', unpack='expandFirst', row='rowFirst T', widen='widen', recover='recover',
                     finish_u='finishU', finish_v='finishV', finish_m='finishM')[base] + f' {n}'}


def put(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    if not os.path.exists(path) or open(path).read() != text:
        open(path, 'w').write(text)
    made.add(path)


made = set()
lists = 'import Proof.Kem.Jobs\n/-! # The routines of each file: symbol, job or size, bytes of stack (written by tools/kem_modules.py) -/\nnamespace PQ.Kem\n'
for file in 'avx2', 'avx512y', 'avx512', 'neon':
    x86 = file != 'neon'
    arch = 'x86_64' if x86 else 'aarch64'
    text, p, ns = open(f'{top}/../code/asm/{arch}/kem_{file}.S').read(), f'Code.kem_{file}', f'PQ.Kem.Run.{file}'
    listed, selects, riding = [], [], []
    for name, body in re.findall(rf'FASTP_TEXT fastpq_kem_(\w+)_{file}\n(.*?)FASTP_END', text, re.S):
        if name == 'sample' or f'callq fastpq_kem_{name}_{file}' in text:
            continue
        stack = 8 * len(re.findall('pushq|callq', body)) if x86 else int((re.findall(r'sub sp, sp, #(\d+)', body) or [0])[0])
        symbol, ways, at = f'"fastpq_kem_{name}_{file}"', jobs(name, file), f'{top}/Proof/Kem/Run/{file}'
        for k in (k for k in ways if not k.endswith('Kept')):
            run, more, yes = name + k, '', '(by decide +kernel)'
            parts = [x for x in (k + 'Kept', k) if x in ways]
            if ways[k][0] == 'select':
                meaning, claims = f'(select {file} {ways[k][1]} {stack})', [f'(selectClaim {ways[k][1]})']
                proof = f'Lanes.Claim.Yields.use (select_gives (by decide) {yes}) {run}Lanes.met {yes} _'
                selects.append((run, f'({symbol}, {ways[k][1]}, {stack})'))
            else:
                js = [ways[x].replace(' T', f' {file}') for x in parts]
                meaning, claims = f'(jobs {file} {stack} [{", ".join(js)}])', [f'(({j}).claim {file})' for j in js]
                met = '(' + ''.join(f'List.forall_mem_cons.2 ⟨{name}{x}Lanes.met, ' for x in parts) + 'List.forall_mem_nil _' + '⟩' * len(parts) + ')'
                if name.endswith('_with'):
                    r = (16, 24) if name[0] == 'm' else (0, 16)
                    more = f'keccak_share {run}Share {run} (share {meaning}.sig {r[0]} {r[1]})\n'
                    meaning = f'(Top.Meaning.riding {meaning} {r[0]} {r[1]})'
                    proof = f'riding_use {yes} {met} {yes} (fun _ => {run}Share.holds) {yes} _'
                    riding.append((run, f'({symbol}, [{js[0]}], {r[0]}, {r[1]}, {stack})'))
                else:
                    proof = f'jobs_use {yes} {met} {yes} {yes} _'
                    listed.append((run, f'({symbol}, [{", ".join(js)}], {stack})'))
            put(f'{at}/{run}.lean', f'import Proof.Code.kem_{file}\nimport Proof.Kem.Jobs\nimport Proof.Top.Words\nnamespace {ns}\n'
                f'routine {run} {p} {symbol} {meaning}.sig\nend {ns}\n')
            for x, claim in zip(parts, claims):
                put(f'{at}/{name}{x}Lanes.lean', f'import Proof.Kem.Run.{file}.{run}\nimport Proof.Kem.Claims\nimport Proof.Lanes.Command\n'
                    f'namespace {ns}\nlanes {name}{x}Lanes {run}.fn {claim}\nend {ns}\n')
            put(f'{at}/{run}Means.lean', ''.join(f'import Proof.Kem.Run.{file}.{name}{x}Lanes\n' for x in parts) + 'import Proof.Kem.Join\n' +
                'import Proof.Keccak.ShareCert\n' * bool(more) + f'namespace {ns}\n{more}'
                f'theorem {run}_means : Means {p} {symbol} {meaning} :=\n  {run}.routine (F := noCalls) ({proof})\nend {ns}\n')
    every = lambda l: ''.join(f'List.forall_mem_cons.2 ⟨Run.{file}.{n}_means,\n  ' for n, _ in l) + 'List.forall_mem_nil _' + '⟩' * len(l)
    kinds = [('Jobs', listed, 'List Job × Nat', f'jobs {file} e.2.2 e.2.1'), ('Selects', selects, 'Nat × Nat', f'select {file} e.2.1 e.2.2'),
             ('Riding', riding, 'List Job × Nat × Nat × Nat', f'Top.Meaning.riding (jobs {file} e.2.2.2.2 e.2.1) e.2.2.1 e.2.2.2.1')]
    lists += ''.join(f'def {file}{k} : List (String × {t}) := [\n  ' + ',\n  '.join(e for _, e in l) + ']\n' for k, l, t, _ in kinds if l)
    put(f'{top}/Proof/Kem/Run/{file}.lean', 'import Proof.Kem.Run.Lists\n' + ''.join(f'import Proof.Kem.Run.{file}.{n}Means\n' for _, l, *_ in kinds for n, _ in l) +
        'namespace PQ.Kem\n' + ''.join(f'theorem {file}_{k.lower()} : ∀ e ∈ {file}{k}, Means {p} e.1 ({m}) :=\n  {every(l)}\n'
                                       for k, l, _, m in kinds if l) + 'end PQ.Kem\n')
put(f'{top}/Proof/Kem/Run/Lists.lean', lists + 'end PQ.Kem\n')
for d, _, fs in os.walk(f'{top}/Proof/Kem/Run'):
    for f in fs:
        if os.path.join(d, f) not in made:
            os.remove(os.path.join(d, f))
