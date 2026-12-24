"""Writes the modules that prove the contracts of the ML-DSA routines: python3 tools/dsa_modules.py, in lean/.
Proof/Dsa/TARGET/ROUTINE.lean has the theorem for one routine."""
import hashlib, os, shutil

TARGETS = {'avx2': 'x86 8', 'avx512y': 'x86 8', 'avx512': 'x86 16', 'neon': 'neon', 'wide': 'neon'}
SETS = {44: (4, 4), 65: (6, 5), 87: (8, 7)}  # k, l
WINDOW, TAIL = 832, 1600
WHOLE = {'aims', 'prepareT1', 'prepareT0', 'maskNtt', 'windows', 'zNtt', 'readyC', 'carrying', 'aim', 'hintC'}  # no precondition


def routines():
    """Module, symbol, file of claims, contract, claims, and the lemma from the claims to the contract; S is the shape."""
    yield 'ntt_small', 'ntt_small', 'Forward', 'nttSmall T s', ['nttSmallClaim S'], 'nttSmall_done'
    yield 'prepare_t1', 'prepare_t1', 'Forward', 'prepareT1 T s', ['prepareT1Claim S'], 'prepareT1_done'
    yield 'prepare_t0', 'prepare_t0', 'Small', 'prepareT0 T s', ['prepareT0Claim S'], 'prepareT0_done'
    for log, P in (17, 'mldsa44'), (19, 'mldsa65'):
        yield f'mask_ntt{log}', f'mask_ntt{log}', 'Forward', f'maskNtt T s {P}.γ1', [f'maskNttClaim S {log}'], f'maskNtt_done (log := {log})'
        yield f'mask_ntt{log}_with', f'mask_ntt{log}_with', 'Carry', f'carrying (maskNtt T s {P}.γ1)', [f'maskNttClaim S {log}'], f'maskNttWith_done (log := {log})'
    for eta in 2, 4:
        yield f'pack_eta{eta}', f'pack_eta{eta}', 'Small', f'packEta T s {eta}', [f'packEtaClaim {eta}'], 'packEta_done'
        yield f'windows{eta}', f'windows{eta}', 'Small', f'windows T s {eta}', [f'windowsClaim {eta}', f'windowsClaim\' S {eta}'], 'windows_done'
    for n, (k, l) in SETS.items():
        P = f'mldsa{n}'
        yield f'z_ntt{n}', f'z_ntt{n}', 'Forward', f'zNtt T s {P}', [f'zNttClaim S {P}'], 'zNtt_done'
        yield f'verify_c{n}', f'verify_c{n}', 'Carry', 'readyC T s', ['verifyCClaim S'], 'readyC_done'
        yield f'key_row{n}', f'key_row{n}', 'Rows', f'keyRow T s {P}', [f'keyRowClaim S {P}'], 'keyRow_done'
        yield f'commit_row{n}', f'commit_row{n}', 'Rows', f'commitRow T s {P}', [f'commitRowClaim S {P}'], 'commitRow_done'
        yield f'commit_row{n}_with', f'commit_row{n}_with', 'Carry', f'carrying (commitRow T s {P}).total', [f'commitRowClaim S {P}'], 'commitRowWith_done'
        yield f'aim{n}', f'aim{n}', 'Small', f'aims A {P}.τ 1 512 []', [f'aimClaim {P}.τ 1'], 'aims_done'
        yield f'hint_c{n}', f'hint_c{n}', 'Small', f'aims A {P}.τ 2 1600 [.scratch 4096]', [f'aimClaim {P}.τ 2'], 'aims_done'
        for i in range(k):
            yield f'verify_row{n}_{i}', f'verify_row{n}', 'Rows', f'verifyRow T s {P} {TAIL * i}', [f'verifyRowClaim S {P}'], 'verifyRow_done'
            yield f'hint{n}_{i}', f'hint{n}', 'Terms', f'hint T s {P} {TAIL * i}', [f'hintClaim S {P}'], 'hint_done'
            yield f'r0_{n}_{i}', f'r0_{n}', 'Terms', f'r0 T s {P} {WINDOW * (l + i)}', [f'r0Claim S {P}'], 'r0_done'
        for j in range(l):
            yield f'z_{n}_{j}', f'z_{n}', 'Terms', f'z T s {P} {WINDOW * j}', [f'zClaim S {P}', f'zClaim\' S {P}'], 'z_done'


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    if not os.path.exists(path) or open(path).read() != text:
        open(path, 'w').write(text)


files = {}
for arch, command in ('x86_64', 'x86_program'), ('aarch64', 'a64_program'):
    for name in sorted(os.listdir(f'../code/asm/{arch}')):
        if name.startswith('dsa_'):
            text = open(f'../code/asm/{arch}/{name}').read()
            files[name[:-2]] = text

first = {}
for target, shape in TARGETS.items():
    stack = 160 if shape == 'neon' else 64
    put = lambda t: t.replace(' T s', f' ({shape}).target {stack}').replace(' S', f' ({shape})').replace(' A', f' {str(shape == "neon").lower()} {stack}')
    for module, symbol, claims, meaning, cs, lemma in routines():
        symbol = f'fastpq_dsa_{symbol}_{target}'
        file = next((f for f, t in files.items() if f'FASTP_LOCAL {symbol}\n' in t), None)
        if file is None:
            continue
        head = 'open Spec.Dsa Lanes Isa\n'
        # a routine with the same function on words needs no second check of lanes
        base = first.setdefault((symbol, tuple(cs)), module)
        space, end = f'namespace PQ.Dsa.{target}\n{head}', f'end PQ.Dsa.{target}\n'
        text = f'import Proof.Code.{file}\nimport Proof.Lanes.Command\nimport Proof.Lanes.Total\nimport Proof.Dsa.Claims.{claims}\n' + \
            (f'import Proof.Dsa.{target}.{base}.Fn\n' if base != module else '') + \
            f'{space}routine {module} Code.{file} "{symbol}" ({put(meaning)}).sig\n'
        lanes, given = [f'lanes {module}.c{i} {module}.fn ({put(c)})\n' for i, c in enumerate(cs)], ''
        met = [f'{module}.c{i}.met' for i in range(len(cs))]
        if base != module:
            text = 'import Proof.Routine.Same\n' + text + f'same_fn {base}.fn {module}.fn\n'
            given = ''.join(f' (h{i} : ({put(c)}).Met {base}.fn)' for i, c in enumerate(cs))
            met = [f'({module}.fn.same ▸ h{i} : ({put(c)}).Met {module}.fn)' for i, c in enumerate(cs)]
        elif module.endswith('_0'):
            write(f'Proof/Dsa/{target}/{module}/Fn.lean', text + end)
            for i, l in enumerate(lanes):
                write(f'Proof/Dsa/{target}/{module}/Lanes{i}.lean', f'import Proof.Dsa.{target}.{module}.Fn\n' + space + l + end)
            text = ''.join(f'import Proof.Dsa.{target}.{module}.Lanes{i}\n' for i in range(len(cs))) + space
        else:
            text += ''.join(lanes)
        proof = f'{lemma} (by decide +kernel) ' + ' '.join(met)
        if module.endswith('_with'):
            text = 'import Proof.Keccak.ShareCert\n' + text
            for again in 'false', 'true':
                text += f'keccak_share {module}.{again}Share {module} (carried ({put(meaning)[9:]}).sig {again})\n'
                proof += f' {module}.{again}Share.holds'
        total = meaning.split()[0] not in WHOLE
        if total:
            proof = f'Meaning.total_of (pre_of_plain (by decide +kernel) _) ({proof})'
        text += f'theorem {module}.means{given} : Means Code.{file} "{symbol}" ({put(meaning)}){".total" * total} :=\n' \
            f'  {module}.routine (F := noCalls) ({proof})\nend PQ.Dsa.{target}\n'
        write(f'Proof/Dsa/{target}/{module}.lean', text)
