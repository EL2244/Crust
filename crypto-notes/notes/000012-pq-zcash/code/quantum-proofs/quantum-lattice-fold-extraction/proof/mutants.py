#!/usr/bin/env python3
"""Removes one check or one hash input at a time, and lists the planted faults that are then accepted.

Each mutant must let some fault through, or else the tests would pass without that check. The programs are
wallet_proof.cpp, fault_samples.cpp and the closes of the lattice value commitment. BLAKE3 names the folder of
the BLAKE3 C sources, and build/ must hold their objects (sh run.sh build)."""

import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from glob import glob

HERE = os.path.dirname(os.path.abspath(__file__))
CLOSES = os.path.join(HERE, '../../../commitments/lattice-value-commitment')
F, T, C, PAY, REL = 'fold_proof.h', 'transcript.h', 'coding.h', 'payment.h', 'relations.h'

# name, program, and edits (file, old text, new text)
MUTANTS = [
    ('none', 'wallet'),
    ('none', 'fee'),
    ('none', 'closes'),
    *[
        (
            f'work bits of round {r + 1} not checked',
            'closes',
            (F, 'if (!rho[r].worked', f'if (r != {r} && !rho[r].worked'),
        )
        for r in range(3)
    ],
    ('work bits of round 4 not checked', 'closes', (F, '!rho[3].worked(par.work) || ', '')),
    (
        'a seed without a challenge allowed',
        'closes',
        (F, '|| !challenges(rho[3], k, par.challenge, c))', '|| (challenges(rho[3], k, par.challenge, c), false))'),
    ),
    (
        'norm not checked',
        'wallet',
        (F, 'if (norm > beta_squared()) return fail("norm");', ''),
        (F, 'if (norm > beta_squared()) return fail("norm, with the identity part");', ''),
    ),
    ('identity part left out of the norm', 'wallet', (F, 'norm += (u128)((__int128)e * e);', '')),
    ('last check of the sumcheck dropped', 'closes', (F, 'if (!(v.get() == interpolate(s2, den_s2, r2)))', 'if (0)')),
    ('last digest not compared', 'closes', (F, 'return !memcmp(', 'return 1 || !memcmp(')),
    ('trailing bytes allowed', 'closes', (F, ' || rest.p != rest.end', '')),
    ('no range check', 'closes', (F, 'for (int s = 0; s < k * h2; s++)', 'for (int s = 0; s < 0; s++)')),
    ('public input not hashed', 'closes', (F, 'append(t.statement, x);', '')),
    (
        'sum of the mask not hashed',
        'closes',
        (
            T,
            'operator()(int round, const Bytes &m) const {',
            'operator()(int round, Bytes m) const { if (round == 1) m.resize(m.size() - 18);',
        ),
    ),
    *[
        (
            f'{what} not hashed',
            'wallet',
            (
                T,
                'operator()(int round, const Bytes &m) const {',
                f'operator()(int round, Bytes m) const {{ if (round == {r}) std::fill(m.begin(), m.end() - {keep}, 0);',
            ),
        )
        for what, r, keep in (('U_1, ..., U_k', 1, 18), ('s_1', 2, 0), ('s_2', 3, 0))
    ],
    ('commitments not bounded', 'wallet', (F, ', in.ok &= (u64)c <= round_off(P - 1, par.drop)', '')),
    ('residues not bounded', 'wallet', (C, 'return x < P ? x : (ok = false);', 'return x;')),
    ('padding not checked', 'wallet', (C, 'ok &= acc == 0, ', '')),
    ('length of the public input not checked', 'wallet', (PAY, ' || in.p != in.end', '')),
    ('coder: last state not checked', 'wallet', (C, ' && state == 1ULL << 31', '')),
    ('coder: count not checked', 'wallet', (C, 'words == 0 && ', '')),
    ('coder: first state not bounded below', 'wallet', (C, ' && state >> 31 != 0', '')),
    ('coder: first state not bounded above', 'wallet', (C, 'state >> 47 == 0 && ', '')),
    (
        'claims not hashed',
        'closes',
        (F, 'append(m4.out, claims.out);', ''),
        (F, 'append(m4.out, &proof[head - claim_bytes], claim_bytes);', ''),
    ),
    (
        'U_0 not hashed',
        'closes',
        (F, 'm4.put(high[r][t], 36 - par.drop0);', ''),
        (F, 'm4.put(u0, 36 - par.drop0);', ''),
    ),
    (
        'Y_0 not hashed',
        'closes',
        (F, 'put_claim(m4, evaluate(ev, yw[b], blinded0[b]));', ''),
        (F, 'put_claim(m4, y0);', ''),
    ),
    ('fee not bounded', 'fee', (PAY, 'return (x.back() | x[x.size() - 2]) >> 32 == 0;', 'return true;')),
    ('balance not required', 'wallet', (PAY, 'require_zero(low.add(carry, -(1LL << 32))), ', '')),
    ('balance of the high words not required', 'wallet', (PAY, ', require_zero(high.add(carry))', '')),
    ('secret words free at each use', 'wallet', (PAY, ', message->fresh = false', '')),
    (
        'rho of an output free',
        'wallet',
        (
            PAY,
            'reveal(commitment(address, nullifier[n]',
            'for (Wire &v : nullifier[n]) v.fresh = true;\nreveal(commitment(address, nullifier[n]',
        ),
    ),
    (
        'filler free',
        'wallet',
        (PAY, 'weight[r] = batch(FILLER, r);', 'weight[r] = K();'),
        (PAY, 'require_zero(FILLER, i, Wire().add(publish(', 'Wire(Wire().add(publish('),
    ),
    ('input d of a G function free', 'wallet', (PAY, 'require_zero(d.add(w[0], -1)), ', '')),
    ('input b of a G function free', 'wallet', (PAY, ', require_zero(b.add(w[5], -1))', '')),
    ('additions not required', 'wallet', (PAY, 'else require_zero(message ? gap.add(*message, -1) : gap);', '')),
    (
        'low words of a hash state free',
        'wallet',
        (PAY, 'require_zero(v[i].add(atom(feed_atom(e, 3 * side), 0), -1));', ''),
    ),
    (
        'high words of a hash state free',
        'wallet',
        (PAY, 'require_zero(v[i + 8].add(atom(feed_atom(e, 3 * side + 1), 0), -1));', ''),
    ),
    (
        'published hashes free',
        'wallet',
        (PAY, 'require_zero(Wire(w[i]).add(shown[i] = publish(w[i].value), -1));', 'shown[i] = publish(w[i].value);'),
    ),
    (
        'path bits not copied',
        'wallet',
        (PAY, 's.push_back({BIT0, 0, D, ones, nullptr, -1, copy + j * levels + l});', ''),
        (PAY, 'if (j == 0) s.push_back({BIT0, 0, 1, ones, nullptr, -1, first + l});', ''),
    ),
    (
        'note not tied to its path',
        'wallet',
        (PAY, 'require_zero(NODE + n * (DEPTH + 1), i, cm[i]), ', ''),
        (PAY, 'here[l] = K() - batch.group[node];', 'here[l] = l % DEPTH ? K() - batch.group[node] : K();'),
    ),
    (
        'one level of a path not tied to the next',
        'wallet',
        (
            PAY,
            'above[l] = batch.group[node + 1], here[l] = K() - batch.group[node];',
            'above[l] = l == 9 ? K() : batch.group[node + 1], here[l] = l == 10 ? K() : K() - batch.group[node];',
        ),
    ),
    (
        'first path not tied to the anchor',
        'wallet',
        (
            PAY,
            'for (int i = 0; i < tree.rows; i++) require_zero(NODE',
            'for (int i = 0; n && i < tree.rows; i++) require_zero(NODE',
        ),
        (PAY, 'above[l] = batch.group[node + 1],', 'above[l] = l != DEPTH - 1 ? batch.group[node + 1] : K(),'),
    ),
    (
        'second path not tied to the anchor',
        'wallet',
        (
            PAY,
            'for (int i = 0; i < tree.rows; i++) require_zero(NODE',
            'for (int i = 0; !n && i < tree.rows; i++) require_zero(NODE',
        ),
        (PAY, 'above[l] = batch.group[node + 1],', 'above[l] = l < levels - 1 ? batch.group[node + 1] : K(),'),
    ),
    ('leaf: limbs not tied to the value', 'closes', (REL, 'require_zero(u[j].add(x[j], -1));', '')),
    (
        'leaf: rows of A not required',
        'closes',
        (REL, 'weight[i] = batch(SPARE, i);', 'weight[i] = i < TOP ? K() : batch(SPARE, i);'),
        (
            REL,
            'require_zero(SPARE, i, (i < TOP ? Wire() : x[i - TOP]).add(publish(opening.cv[i]), -1));',
            'if (Wire c = publish(opening.cv[i]); i >= TOP) require_zero(SPARE, i, x[i - TOP].add(c, -1));',
        ),
    ),
    (
        'leaf: limb rows not required',
        'closes',
        (REL, 'weight[i] = batch(SPARE, i);', 'weight[i] = i < TOP ? batch(SPARE, i) : K();'),
        (
            REL,
            'require_zero(SPARE, i, (i < TOP ? Wire() : x[i - TOP]).add(publish(opening.cv[i]), -1));',
            'if (Wire c = publish(opening.cv[i]); i < TOP) require_zero(SPARE, i, Wire().add(c, -1));',
        ),
    ),
    ('close: length of the public input free', 'closes', (REL, 'x.size() != 40', 'x.size() < 40')),
    *[
        (
            f'close: {rows} of {what} not required',
            'closes',
            (REL, '(weight[g][i] = batch(g, i))', f'(weight[g][i] = g == {g} && {test} ? K() : batch(g, i))'),
        )
        for g, what in enumerate(('C', 'cv*'))
        for rows, test in (('rows of A', 'i < TOP'), ('limb rows', 'i >= TOP'))
    ],
]
PASSED = re.compile(r'ACCEPTED|: [1-9]\d* (of \d+ )?accepted|: NO$|accepted: [0-2] of 3|^(?!honest).*accepted by')


def run(mutant):
    name, program, *edits = mutant
    with tempfile.TemporaryDirectory() as work:
        for f in glob(HERE + '/*.h') + glob(HERE + '/*.cpp') + glob(CLOSES + '/*.[ch]') + [CLOSES + '/proofs.cpp']:
            shutil.copy(f, work)
        for f, old, new in edits:
            text = open(f'{work}/{f}').read()
            assert text.count(old) == 1, (name, old)
            open(f'{work}/{f}', 'w').write(text.replace(old, new))
        sources = {
            'wallet': f'-I{os.environ["BLAKE3"]} wallet_proof.cpp {HERE}/build/blake3*.o',
            'fee': 'fault_samples.cpp',
            'closes': 'proofs.cpp commitment.o',
        }[program]
        out = subprocess.run(
            f'cc -O2 -c commitment.c && g++ -std=c++17 -O2 -march=native -w {sources} -o t -lmvec && ./t faults',
            shell=True,
            cwd=work,
            capture_output=True,
            text=True,
            check=True,
        ).stdout
    passed = [
        line.split(':')[0].split(', accepted')[0].strip()
        for line in out.splitlines()
        if ' ' in line and PASSED.search(line)
    ]
    passed = list(dict.fromkeys(passed))
    more = f'; and {len(passed) - 3} more' if len(passed) > 3 else ''
    return f'{name} ({program}): ' + ('; '.join(passed[:3]) or 'no fault accepted') + more


with ThreadPoolExecutor(4) as pool:
    lines = list(pool.map(run, MUTANTS))
print('\n'.join(lines))
sys.exit(any(line.startswith('none') != line.endswith('no fault accepted') for line in lines))
