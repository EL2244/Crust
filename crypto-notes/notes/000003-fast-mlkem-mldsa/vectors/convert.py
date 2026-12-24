#!/usr/bin/env python3
"""convert.py SOURCES OUT [N]: writes published vectors as lines of fields (README.md); with N, the first N of each kind.
The files here are for N = 1. SOURCES holds the files that sources.sha256 lists, in folders copied from
  nist-acvp/        gen-val/json-files of https://github.com/usnistgov/ACVP-Server at 975de31eb83d
  wycheproof/       testvectors_v1 of https://github.com/C2SP/wycheproof at 3fa63dd0344a
  nist-cavp/sha3/   sha-3bytetestvectors.zip and
  nist-cavp/shake/  shakebytetestvectors.zip of
                    https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/sha3/"""
import collections, hashlib, json, os, re, sys

if len(sys.argv) not in (3, 4):
    sys.exit(__doc__)
source, out, few = sys.argv[1], sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else None
files, seen = collections.defaultdict(list), collections.Counter()
# FIPS 204, 5.4.1: the last byte of the object identifier, and the digest.
HASHES = {'SHA2-224': (4, 'sha224'), 'SHA2-256': (1, 'sha256'), 'SHA2-384': (2, 'sha384'), 'SHA2-512': (3, 'sha512'),
          'SHA2-512/224': (5, 'sha512_224'), 'SHA2-512/256': (6, 'sha512_256'), 'SHA3-224': (7, 'sha3_224'),
          'SHA3-256': (8, 'sha3_256'), 'SHA3-384': (9, 'sha3_384'), 'SHA3-512': (10, 'sha3_512'),
          'SHAKE-128': (11, 'shake_128', 32), 'SHAKE-256': (12, 'shake_256', 64)}
listed = [line.split() for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sources.sha256'))]
for digest, name in listed:
    path = f'{source}/{name}'
    if not os.path.isfile(path) or hashlib.sha256(open(path, 'rb').read()).hexdigest() != digest:
        sys.exit(f'{path} is missing or differs from sources.sha256')
under = lambda folder: [f'{source}/{name}' for _, name in listed if name.startswith(folder)]


def put(name, kind, *fields):
    seen[name, kind] += 1
    if few is None or seen[name, kind] <= few:
        files[name].append(' '.join(str(f).lower() or '-' for f in fields))


def message(group, t):
    """The form of the message, the message and the context. HashML-DSA is given as its M'."""
    if group.get('externalMu'):
        return 'mu', t['mu'], ''
    if group['preHash'] == 'pure':
        return 'pure', t['message'], t['context']
    if group['preHash'] == 'none':
        return 'inner', t['message'], ''
    number, name, *length = HASHES[t['hashAlg']]
    context, digest = bytes.fromhex(t['context']), hashlib.new(name, bytes.fromhex(t['message'])).digest(*length)
    return 'inner', (bytes([1, len(context)]) + context + bytes.fromhex('06096086480165030402') + bytes([number]) + digest).hex(), ''


for path in under('nist-acvp'):
    what = path.split('/')[-2]
    for g in json.load(open(path))['testGroups']:
        s = g['parameterSet'].split('-')[-1]
        for t in g['tests']:
            kind, ok = (what, g['tgId'], t.get('testPassed')), int(t.get('testPassed', True))
            if 'KEM-keyGen' in what:
                put('acvp_kem', kind, 'kem-keygen', s, t['d'] + t['z'], t['ek'], t['dk'])
            elif 'KEM' in what:
                put('acvp_kem', kind, *{'encapsulation': lambda: ('kem-encaps', s, 1, t['ek'], t['m'], t['c'], t['k']),
                                        'decapsulation': lambda: ('kem-decaps', s, 1, t['dk'], t['c'], t['k']),
                                        'encapsulationKeyCheck': lambda: ('kem-check-ek', s, ok, t['ek']),
                                        'decapsulationKeyCheck': lambda: ('kem-check-dk', s, ok, t['dk'])}[g['function']]())
            elif 'keyGen' in what:
                put('acvp_dsa', kind, 'dsa-keygen', s, t['seed'], t['pk'], t['sk'])
            elif 'sigGen' in what:
                put('acvp_dsa', kind, 'dsa-sign', s, 1, 'sk', t['sk'], t['pk'], *message(g, t), t.get('rnd', '00' * 32), t['signature'])
            else:
                put('acvp_dsa', kind, 'dsa-verify', s, ok, t['pk'], *message(g, t), t['signature'])

for path in under('wycheproof'):
    scheme, s, what = re.match(r'ml(...)_(\d+)_(?:(.*)_)?test', os.path.basename(path)).groups()
    for g in json.load(open(path))['testGroups']:
        for t in g['tests']:
            ok, get = int(t['result'] == 'valid'), lambda k: t.get(k) or ''
            kind = (path, ok, tuple(t.get('flags', ())), re.sub(r'\b\d+', '', get('comment')) * (s not in ('65', '87') or not ok))
            if scheme == 'dsa' and what == 'verify':
                put('wycheproof_dsa', kind, 'dsa-verify', s, ok, g['publicKey'], 'pure', t['msg'], get('ctx'), t['sig'])
            elif scheme == 'dsa':
                key = ('seed', g['privateSeed']) if what == 'sign_seed' else ('sk', g['privateKey'])
                form = ('pure', t['msg'], get('ctx')) if 'msg' in t else ('mu', t['mu'], '')
                put('wycheproof_dsa', kind, 'dsa-sign', s, ok, *key, g.get('publicKey') or '', *form, get('rnd') or '00' * 32, get('sig'))
            elif what == 'keygen_seed':
                put('wycheproof_kem', kind, 'kem-keygen', s, t['seed'], t['ek'], t['dk'])
            elif what == 'encaps':
                put('wycheproof_kem', kind, 'kem-encaps', s, ok, t['ek'], t['m'], get('c'), get('K'))
            elif what:
                put('wycheproof_kem', kind, 'kem-decaps', s, ok, t['dk'], t['c'], get('K'))
            else:
                put('wycheproof_kem', kind, 'kem-decaps-seed', s, ok, t['seed'], get('ek'), t['c'], get('K'))

for path in under('nist-cavp'):
    name, bits, what = re.match(r'(SHA3|SHAKE)_?(\d+)(\w+)', os.path.basename(path)).groups()
    t = {}
    for key, value in re.findall(r'^(\w+) = (\w*)', open(path).read(), re.M):
        t[key] = value
        if key in ('MD', 'Output'):
            m = t['Msg'][:int(t['Len']) // 4] if 'Len' in t else t['Msg']
            rate, n = 200 - int(bits) // 4, len(m) // 2
            put('cavp_sha3', (path, what == 'ShortMsg' and (n // 8, n % rate > rate - 3 and n), len(value) // 2 > rate), name, bits, m, value)

os.makedirs(out, exist_ok=True)
for name, lines in files.items():
    open(f'{out}/{name}.txt', 'w').write('\n'.join(lines) + '\n')
