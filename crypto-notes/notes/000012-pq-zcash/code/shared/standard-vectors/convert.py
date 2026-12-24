#!/usr/bin/env python3
"""convert.py JSON_FILES [few]: prints NIST's vectors for SLH-DSA as lines of fields (README.md). JSON_FILES is the folder
gen-val/json-files of https://github.com/usnistgov/ACVP-Server at c719d09ba78c. With "few", it prints the selection
kept in acvp_slh.txt: for the sets that our programs use, one case of each group and outcome."""

import hashlib, json, sys

DIGESTS = {
    'keyGen': '37e3005b8c9592ea602157e46eb7d9cd17d95455b9c5fc0c1a1a4726609c8592',
    'sigGen': '88ebee9d9aa95a38cd4ecf6c0bb63668782c3af9a931acbcd6364f86e6693347',
    'sigVer': 'fc63f0985992bad1e68d24a74b3eec2b82199b4a94b06ba7195b61c44ec092d0',
}
USED = ('SHA2-128f', 'SHAKE-128f', 'SHA2-128s', 'SHAKE-128s', 'SHA2-192f')
# FIPS 205, 10.2.2: the last byte of the object identifier, and the digest.
HASHES = {
    'SHA2-256': (1, 'sha256'),
    'SHA2-384': (2, 'sha384'),
    'SHA2-512': (3, 'sha512'),
    'SHA2-224': (4, 'sha224'),
    'SHA2-512/224': (5, 'sha512_224'),
    'SHA2-512/256': (6, 'sha512_256'),
    'SHA3-224': (7, 'sha3_224'),
    'SHA3-256': (8, 'sha3_256'),
    'SHA3-384': (9, 'sha3_384'),
    'SHA3-512': (10, 'sha3_512'),
    'SHAKE-128': (11, 'shake_128', 32),
    'SHAKE-256': (12, 'shake_256', 64),
}


def message(group, t):
    """The fields FORM, message and context."""
    if group['preHash'] == 'pure':
        return ['pure', t['message'], t['context']]
    if group['preHash'] == 'none':
        return ['inner', t['message'], '']
    last, name, *size = HASHES[t['hashAlg']]
    digest = hashlib.new(name, bytes.fromhex(t['message'])).hexdigest(*size)
    return ['inner', '01%02x%s06096086480165030402%02x%s' % (len(t['context']) // 2, t['context'], last, digest), '']


def line(kind, group, t):
    if kind == 'keyGen':
        return ['slh-keygen', t['skSeed'] + t['skPrf'] + t['pkSeed'], t['pk']]
    if kind == 'sigGen':
        rnd = t['pk'][: len(t['pk']) // 2] if group['deterministic'] else t['additionalRandomness']
        return ['slh-sign', '1', t['sk'], *message(group, t), rnd, t['signature']]
    return ['slh-verify', str(int(t['testPassed'])), t['pk'], *message(group, t), t['signature']]


few = sys.argv[2:] == ['few']
for kind, digest in DIGESTS.items():
    text = open(f'{sys.argv[1]}/SLH-DSA-{kind}-FIPS205/internalProjection.json', 'rb').read()
    if hashlib.sha256(text).hexdigest() != digest:
        sys.exit(f'the file for {kind} is not the one of that commit')
    for group in json.loads(text)['testGroups']:
        name, seen = group['parameterSet'][8:], set()
        if few and (name not in USED or kind == 'sigVer' and name not in USED[:2]):
            continue
        # The selection takes the shortest message of 32 bytes or more, which every signer accepts.
        size = lambda t: len(t.get('message', '')) + (len(t.get('message', '')) < 64) * 10**6
        for t in sorted(group['tests'], key=size) if few else group['tests']:
            if not (few and t.get('reason') in seen):
                op, *fields = line(kind, group, t)
                print(op, name, *(f.lower() or '-' for f in fields))
            seen.add(t.get('reason'))
