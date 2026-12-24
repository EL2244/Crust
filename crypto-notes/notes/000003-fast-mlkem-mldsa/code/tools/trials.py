"""The arguments with which search.py calls a routine."""
import re

ANY, AIMED = 'random bytes', 'addresses of windows'

TABLE = [
    ('keccak_seed', [ANY, 0xff00ff]),
    ('keccak_run', [ANY, ANY, ANY, ANY, 1, 168]),
    ('keccak_chain1', [ANY, ANY, ANY, 3]),
    ('keccak_chain2', [ANY, ANY, ANY, ANY, 3]),
    ('keccak_one1', [ANY, ANY, 3]),
    ('keccak_absorb', [ANY, ANY, 3, 136]),
    ('kem_sample', [ANY, ANY, 3, 0]),
    ('kem_key_row_', [ANY, ANY, ANY, ANY, 3]),
    ('kem_select_', [ANY, ANY, ANY, ANY, ANY, 1088]),
    ('kem_row_inverse', [ANY, ANY, ANY, 3]),
    ('kem_(compress|recover).*avx512$', [ANY, ANY, ANY, ANY, ANY, 3]),
    ('dsa_sample', [ANY, ANY, 5, 0]),
    ('dsa_eta', [ANY, ANY, 0]),
    ('dsa_challenge', [ANY, ANY, 136, 49]),
    ('dsa_r0_', [ANY, AIMED, 0]),
    ('dsa_z_[0-9]', [ANY, ANY, AIMED, 0]),
    ('dsa_hint[0-9]', [ANY, ANY, ANY, 0, AIMED]),
    ('dsa_verify_row', [ANY, ANY, ANY, 0, AIMED]),
]


def arguments(name):
    given = next((a for pattern, a in TABLE if re.search(pattern, name)), [])
    return given + [ANY] * (8 - len(given))
