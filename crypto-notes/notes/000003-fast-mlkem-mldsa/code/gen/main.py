"""Writes the assembly files: python3 gen/main.py [file ...], run from the directory code.
ASM in the environment names another directory than asm."""
import importlib
import os
import sys

import addresses
import core

# Each module has files(), which yields core.File objects.
MODULES = ['keccak_x86', 'kem_x86', 'dsa_x86', 'edge_x86',
           'keccak_a64', 'kem_a64', 'dsa_a64', 'dsa_sample_a64', 'edge_a64']


def files(modules=MODULES):
    for name in modules:
        for file in importlib.import_module(name).files():
            yield 'x86_64' if name.endswith('x86') else 'aarch64', file


if __name__ == '__main__':
    wanted = sys.argv[1:]
    for architecture, file in files():
        if not wanted or file.name in wanted:
            text = file.text()
            addresses.check_file(file)
            directory = os.path.join(os.environ.get('ASM', 'asm'), architecture)
            os.makedirs(directory, exist_ok=True)
            with open(f'{directory}/{file.name}.S', 'w') as out:
                out.write(text)
    stale = set(core.searched()) - core.used
    if stale and not wanted:
        sys.exit('orders: no code has the digests ' + ' '.join(sorted(stale)))
