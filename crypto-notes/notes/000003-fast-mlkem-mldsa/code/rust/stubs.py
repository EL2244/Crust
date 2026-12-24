#!/usr/bin/env python3
"""Prints, for Miri, a Rust stand-in for every public C function, from the preprocessed fastpq.h on standard input. A stand-in
borrows all its buffers simultaneously with the lengths and alignments that the header gives, reads the inputs and writes the
outputs."""
import re, sys

header = sys.stdin.read()
NUMBERS = {'unsigned': 'u32', 'int': 'i32', 'size_t': 'usize', 'void': '()'}
sizes = {name: -eval(n) // 64 * -64 for n, name in re.findall(r'_Alignas\(64\) uint8_t \w+\[([\d +*()]+)\]; } (\w+);', header)}
print(f'const KEYS: usize = {sum(sizes.values())};')
sizes['fastpq_sha3'] = 256  # 25 words and five numbers, aligned to 64 bytes
functions = re.findall(r'(\w+) (fastpq_\w+)\(([^)]*)\);', header)
print(f'const FUNCTIONS: usize = {len(functions)};')
for kind, name, parameters in functions:
    found = re.findall(r'(const )?(\w+) (\*?)(\w+)(?:\[(\d+)\])?', parameters)
    declared, body, uses = [], [], []
    for (const, type, star, p, n), after in zip(found, found[1:] + [None]):
        if not star and not n:
            declared.append(f'r#{p}: {NUMBERS[type]}')
            continue
        declared.append(f'r#{p}: *{"const" if const else "mut"} u8')
        if type in sizes:
            body.append(f'aligned(r#{p});')
        body.append(f'let r#{p} = std::slice::from_raw_parts{"" if const else "_mut"}(r#{p}, {sizes.get(type) or n or after[3]});')
        uses.append(f'{"read" if const else "write"}(r#{p});')
    print(f'#[no_mangle]\nunsafe extern "C" fn {name}({", ".join(declared)}) -> {NUMBERS[kind]} {{')
    print(*body, *uses, f'called("{name}") as _' if kind != 'void' else f'called("{name}");', '}', sep='\n')
