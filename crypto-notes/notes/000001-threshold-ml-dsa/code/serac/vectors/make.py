"""Writes src/tables/data.rs from the rules of code/calc/variants/moulin_cores_table.py.

Run:  python3 make.py > ../src/tables/data.rs
"""
import sys
from pathlib import Path

source = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2] / "calc/variants/moulin_cores_table.py"
S = {"__name__": "table"}
exec(source.read_text().split('print("1. The key test')[0], S)
mp, mpf, mexp, q, alias = S["mp"], S["mpf"], S["mexp"], S["q"], S["alias"]


def cells(masses, bits):
    """Thresholds and aliases. A full cell is its own alias, and takes the threshold 0."""
    keep, to, back = alias(masses, bits)
    assert back == masses and all(to[j] == j for j in range(len(keep)) if keep[j] >> bits)
    return [(keep[j] % 2**bits, to[j]) for j in range(len(keep))]


row = lambda pairs: "[" + ", ".join(f"({a}, {b})" for a, b in pairs) + "]"
print("//! Written by vectors/make.py.\n")
print("/// The cells of the nonce: threshold of 60 bits and alias.\n#[rustfmt::skip]")
print(f"pub const NONCE: [(u64, u8); 32] = {row(cells(S['table'](60)[0], 60))};\n")
digits, tops, levels = [], [], []
for k in (320, 384, 480):
    u = mpf(2**17) / (9 * mpf(k) * q / 2**17) / 2**41
    tables = []
    for g in range(10):
        w = [mexp(-u * j * 16**g) for j in range(16)]
        n = [int(x / sum(w) * 2**51 + mpf(1) / 2) for x in w]
        n[0] += 2**51 - sum(n)
        tables.append(row(cells(n, 47)))
    digits.append("[\n    " + ",\n    ".join(tables) + ",\n]")
    tops.append(int(mexp(-u * 2**40) * 2**47 + mpf(1) / 2))
print("/// For the scales 320, 384 and 480, the cells of the ten digits of the coin: threshold of 47 bits and alias.\n#[rustfmt::skip]")
print("pub const DIGITS: [[[(u64, u8); 16]; 10]; 3] = [" + ", ".join(digits) + "];\n")
print("/// The threshold of the top bit of the coin.")
print(f"pub const TOP: [u64; 3] = {tops};")
