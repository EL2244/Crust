"""Bytes of Nilas's messages (specs/nilas.md, Table 3), from the encodings and Table 1.

Run: python3 nilas_sizes.py
"""
import re
from pathlib import Path

rows = []
for line in (Path(__file__).parents[3] / "specs" / "nilas.md").read_text().splitlines():
    f = [x.strip() for x in line.strip("|").split("|")]
    if len(f) == 10 and re.fullmatch(r"\d+", f[0]):
        rows.append((int(f[0]), int(f[4]), int(f[5])))
DIGEST, OPENING, SALT, MOD_Q, KEY, SIGNATURE, TERMS = 64, 48, 32, 6 * 256 * 23 // 8, 1952, 3309, 17
for t, n in [(2, 3), (3, 5), (7, 10), (17, 25), (67, 100)]:
    _, bw, bz = next(r for r in rows if t <= r[0])
    body, response = 6 * 256 * bw // 8, 5 * 256 * bz // 8
    key = (DIGEST + MOD_Q + OPENING + SIGNATURE, TERMS + t + DIGEST * t + SALT + MOD_Q + OPENING * t)
    session = (DIGEST + body + OPENING + response, SALT + DIGEST * t + body + 1 + OPENING * t)
    print(f"{t} of {n}: new key {key[0]}; {key[1]}, session {session[0]}; {session[1]}, "
          f"list {11 + KEY * n}, certificate {1 + t + KEY + TERMS + SIGNATURE * t}")
