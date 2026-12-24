#!/usr/bin/env python3
"""Prints Witness/Vectors.lean: sighashes and records from scripts/sharing/model.py, for Lean's kernel to recompute.

Each case lists the SHA-256 calls that the model makes, so Lean needs no SHA-256 of its own.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts" / "sharing"))
import model
from model import Input, Tx, le, var

calls, sha = {}, model.sha
model.sha = lambda *parts: calls.setdefault(b"".join(parts), sha(*parts))
h = bytes.fromhex
b = lambda x: f"le {len(x)} 0x{x[::-1].hex() or 0}"
s = lambda x: f"⟨{b(x)}, by decide +kernel⟩"
many = lambda xs: "[" + ", ".join(xs) + "]"
table = lambda: many(f"({b(x)}, {s(y)})" for x, y in calls.items())


def lean(tx, outs):
    ins = (f"⟨⟨{s(x.outpoint)}, {s(le(x.amount, 8))}, {s(x.spk()[1:])}, {s(le(x.sequence, 4))}⟩, {many(map(b, x.witness))}⟩"
           for x in tx.ins)
    return f"⟨{s(le(2, 4))}, {s(le(tx.locktime, 4))}, {many(ins)}, {many(f'⟨{s(a)}, {s(c)}⟩' for a, c in outs)}⟩"


print("import Witness.Reading\n/-! Written by tools/vectors.py. -/\nnamespace Upgrade.Sharing.Witness\n")
chain = Input(h("3cfe8b95d22502698fd98837f83d8d4be31ee3eddd9d1ab1a95654c64604c4d100000000"),
              h("f3778defe5173a9bf7169575116224f961c03c725c0e98b8da8f15df29194b80"),
              [b"", h("206d4ddc0e47d2e8f82cbe2fc2d0d749e7bd3338112cecdc76d8f831ae6620dbe0ac"),
               h("c0924c163b385af7093440184af6fd6244936d1288cbb41cc3812286d3f83a3329")], 20_000, 0xFFFFFFFF, 0x51)
one = [(le(15_000, 8), h("00140de745dc58d8e62e6f47bde30cd5804a82016f9e"))]
two = [(le(1, 8), bytes(range(252))), (le(2, 8), bytes(range(253)))]
pair = [Input(bytes([1]) * 36, bytes([2]) * 32, [b"\x01", bytes(range(253)), b"\xc2"]),
        Input(bytes([3]) * 36, bytes([4]) * 32, [b"\x50", b"\x51", b"\xc2" + bytes(32), b"\x50" + bytes(299)], 7, 9)]
txs = {"chain": (Tx([chain], [a + var(c) for a, c in one]), one), "pair": (Tx(pair, [a + var(c) for a, c in two], 5), two)}
for name, (tx, outs) in txs.items():
    print(f"def {name} : Tx := {lean(tx, outs)}\n")
cases = [("chain", 0, 1, model.NO_CODESEP)]
cases += [("pair", n % 2, t + 0x10 * (n % 3), n) for n, t in enumerate(model.TYPES * 2)]
for n, (name, i, kind, codesep) in enumerate(cases):
    calls.clear()
    m = model.sighash(txs[name][0], i, kind, codesep)
    print(f"theorem sighash_{n} : (describe {name} {i} {kind} {s(le(codesep, 4))}).map (sighash (lookup {table()}) · |>.1) =\n"
          f"    some ({b(m)}) := by decide +kernel\n")
calls.clear()
key, hashes = bytes(range(48)), [bytes([7]) * 32, bytes([8]) * 32]
m = model.list_hash(key, hashes)
print(f"theorem list_hash : (listHash (lookup {table()}) {s(key)} {many(map(s, hashes))}).1 = {b(m)} := by decide +kernel\n")
model.sign.__defaults__ = (300,)  # a short signature
sig = model.sign(key, m)
e = b"\x11" + key + le(2, 1) + b"".join(hashes) + le(len(sig), 2) + sig
assert model.Validator(None).open_record(e + b"x") == (key, set(hashes), len(e))
print(f"theorem record_bytes : Record.bytes ⟨{s(key)}, {many(map(s, hashes))}, {b(sig)}⟩ 0x11 = {b(e)} := by decide +kernel\n")
print("end Upgrade.Sharing.Witness")
