#!/usr/bin/env python3
"""Tests model.py at the edges of its encodings, opcodes and limits (Appendix F)."""

from check import A, B, Check, coin, output, record, reference, share, sign_alone, valid
from model import *


def refused(function, *arguments):
    try:
        function(*arguments)
    except Invalid:
        return True
    return False


def runs(*items, stack=(), version=PQC, **rules):
    """Whether a script of these items accepts these arguments."""
    x = coin(script(*items), len(stack), version)
    x.witness[: len(stack)] = stack
    return valid(Tx([x], [output()]), **rules)


h = bytes.fromhex
NUMBERS = {0: "", 1: "01", -1: "81", 127: "7f", 128: "8000", -128: "8080", 255: "ff00", -256: "0081", 2**31 - 1: "ffffff7f", 1 - 2**31: "ffffffff"}
assert all(item(n) == h(b) and number(h(b)) == n for n, b in NUMBERS.items()) and refused(number, bytes(5))
assert [bool(true(h(b))) for b in ("", "00", "80", "0080", "8000", "01", "02", "40", "81")] == [False] * 4 + [True] * 5
assert [compact(n).hex() for n in (0, 252, 253, 65535, 65536)] == ["00", "fc", "fdfd00", "fdffff", "fe00000100"]
assert [script(bytes(n))[:2].hex() for n in (0, 75, 76, 255)] == ["00", "4b00", "4c4c", "4cff"]
assert all(parse(script(0x4D, bytes(n))) == [0x4D, bytes(n)] and refused(parse, script(bytes(n))[:-1]) for n in (1, 75, 76, 255))
print("Numbers, lengths and pushes are encoded as in Bitcoin.")

assert script(SUCCESS, ONE, TWO, DUP2, DROP, DUP, EQUALVERIFY, NUMEQUAL, SHA256, CODESEP, CHECKSIG, CHECKSIGVERIFY, CHECKSIGADD) == h("5051526e7576889ca8abacadba")
assert runs(ONE) and runs(TWO, b"\2", NUMEQUAL) and not runs(ONE, TWO, NUMEQUAL) and not runs(TWO, ONE, NUMEQUAL)
assert runs(DUP, DROP, stack=[b"\1"]) and runs(DUP2, TWO, EQUALVERIFY, ONE, EQUALVERIFY, DROP, DROP, stack=[b"\1", b"\1", b"\2"])
assert runs(SHA256, sha(b"x"), EQUALVERIFY, ONE, stack=[b"x"])
assert not any(runs(SHA256, other, EQUALVERIFY, ONE, stack=[b"x"]) for other in (bytes(32), b"\xff" * 32))
assert not any((runs(), runs(DROP), runs(ONE, ONE), runs(b""), runs(ONE, 0x4F), runs(ONE, 0x61)))
assert runs(SUCCESS) and runs(SUCCESS, ONE, upgraded=True) and not runs(SUCCESS, upgraded=True)
assert not runs(ONE, 0x4F, upgraded=True) and not runs(ONE, 0x61, upgraded=True)
assert runs(version=0xC0) and not runs(version=ECC)
assert runs(*[DROP] * 999, stack=[b"\1"] * 1000) and not runs(*[DROP] * 1000, stack=[b"\1"] * 1001)
assert runs(ONE, *[DROP] * 999, stack=[b"\1"] * 999) and not runs(ONE, *[DROP] * 1000, stack=[b"\1"] * 1000)
assert runs(stack=[b"\1" * 14_121]) and not runs(stack=[b"\1" * 14_122])
assert refused(Input(b"", b"", [b"\xc2"]).parts) and refused(Input(b"", b"", [b"\xc2", b"\x50"]).parts)
assert all(refused(Input(b"", b"", [b"", bytes(n)]).parts) for n in (0, 2, 32, 34))
assert Input(b"", b"", [b"", b"\xc2", b"\x50\1"]).parts() == ([], b"", b"\xc2", b"\x50\1")
x = coin(script(ONE), 0)
assert valid(Tx([x], [])) and not valid(Tx([x, x], [])) and not valid(Tx([], []))
print("Opcodes, leaf versions and limits on the stack act at their edges.")

# Keys: an empty argument fails a check at no charge, and only the listed types and lengths are keys.
EC, empty = bytes(66), lambda key, version, **rules: runs(key, CHECKSIG, DROP, ONE, stack=[b""], version=version, **rules)
assert empty(typed(A), PQC) and empty(typed(A + EC), PQC) and empty(typed(EC), ECC)
assert [typed(k)[0] for k in (A, A + EC, EC)] + [PQC, ECC] == [1, 2, 3, 0xC2, 0xC4] and RESERVED == b"\x7f"
assert not any((empty(typed(EC), PQC), empty(typed(A), ECC), empty(typed(A + EC), ECC), empty(b"\0" + A, PQC), empty(b"\2" + A, PQC), empty(b"\x80" + A, PQC)))
assert empty(RESERVED, PQC) and not empty(RESERVED, PQC, upgraded=True) and empty(RESERVED + A, PQC, upgraded=True)
assert not runs(typed(A), CHECKSIGVERIFY, ONE, stack=[b""]) and not runs(typed(A), CHECKSIG, stack=[b""])
assert runs(b"\x81", typed(A), CHECKSIGADD, b"\x81", NUMEQUAL, stack=[b""])
# An unknown key type costs 50 a check, against a budget of 50 and the witness's bytes.
for pad, fits in (14, True), (13, False):
    items = [DUP, RESERVED, CHECKSIGVERIFY, DUP, RESERVED, CHECKSIGVERIFY, bytes(pad - 12), DROP]
    x = coin(script(*items))
    x.witness[0] = b"\1"
    assert (len(x.witness_bytes()) >= 50) == fits == valid(Tx([x], []))
print("Key types, empty arguments and the budget act at their edges.")


def checked(tx, i, key, arg, version=PQC, **rules):
    """The charge for one check, or None if it fails."""
    try:
        return Validator(tx, Rules(**rules)).check(i, version, typed(key), arg, NO_CODESEP)
    except Invalid:
        return None


tx = share(Tx([coin(script(typed(A), CHECKSIG)) for _ in range(2)], [output()]), [Check(0, 0, A), Check(1, 0, A)])
held, points = tx.ins[0].witness[0], tx.ins[1].witness[0]
assert valid(tx) and not valid(tx, sharing_at_launch=False)
assert checked(tx, 0, A, held) == len(held) == 5893 and checked(tx, 1, A, points) == 50 and checked(tx, 0, A, b"") == 0
assert all(checked(tx, 0, A, arg) is None for arg in (held[:-1], held + b"\0", held[:50], held[:51], held[:49]))
assert all(checked(tx, 1, A, arg) is None for arg in (points[:-1], points + b"\0", reference(0, 2, 0), reference(0, 0, 3), reference(0, 256, 0), reference(0, 0, 256), reference(0, 1, 0)))
assert checked(tx, 1, B, points) is None and checked(tx, 1, B, points, variant="any_key") == 50
assert refused(sighash, tx, 0, FLAGS) and refused(sighash, tx, 1, SINGLE) and not refused(sighash, tx, 0, SINGLE)
assert [k for k in range(256) if not refused(sighash, tx, 0, k)] == sorted(t | f for t in (0, 1, 2, 3, 0x81, 0x82, 0x83) for f in (0, 0x10, 0x20))
for kind in range(256):  # a reference reads a record whatever its type, and nothing else
    tx.ins[0].witness[0] = bytes([kind]) + held[1:] + b"\0"
    assert (checked(tx, 1, A, points) == 50) == (kind - RECORD in TYPES)
for element in held[:-1], held[:114] + le(5778, 2) + held[116:]:
    tx.ins[0].witness[0] = element
    assert checked(tx, 1, A, points) is None
assert refused(Validator(tx).check_shrincs, A, held[50:82], held, len(held) - 1)
implicit = Validator(tx, Rules("implicit")).check_shrincs
assert [refused(implicit, A, b"", arg, len(arg)) for arg in (b"\x20", b"\x10", b"\x10\0", b"\x10\0", b"\x20\0", b"\x20")] == [1, 1, 0, 1, 1, 0]
key = A + EC  # a bare EC signature whose first byte reads as a reference
for locktime in range(9999):
    tx = Tx([coin(script(typed(key), CHECKSIG))], [output()], locktime)
    if (bare := sign(EC, sighash(tx, 0, 0x21), 132))[0] == 0x21:
        break
v = Validator(tx, Rules("implicit"))
v.lists[A] = b"", []
assert bare[0] == 0x21 and refused(v.check, 0, PQC, typed(key), bare, NO_CODESEP)
for kind in TYPES:
    tx = Tx([coin(script(typed(A), CHECKSIG))], [output()])
    sign_alone(tx, Check(0, 0, A, kind))
    assert valid(tx, sharing_at_launch=False)
for key, version in (A + EC, PQC), (EC, ECC):
    tx = Tx([coin(script(typed(key), CHECKSIG), version=version)], [output()])
    sign_alone(tx, Check(0, 0, key))
    arg = tx.ins[0].witness[0]
    assert valid(tx) and checked(tx, 0, key, arg, version) == len(arg)
    assert all(checked(tx, 0, key, a, version) is None for a in (arg[1:], arg[:-1], arg[:1] + b"\0" + arg[1:], arg[:-1] + b"\0", arg[:-1] + b"\xff"))
    for flag in RECORD, REFERENCE:
        assert checked(tx, 0, key, bytes([flag]) + sign(EC, sighash(tx, 0, flag), 132), version) is None
print("Records, references, sighash types and EC parts act at their edges.")
