#!/usr/bin/env python3
"""same.py OUT: the adapters of all builds give the same output on a member of every class, so the procedures of the binary are called as the C declares them."""
import ctypes as C, glob, os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE + "/../../../../tools/ct")
import classes, inputs


class Op(C.Structure):
    _fields_ = [("set", C.c_char_p), ("name", C.c_char_p), ("inputs", C.c_char_p), ("out_len", C.c_size_t), ("flags", C.c_uint), ("work_len", C.c_size_t),
                ("prepare", C.c_void_p), ("run", C.CFUNCTYPE(C.c_int, C.c_void_p, C.c_void_p, C.c_char_p)), ("arg", C.c_void_p), ("len", C.c_size_t)]


class Lib(C.Structure):
    _fields_ = [("abi", C.c_uint), ("name", C.c_char_p), ("n", C.c_size_t), ("ops", C.POINTER(Op))]


out, seen, tables, calls, bad = sys.argv[1], {}, {}, 0, 0
subprocess.run(["cc", "-shared", "-fPIC", "-xc", "-", "-o", out + "/marks.so"], input=b"void ct_mark(void) {} void ct_public(void) {}", check=True)
C.CDLL(out + "/marks.so", C.RTLD_GLOBAL)
for path in sorted(glob.glob(out + "/0/*.so")):
    so = C.CDLL(path)
    so.ct_open.restype = C.POINTER(Lib)
    lib = so.ct_open(b"").contents
    for op in lib.ops[:lib.n]:
        key = op.set.decode(), op.name.decode(), op.inputs.decode()
        data, names = tables[key] = tables.get(key) or inputs.table(*key, 1, classes, members=1)
        size, room = (len(data) - 8) // len(names), C.create_string_buffer(op.out_len + 64)
        at, keep = -C.addressof(room) % 64, op.len if "parts" in path else op.out_len
        for i, name in enumerate(names):
            C.memset(room, 0, len(room))
            got = op.run(C.byref(op), C.addressof(room) + at, data[9 + i * size:8 + (i + 1) * size]), room.raw[at:at + keep]
            calls += 1
            if seen.setdefault((key, i), got) != got or got[0]:
                bad += 1
                print("differs:", lib.name.decode(), *key[:2], name)
print(f"{calls} calls, {bad} differ")
sys.exit(bad != 0)
