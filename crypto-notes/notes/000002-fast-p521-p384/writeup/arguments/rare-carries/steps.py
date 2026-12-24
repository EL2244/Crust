"""The squarings of steps.c, compiled and loaded.  step(name, limbs) gives the new limbs and the places (x, c, w)."""
import ctypes, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
NOTE = HERE + "/../../.."
sys.path.insert(0, NOTE + "/writeup/programs")
from curves import P384, P521


def load(*flags):
    c = NOTE + "/code/small/c"
    with tempfile.TemporaryDirectory() as d:
        subprocess.run([os.environ.get("CC", "cc"), "-O2", "-shared", "-fPIC", "-DFASTP_NO_ASM", "-ffunction-sections", "-fdata-sections", "-Wl,--gc-sections", *flags,
                        "-I" + c, "-I" + NOTE + "/bench/ablations/verification", "-o", d + "/steps.so", HERE + "/steps.c"], check=True)
        return ctypes.CDLL(d + "/steps.so")


library = load("-DRECORD")
count, places = ctypes.c_int.in_dll(library, "count"), (ctypes.c_uint64 * 3 * 64).in_dll(library, "places")
WIDTH = {"branch384": 64, "lossy384": 64, "lossy521": 52}
limbs = lambda name, a: [a >> WIDTH[name] * i & 2**WIDTH[name] - 1 for i in range(10 if WIDTH[name] == 52 else 6)]
value = lambda name, l: sum(x % 2**WIDTH[name] << WIDTH[name] * i for i, x in enumerate(l))


def step(name, l):
    memory = (ctypes.c_uint64 * len(l))(*l)
    count.value = 0
    library[name](memory)
    return list(memory), [tuple(places[i]) for i in range(count.value)]


def right(name, before, after):
    a, z = value(name, before), value(name, after)
    return (z - a * a) % P384.p == 0 if WIDTH[name] == 64 else (z * z - 4 * a**4) % P521.p == 0
