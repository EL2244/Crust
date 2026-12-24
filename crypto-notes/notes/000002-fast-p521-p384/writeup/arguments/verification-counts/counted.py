"""The calls of fastp.h through counted.c, on points given by their discrete logarithms.  python3 counted.py DIR builds DIR/counted.so;
the programs find it through the variable COUNTED."""
import ctypes, glob, os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE + "/../../programs")
from curves import CURVES


def signs(k, n, places, start=0):
    """The signs in 2k' - n = start + sum of +-2^i, for 2k' = k modulo n (c/comb.h)."""
    t = (2 * (k * (n + 1) // 2 % n) - n - start + 2**places - 1) // 2
    return [2 * (t >> i & 1) - 1 for i in range(places)]


class Code:
    """One curve at a time: making another ends this one."""
    def __init__(self, c):
        self.c, self.lib = c, ctypes.CDLL(os.environ["COUNTED"])
        self.curve, self.extra, self.work, self.room, self.key = (ctypes.create_string_buffer(1 << 20) for _ in range(5))  # more than each takes
        assert not self.lib.counted(self.curve, self.extra, self.work, c.bits)
        self.counts = (ctypes.c_long * 5).in_dll(self.lib, "counts")

    def call(self, name, *args):
        """(status, products, inversions, runs of ONCE_COMB, of ONCE_KEY, of HALVES_SUM)"""
        before, plain = list(self.counts), name in ("public_key", "verify", "prepare_key", "verify_prepared")
        args = [ctypes.c_size_t(a) if isinstance(a, int) else a for a in args]
        status = getattr(self.lib, "fastp_" + name)(*([self.curve, self.work] if plain else [self.curve, self.extra, self.work]), *args)
        return status, *(x - y for x, y in zip(self.counts, before))

    def point(self, k):
        out = ctypes.create_string_buffer(2 * self.c.size)
        assert not self.call("public_key", out, self.c.i2b(k % self.c.n))[0]
        return out.raw

    def claim(self, a, r, h, s=None):
        """[s]G = R + [h]A for A = [a]G and R = [r]G; true unless s is given."""
        return self.point(a) + self.point(r) + self.c.i2b((r + h * a) % self.c.n if s is None else s) + self.c.i2b(h)

    def batch(self, claims, rnd):
        return self.call("check_claims", self.room, b"".join(claims), rnd.randbytes(16 * len(claims)), len(claims))


if __name__ == "__main__":
    code = HERE + "/../../../code/small/c"
    subprocess.run([os.environ.get("CC", "cc"), "-O2", "-std=gnu99", "-shared", "-fPIC", "-DFASTP_NO_ASM", "-I" + code, "-o", sys.argv[1] + "/counted.so",
                    HERE + "/counted.c"] + [f for f in sorted(glob.glob(code + "/*.c")) if not f.endswith("/curve.c")], check=True)
