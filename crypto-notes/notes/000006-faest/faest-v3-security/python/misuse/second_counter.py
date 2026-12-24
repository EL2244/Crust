"""A signer passes over its first admissible counter (Section "Three misuses").

    python3 second_counter.py [path/to/faest-ref]

With equal rho the two signatures share everything up to the last challenge, so they open one
tree in two ways. Both are valid; with the argument, the reference verifier confirms that.
The search sees only the public key and the signatures.
"""

import ctypes
import random
from multiprocessing import Pool

from signers import Faest, library, sign
from two_sets import LEVELS, RUNS, recover


class Second(Faest):
    """Takes the second admissible counter."""

    skipped = False

    def open(self, *arguments):
        opening = super().open(*arguments)
        if opening is None or self.skipped:
            return opening
        self.skipped = True
        return None


def valid(F, msg, pk, sig):
    if not library:
        return F.verify(msg, pk, sig)
    size = ctypes.c_size_t
    verify = getattr(library, f"faest_{F.name.lower().replace('-', '_')}_verify")
    return verify(pk[0] + pk[1], msg, size(len(msg)), sig, size(len(sig))) == 0


def run(job):
    mode, name, number = job
    coins = random.Random(repr(job)).randbytes
    F = Faest(name)
    k, pk = F.keygen(coins)
    msg, zero = coins(20), bytes(F.lb)
    first = sign(name, msg, k, pk, zero)
    second = Second(name).sign(msg, k, pk, zero if mode == "deterministic" else coins(F.lb))
    assert first != second and valid(F, msg, pk, first) and valid(F, msg, pk, second)
    return recover(F, F, msg, pk, first, second) == k


if __name__ == "__main__":
    print("First signer and verifier:", "faest-ref" if library else "first/faest.py")
    names = [level + size for level in LEVELS for size in "sf"]
    total = len(names) * RUNS
    with Pool(4) as pool:
        for mode, expected in (("deterministic", total), ("fresh rho", 0)):
            found = sum(pool.map(run, [(mode, name, n) for name in names for n in range(RUNS)], 1))
            assert found == expected
            print(f"PASS {mode}: key recovered in {found} of {total} runs", flush=True)
