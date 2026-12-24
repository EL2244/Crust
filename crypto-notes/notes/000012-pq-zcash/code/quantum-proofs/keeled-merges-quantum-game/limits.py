# The limits of the design: the work of Verify, longer pointers, and b = 2^-20 at wider fan-in.
import re
from multiprocessing import Pool
from model import *

YEAR = 31557600


def small_b(case):
    f, nb, rate, l = case
    v, w, n, digest = design(f, nb, rate, l, start=130, b=2.0**-20)
    return (
        f"  fan-in {f}, 2^{nb} blocks, rate 1/{rate} degree {l}: t {v['t']} siblings {v['depth']} on chain {v['public']}"
        f" node {w['node']} digest {w['digest']} n {w['n']} T1 2^{log2(w['T1']):.1f}"
    )


if __name__ == '__main__':
    print('the covers of the opening table, from merge.out')
    found = re.findall(
        r'fan-in (\d+), 2\^(\d+) blocks.*?on chain (\d+) B.*?covers a second ([\d.]+)', open('merge.out').read(), re.S
    )
    for f, nb, public, rate in ((int(a), int(b), int(c), float(d)) for a, b, c, d in found[:3]):
        weights = 2 ** (nb + 9) * PER_STEP  # what budget() allows Verify for one cover
        print(
            f"  fan-in {f}: Verify 2^{log2(weights):.0f} products a merge, 2^{log2(weights*rate):.1f} a second;",
            f"{public*rate/1e6:.2f} MB a second on chain; records of all children 2^{log2(f*weights):.0f} products;",
            f"entries in a year of full covers 2^{log2(f*rate*YEAR):.1f}; on chain with 5-byte pointers {public + f} B",
        )
    print('entries in a year of batches of 1,024 transactions, with their covers: at most 2^%.1f' % (40.5 - 10 + 1))
    print('at b = 2^-20')
    with Pool(3) as pool:
        print('\n'.join(pool.map(small_b, ((8, 16, 64, 7), (64, 20, 64, 7), (64, 20, 16, 4)))))
