# costs.py : bytes of the flat design per payment and per day, from the outputs of the wallet proof, the block proof and
# the sizing scripts
import os, re

here = os.path.dirname(os.path.abspath(__file__))
code = os.path.join(here, '../..')
read = lambda p: open(os.path.join(code, p)).read()
upload = {
    k: int(b)
    for k, b in re.findall(
        r'demo(\w+): .*? body (\d+)', read('systems/flat-ledger-theorems/payment-proof/test-sizes.out')
    )
}
block = {
    (int(k), step, int(n)): int(b)
    for k, n, step, b in re.findall(
        r'^base, keyed, K = (\d+), (\d+) payments, entry ([a-z]+)-(?:k\d+-)?\d+: mean (\d+)',
        read('shared/keccak-block-proof/means.out'),
        re.M,
    )
}
STUB, PER_DAY, E = 6 * 52, 1152, 2**15
both = (512 + 4096 - 1) / E  # share of anchors that show two epochs' names
# header, commitments, a and masked change, names
version = lambda n: 28 + 57 * n + 39 + 32 * n * (1 + both)
memo = {'ML-KEM-512': 768 + 80, 'ML-KEM-768': 1088 + 80, 'ML-KEM-1024': 1568 + 80}
on_chain = lambda step, n: version(2) + STUB + block[256, step, n] / n
if __name__ == '__main__':
    print(f'version {version(2):.0f}, stub {STUB}, version of class 4 {version(4):.0f}')
    for step, name in (('base', 'unique decoding'), ('cube', 'cube-root bound'), ('mult', 'polynomial multipliers')):
        print(name + ', on chain without memo at 75 and 910:', *(f'{on_chain(step, n):.0f}' for n in (75, 910)))
    print('with memo at 910:', *(f'{k} {on_chain("base", 910) + m:.0f}' for k, m in memo.items()))
    # class 4 at K = 256 has as many row blocks as class 2 at K = 512
    print(
        'class 4 with three memos at 910:',
        *(f'{k} {version(4) + STUB + block[512, "base", 910] / 910 + 3 * m:.0f}' for k, m in memo.items()),
    )
    tachyon = (
        re.search(r'two inputs, two new notes.*\n.*\n\s+(.*)', read('shared/tachyon-sizes/tachyon_sizes.out'))
        .group(1)
        .replace(',', '')
        .split()
    )
    print('Tachyon at 910 with a memo like ours:', int(tachyon[-1]) + memo['ML-KEM-768'])
    print('uploads over Tachyon\'s:', *(f'{upload[k] / int(tachyon[0]):.0f}' for k in ('128', '256', '512')))
    print(
        'relayed per day at 910 per block, GB:',
        *(f'{910 * PER_DAY * upload[k] / 1e9:.0f}' for k in ('128', '256', '512')),
    )
    held = E + 512 + 4096 - 1 + 100
    for n in (2, 4):
        print(
            f'class {n}: names held at most {held * 910 * n * 32 / 1e9:.1f} GB, in ten years without pruning {3652.5 * PER_DAY * 910 * n * 32 / 1e9:.0f} GB'
        )
