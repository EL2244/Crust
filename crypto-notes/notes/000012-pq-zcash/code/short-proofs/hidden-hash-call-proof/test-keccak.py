# Checks the scalar Keccak round, round constants and padding of statement.h against reference outputs.
# The public digests of every test statement come from that round. Needs a C compiler and no vector instructions.
import ctypes, hashlib, os, random, subprocess, tempfile

here = os.path.dirname(os.path.abspath(__file__))
wanted = ('static const u64 RCc', 'static const int ROt', '#define PIw', '#define TAG', 'static void kround')
source = 'typedef unsigned long long u64;\n'
source += ''.join(line for line in open(os.path.join(here, 'statement.h')) if line.startswith(wanted))
source += 'void permute(u64*s,int rounds){for(int r=24-rounds;r<24;r++)kround(s,RCc[r]);}\n'
source += 'void call(u64*s,int rounds){s[20]=TAG;permute(s,rounds);}\n'
with tempfile.TemporaryDirectory() as d:
    so = os.path.join(d, 'round.so')
    subprocess.run(['cc', '-shared', '-fPIC', '-x', 'c', '-', '-o', so], input=source.encode(), check=True)
    lib = ctypes.CDLL(so)


def apply(f, block, rounds):
    state = (ctypes.c_uint64 * 25).from_buffer_copy(block.ljust(200, b'\0'))
    f(state, rounds)
    return bytes(state)[:32]


def turboshake128(m):  # one block, domain byte 0x1F
    return apply(lib.permute, (m + b'\x1f').ljust(167, b'\0') + b'\x80', 12)


# RFC 9861, TurboSHAKE128 with D = 0x1F, on the messages of 0, 1 and 17 bytes.
vectors = {
    0: '1e415f1c5983aff2169217277d17bb538cd945a397ddec541f1ce41af2c1b74c',
    1: '55cedd6f60af7bb29a4042ae832ef3f58db7299f893ebb9247247d856958daa9',
    17: '9c97d036a3bac819db70ede0ca554ec6e4c2a1a4ffbfd9ec269ca6a111161233',
}
rng = random.Random(1)
inputs = [rng.randbytes(160) for _ in range(100)]
results = {
    'TurboSHAKE128 vectors of RFC 9861': [turboshake128(bytes(range(n))).hex() == v for n, v in vectors.items()],
    '12-round calls equal TurboSHAKE128 of 160 bytes': [apply(lib.call, m, 12) == turboshake128(m) for m in inputs],
    '24-round calls equal SHAKE128 of hashlib': [apply(lib.call, m, 24) == hashlib.shake_128(m).digest(32) for m in inputs],
}
for name, ok in results.items():
    print('%s: %d/%d' % (name, sum(ok), len(ok)))
raise SystemExit(not all(map(all, results.values())))
