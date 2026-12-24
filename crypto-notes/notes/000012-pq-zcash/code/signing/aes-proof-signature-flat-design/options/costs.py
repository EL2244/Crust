# Section S12: what the sealed forms cost, and what the bounds give.
# The cycles for one sealed leaf are emulated (seal_cost.c). The rest is computed from them and from the unsealed signers.
import os, random, sys
from math import ceil, log2
os.chdir(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, '../../../shared/cortex-emulator')
import emulator

image = emulator.build('build/seal_cost.elf', ['seal_cost.c', '../../../shared/aes-signer/device/kernels24.s'])
random.seed(1)
run = emulator.run(image, random.randbytes(208))
marks = dict(run['marks'])
eight, six = (marks[2] - marks[1]) / 64, (marks[3] - marks[2]) / 64
print('cycles to seal a leaf: %d with eight products, %d with six; equal results %d' % (eight, six, run['cnt'][0]))


def chain(words):
    """Hash calls for a message of the chain: eight words a call, with one word for the nonce."""
    return ceil((words + 1) / 8)


# name: columns N, opened l, words of the first message, calls in a step (Section S4 in aes-proof-signature-faults), bare signer in M cycles (../device/run.out)
UNSEALED = {'P5 short': (3072, 17, 26, 307, 124.6), 'P5 fast': (1536, 20, 26, 323, 88.1),
            'shown key short': (3328, 15, 12, 235, 86.9), 'shown key fast': (1024, 20, 12, 264, 40.6)}
for name, (n, l, first, calls, cycles) in UNSEALED.items():
    sealed = calls + l + chain(first + 14) - chain(first)   # one call for each opened leaf, and 14 words for y and Theta
    device = cycles + 2 * n * six / 1e6                     # the tree is built twice
    print('%s sealed: %d calls, %.0f M cycles' % (name, sealed, device))
    if name.startswith('P5'):
        # The tag form has the sets of P5. It drops the 8 calls of the commitment and adds one each for pk and x.
        # Its statement is shorter, by one call each in sid and in the first message, and three claims need one call less than five.
        print('tag form %s: %d calls, at most %.0f M cycles' % (name[3:], sealed - 8 + 2 - 3, device))

W = lambda log_n, n=3072: (1 + log_n + log2(n) - 256) / 2
print('Lemma W: 2^%.1f for one signature, 2^%.1f for 2^64; summed over 2^30 keys 2^%.1f' % (W(0), W(64), 30 + W(64)))
# The advantages are taken at t / 2^256 in time t, or at t / 2^128 for a hash that holds only to 128 bits.
# One signature takes nearly 2^15 calls (run.out).
birthday = 2 * 2.0 ** (30 + 128 - 257)
print('Theorem KR, 2^30 keys with 2^64 signatures each: signing 2^%d calls, other terms 2^%.1f;'
      % (94 + 15, log2(birthday + 3 * 2.0 ** (30 + 109 - 256) + 10 / 2.0**128)),
      'vacuous from 2^%d signatures at 128 bits' % (128 - 1 - 30 - 15))
print('true randomness of one sealed P5 signature, short set: %.0f kB' % ((64 * 3072 + 112 + 8 * 27 * 33) / 1e3))
print("Theorem UL': 20 (n + 1) / 2^128 at n = 2^40 is 2^%.1f" % (log2(20) + 40 - 128))
# Among four fixed names, t calls try t/4 keys with six pairs each, which adds 1.5 t / 2^256 to prf*.
print("Theorem UL' at 2^40 pairs and signatures: 2^%.1f for each step, 2^%.1f with four names;"
      % (log2(10) + 40 - 256, log2(10 + 6 * 1.5) + 40 - 256),
      '1/2 at 2^%.1f with free names; 1 at 2^%d at 128 bits' % ((256 - 40 - log2(6)) / 2, 128 - 40 - 3))
signers = 64 + 15   # 2^64 signatures
print('Theorem G, 2^64 signatures under 2^30 keys, before the attacker works: soundness 2^%d (one game) or 2^%d (key guessed);'
      % (signers - 128, signers - 128 + 30), 'ITSR 2^%d; W 2^%.1f' % (1 + signers + 2 * (64 - 127), 1 + 30 + W(64 - 30)))
prf = log2(1.01 * 6) + 30 - 128
print('its PRF terms at 128 bits: 2^%.1f before the attacker works, 1 at 2^%.1f' % (prf + signers, -prf))
print('ITSR reaches 1 at Q = 2^%d for q = 2^64, 2^%d for q = 2^80; twice the sum over 2^30 such keys at 2^%d'
      % (2 * (127 - 64), 2 * (127 - 80), 2 * (127 - 64) - 31))
# 2 (2^15 q)^2 (q / 2^127)^2 = 1
print('its ITSR term with the signers\' calls as quantum queries reaches 1 at q = 2^%.2f' % ((254 - 1 - 30) / 4))
print('chance of a right tag at a new block, q < 2^125: 2^%.2f' % (120 - log2(2 ** 128 - 2 ** 126 - 1)))
