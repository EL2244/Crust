#!/usr/bin/env python3
"""Gates that one trial of a proof of work needs in the fixed circuit of Keccak-p[1600, 12], with controls.

Use: python3 recursion-trial.py

A trial changes one bit of the nonce (nonces run in Gray order) and tests output bits one by one, stopping at the first
that fails. It recomputes only the gates that depend on the changed bit and feed a tested bit. Negations are free.
A trial that passes takes two more calls, which draw the challenge (specs/aggregate-inner-proof.md, sections 1 and 5).
The grinder also runs on bits, beside TurboSHAKE128 of the package pycryptodomex, which is one call of this permutation.
The last lines count table lookups for a call, if rounds are cut after theta and rho is wiring between the steps, and
run a call in this way. A function of 100 bits stands for each of the three tables.
"""
import random
from math import log2

from Cryptodome.Hash import TurboSHAKE128

ROTATE = [[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61], [28, 55, 25, 21, 56], [27, 20, 39, 8, 14]]


def constants():
    """The places that iota negates in each of the rounds 12 to 23."""
    r, out = 1, []
    for _ in range(24):
        out.append(set())
        for j in range(7):
            r = (r << 1 ^ (r >> 7) * 0x71) % 256
            if r & 2:
                out[-1].add((1 << j) - 1)
    return out[12:]


def circuit(rounds, kind=None):
    """kind gets for each gate 0 (a xor b), 1 (its negation) or 2 (not a, and b)."""
    gates, kind = [], [] if kind is None else kind

    def gate(a, b, k=0):
        gates.append((a, b))
        kind.append(k)
        return 1599 + len(gates)
    A = [[[64 * (x + 5 * y) + z for z in range(64)] for y in range(5)] for x in range(5)]
    for iota in constants()[:rounds]:
        C = [[gate(gate(gate(gate(A[x][0][z], A[x][1][z]), A[x][2][z]), A[x][3][z]), A[x][4][z]) for z in range(64)] for x in range(5)]
        D = [[gate(C[x - 1][z], C[(x + 1) % 5][z - 1]) for z in range(64)] for x in range(5)]
        B = [[[0] * 64 for _ in range(5)] for _ in range(5)]
        for x in range(5):
            for y in range(5):
                for z in range(64):
                    B[y][(2 * x + 3 * y) % 5][(z + ROTATE[x][y]) % 64] = gate(A[x][y][z], D[x][z])
        A = [[[gate(B[x][y][z], gate(B[(x + 1) % 5][y][z], B[(x + 2) % 5][y][z], 2), int(x == y == 0 and z in iota)) for z in range(64)] for y in range(5)] for x in range(5)]
    return gates, [A[x][y][z] for y in range(5) for x in range(5) for z in range(64)]


def after(gates, inputs):
    seen = bytearray(1600 + len(gates))
    for i in inputs:
        seen[i] = 1
    for i, (a, b) in enumerate(gates):
        seen[1600 + i] = seen[a] | seen[b]
    return seen


def before(gates, outputs):
    seen = bytearray(1600 + len(gates))
    for o in outputs:
        seen[o] = 1
    for i in range(len(gates) - 1, -1, -1):
        if seen[1600 + i]:
            seen[gates[i][0]] = seen[gates[i][1]] = 1
    return seen


def both(f, b):
    return sum(x & y for x, y in zip(f[1600:], b[1600:]))


one, out1 = circuit(1)
reach = sum(after(one, [0])[o] for o in out1)
print("one round: one input bit reaches %d output bits, at most 33: %s" % (reach, "holds" if 11 <= reach <= 33 else "WRONG"))
print("control, two input bits of distant columns reach at most 33: %s" % ("DID NOT FAIL" if sum(after(one, [0, 32])[o] for o in out1) <= 33 else "fails, as it must"))
kind = []
gates, out = circuit(12, kind)
whole = both(after(gates, range(1600)), before(gates, out))
print("a whole call: %d gates, 2^%.2f; equal to 12 * 6,400: %s" % (whole, log2(whole), "holds" if whole == 76800 else "WRONG"))
TESTED = 13                                   # bits of grinding in the round of degree 3
cones = [before(gates, out[:n]) for n in range(1, TESTED + 1)]
for name, bits in (("all 64 bits of the nonce change", range(64)), ("one bit of the nonce changes", [0])):
    mean = []
    for lane in range(16):
        f = after(gates, [64 * lane + z for z in bits])
        c = [both(f, b) for b in cones]
        mean.append(c[0] + sum((c[i] - c[i - 1]) / 2 ** i for i in range(1, TESTED)) + 2 * whole / 2 ** TESTED)
    print("%s: mean gates of a trial, over the 16 lanes that can hold it: %d to %d, 2^%.2f to 2^%.2f" % (name, min(mean), max(mean), log2(min(mean)), log2(max(mean))))
print("gates for one win in a round of 2^-218.40: 2^%.2f at most; granted at 2^-218 and whole calls: 2^%.2f" % (218.40 + log2(max(mean)), 218 + log2(whole)))
# A circuit cannot stop early. It computes all tested bits, picks one trial that passes out of 128 at 32 gates a trial,
# runs one whole call on it, and loses the other trials of the batch that pass.
kept = (1 - (1 - 2.0 ** -TESTED) ** 128) / (128 * 2.0 ** -TESTED)
fixed = (max(both(after(gates, [64 * lane]), cones[-1]) for lane in range(16)) + 32 + whole / 128) / kept
print("with no early stop, as a circuit on batches of 128 trials: %d gates a trial, 2^%.2f, and a win in 2^%.2f" % (fixed, log2(fixed), 218.40 + log2(fixed)))


def grind(trials, lane, skip=None):
    """Runs the grinder on bits. Gives the mean count of gates, and whether each tested bit equals that of the library."""
    message = bytearray(random.Random(1).randbytes(128))
    block = int.from_bytes(message + b"\x1f" + bytes(38) + b"\x80", "little")
    wire = bytearray([block >> i & 1 for i in range(1600)] + [0] * len(gates))

    def run(todo):
        for i in todo:
            a, b = gates[i]
            wire[1600 + i] = wire[b] & ~wire[a] if kind[i] == 2 else wire[a] ^ wire[b] ^ kind[i]
        return len(todo)
    run(range(len(gates)))
    first = [next((n for n in range(TESTED) if cones[n][1600 + i]), None) for i in range(len(gates))]
    todo, spent, right = {}, 0, True
    for t in range(1, trials + 1):
        bit = 64 * lane + (t & -t).bit_length() - 1
        if bit not in todo:
            f = after(gates, [bit])
            todo[bit] = [[i for i in range(len(gates)) if f[1600 + i] and first[i] == n and i != skip] for n in range(TESTED)]
        wire[bit] ^= 1
        message[bit // 8] ^= 1 << bit % 8
        true = int.from_bytes(TurboSHAKE128.new(data=bytes(message)).read(8), "little")
        for n in range(TESTED):
            spent += run(todo[bit][n])
            right &= wire[out[n]] == true >> n & 1
            if wire[out[n]]:
                break
    return spent / trials, right


spent, right = grind(255, 3)
print("the grinder on 255 nonces in lane 3: %d gates a trial, each tested bit is right: %s" % (spent, "holds" if right and abs(spent / mean[3] - 1) < 0.01 else "WRONG"))
print("control, one gate of round 6 is left as it was: %s" % ("DID NOT FAIL" if grind(255, 3, 6400 * 5)[1] else "fails, as it must"))


def slices(wanted, rho):
    """The slices of the state on which the wanted slices depend after pi, chi and theta (with rho first, if asked)."""
    B = [[[0] * 64 for _ in range(5)] for _ in range(5)]
    for x in range(5):
        for y in range(5):
            for z in range(64):
                B[y][(2 * x + 3 * y) % 5][(z + rho * ROTATE[x][y]) % 64] = z
    chi = lambda x, y, z: {B[(x + i) % 5][y][z] for i in range(3)}
    column = lambda x, z: set().union(*[chi(x % 5, y, z % 64) for y in range(5)])
    return set().union(*[column(x, z) | column(x + 1, z - 1) for x in range(5) for z in wanted])


need = max(len(slices(range(z, z + 3), 0)) for z in range(64))
print("three slices after pi, chi and theta depend on %d slices, %d bits: %s" % (need, 25 * need, "holds" if need == 4 else "WRONG"))
print("control, with rho inside the step they depend on 4: %s" % ("DID NOT FAIL" if len(slices(range(3), 1)) == 4 else "fails, as it must"))


def pi_chi(s):
    b = [0] * 25
    for l in range(25):
        b[l // 5 + 5 * ((2 * (l % 5) + 3 * (l // 5)) % 5)] = s[l]
    return [b[l] ^ (1 - b[l - l % 5 + (l + 1) % 5]) & b[l - l % 5 + (l + 2) % 5] for l in range(25)]


def theta(four):
    par = [[sum(s[x::5]) % 2 for x in range(5)] for s in four]
    return [[four[j][l] ^ par[j][(l + 4) % 5] ^ par[j - 1][(l + 1) % 5] for l in range(25)] for j in range(1, 4)]


def by_tables(block, rho=1):
    """One call on slices. Gives the first lane and the count of lookups."""
    state, count = [[block >> 64 * l + z & 1 for l in range(25)] for z in range(64)], 0

    def layer(state, table, step, back):
        nonlocal count
        new = {}
        for z in range(0, 64, step):
            count += 1
            new.update(zip(range(z, z + step), table([state[(z - back + j) % 64] for j in range(4)])))
        return [new[z] for z in range(64)]
    state = layer(state, theta, 3, 1)
    for r, iota in enumerate(constants()):
        state = [[state[(z - rho * ROTATE[l % 5][l // 5]) % 64][l] for l in range(25)] for z in range(64)]
        flip = [[int(l == 0 and z in iota) for l in range(25)] for z in range(64)]
        if r < 11:
            state = layer(state, lambda four: theta([pi_chi(s) for s in four]), 3, 1)
            flip = [theta([flip[z - 1], flip[z]] * 2)[0] for z in range(64)]   # iota passes through theta as negations
        else:
            state = layer(state, lambda four: [pi_chi(s) for s in four], 4, 0)
        state = [[a ^ b for a, b in zip(s, f)] for s, f in zip(state, flip)]
    return sum(state[z][0] << z for z in range(64)), count


message = random.Random(2).randbytes(128)
block, true = int.from_bytes(message + b"\x1f" + bytes(38) + b"\x80", "little"), int.from_bytes(TurboSHAKE128.new(data=message).read(8), "little")
lane, lookups = by_tables(block)
print("lookups for a call: %d, 2^%.1f, in 13 layers; the first lane is right: %s" % (lookups, log2(lookups), "holds" if lane == true else "WRONG"))
print("control, with no rho the first lane is right: %s" % ("DID NOT FAIL" if by_tables(block, 0)[0] == true else "fails, as it must"))
