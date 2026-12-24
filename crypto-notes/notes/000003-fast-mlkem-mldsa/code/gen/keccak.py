"""The constants of Keccak-f[1600], by the rules of FIPS 202. Lane (x, y) is word x + 5y of the state."""


def offsets():
    """Algorithm 2: the offsets by which rho rotates each lane."""
    offset, x, y = {(0, 0): 0}, 1, 0
    for t in range(24):
        offset[x, y] = (t + 1) * (t + 2) // 2 % 64
        x, y = y, (2 * x + 3 * y) % 5
    return offset


def round_constants():
    """Algorithms 5 and 6."""
    bits, r = [], 1
    for _ in range(7 * 24):
        bits.append(r & 1)
        r = r << 1 ^ (0x171 if r & 0x80 else 0)
    return [sum(bits[7 * i + j] << (2 ** j - 1) for j in range(7)) for i in range(24)]


def pi(x, y):
    """The position to which pi moves lane (x, y)."""
    return y, (2 * x + 3 * y) % 5


RHO, RC = offsets(), round_constants()
LANES = [(x, y) for y in range(5) for x in range(5)]
SOURCE = {pi(*lane): lane for lane in LANES}  # the lane that pi moves to a position
