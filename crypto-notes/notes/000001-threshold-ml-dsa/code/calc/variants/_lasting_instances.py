"""Constants of proofs/glaze-lasting-instances.md: sessions and own secrets whose proof may end at sums of three values on [-2, 2]."""
import math

import _lasting_fit as fitter
import _lasting_samples as sampled

# name, cap on slots, d_max, rows, cut, Gram bound in twentieths, hard width, target of the early test, nz, y, pm, g, beta_z, X_0, b_W, bits of an entry of z
FITTED = [
    ("A*", 4096, 4, 57, 59, 27, 15.7, -128.6, (19, 235 * 2**42), (23, 179 * 2**56), (44, 89 * 2**115), (38, 195 * 2**97), 147 * 2**140, 73 * 2**63, 2**111, 74),
    ("B*", 16384, 3, 67, 60, 24, 15.85, -128.6, (18, 161 * 2**42), (23, 85 * 2**57), (45, 215 * 2**113), (38, 197 * 2**97), 161 * 2**144, 223 * 2**63, 2**111, 76),
    ("C*", 65536, 3, 67, 59, 22, 16.05, -128.6, (18, 163 * 2**42), (24, 33 * 2**59), (45, 31 * 2**116), (39, 31 * 2**100), 81 * 2**145, 225 * 2**63, 2**112, 76),
    ("W*", 16384, 3, 69, 60, 24, 15.85, -132.6, (18, 161 * 2**42), (23, 85 * 2**57), (45, 211 * 2**113), (38, 197 * 2**97), 41 * 2**146, 111 * 2**64, 2**111, 76),
]
CLASSES = [dict(fitter.LATE, name=a, deg=256, rank=32, carries=True, slots=n, parties=32, dmax=d, L=math.lcm(*range(1, d + 1)), hashed=0, m=m, t=t, gram=(g, 20), hard=h, target=e,
                nz=nz, y=y, pm=pm, Y=Y, b1=b1, X0=X0, bW=bW, zbits=z) for a, n, d, m, t, g, h, e, nz, y, pm, Y, b1, X0, bW, z in FITTED]
OWN = dict(sampled.C, rank=43, leaf=(2, 17), diff=15, key=25)      # hard width of the secret: SECRET
SECRET, KEY = 5.85, 5.0
ONE = dict(sampled.C, rank=43)                                      # one instance: only the rank moves

# Prices in gates, Core, Rough and with a quantum sieve, from the lattice estimator on at most eight samples for each unknown (margins/tables.py and margins/quoted.py print them): (secret, error, bits of the modulus, rank).
STOCK = (203.8, 181.0, 181.0, 191.8)
PRICE = {
    ("signs", "3.2", 132, 32): (217.2, 191.6, 190.1, 204.8), ("3.2", "185000", 176, 39): (222.9, 196.5, 196.5, 209.6), ("3.2", "2^61", 132, 18): (229.6, None, None, None),
    ("3.2", "3.2", 132, 32): (222.0, 195.9, 195.9, 208.7), ("3.2", "3.2", 176, 42): (217.7, 191.0, 191.0, 205.0), ("3.2", "3.2", 176, 43): (223.6, 197.1, 197.1, 210.3),
    ("3.2", "3.2", 176, 44): (229.5, 203.2, 203.2, 215.6), ("3.2", "3.2", 162, 40): (226.9, 200.6, 200.6, 213.2),
    ("U2", "U2", 132, 32): (217.5, 191.3, 190.7, 204.7), ("U2", "U2", 132, 33): (225.2, 199.4, 198.6, 211.7), ("U2", "U2", 176, 43): (220.2, 193.6, 193.0, 207.3),
    ("U2", "U2", 176, 44): (226.1, 199.7, 199.1, 212.5),
}
