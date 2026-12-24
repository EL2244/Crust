"""Constants of Frazil on the three parameter sets (proofs/other-sets-frazil.md)."""
from fractions import Fraction
from math import gcd

Q = 8380417
FILTER = {44: 790, 65: 1250, 87: 1880}      # the cap on the squares of c c^*
SMOOTH = {44: (4 * 930 ** 2, 930 ** 2), 65: (32 * 1183 ** 2, 1200 ** 2), 87: (32 * 941 ** 2, 941 ** 2)}      # variances that the noise keeps for a uniform commitment
HOEFF = {44: 9.0, 65: 10.9, 87: 10.9}      # the factor in the margin
# sets_frazil_format.py: the chance of at most omega hints after Pick, on 16 or 64 rows of 512 offsets, by the deviation of all noise on w beside c t_0
WIDTHS = {44: list(range(9000, 15501, 500)), 65: list(range(15000, 21501, 500)), 87: list(range(14000, 20501, 500))}
NEAR = {(44, 16): 64, (44, 64): 64, (65, 16): 390, (65, 64): 390, (87, 16): 390, (87, 64): 400}
FIT = {(44, 16): (.998, .997, .995, .992, .988, .981, .971, .956, .936, .909, .873, .829, .775, .712),
       (44, 64): (.999, .999, .998, .996, .993, .989, .982, .971, .956, .934, .905, .867, .820, .763),
       (65, 16): (.998, .997, .995, .992, .989, .984, .978, .969, .958, .944, .926, .904, .878, .847),
       (65, 64): (.999, .999, .998, .996, .995, .992, .988, .983, .975, .966, .953, .937, .917, .893),
       (87, 16): (.998, .996, .994, .991, .987, .982, .974, .964, .950, .933, .911, .884, .851, .814),
       (87, 64): (.999, .998, .997, .995, .993, .989, .984, .977, .967, .954, .936, .915, .888, .856)}
PRIME = dict.fromkeys((44, 65, 87), 60392640 * Q + 1)      # the prime of the main file serves all rows
LEVELS = {44: (128, 150), 65: (128, 192), 87: (192, 256)}      # advantages at which the loss is read
TAU = {44: 39, 65: 49, 87: 60}


def make(name, form, n, k1, k2, v2, s, t, G, k0, level, alpha, nu, cap):
    """A row on half-integers with one ring for both parts. cap bounds Gamma_0, and nu^2 bounds |c s_1|^2 + (k1 / k2) |c s_2|^2."""
    g, v2 = gcd(k1, k2), Fraction(v2)
    a, v1 = k2 // g, v2 * k2 / k1
    return dict(row=f"{name}/{form}", set=name, form=form, n=n, w=0, k=k2, k1=k1, rho=k1 / k2, weights=(a, k1 // g), var=(str(v1), str(v2)), v=(float(v1), float(v2)), s=s, t=t, m=(4, 5), idx=(3, 4),
                odd=1, G=G, k0=k0, level=level, alpha=alpha, nu=nu, caps=(cap, (a * nu * nu - TAU[name] * cap) ** 2 // (4 * FILTER[name])))


ROW = {(44, 3): make(44, 3, 15, 32, 12, "37/4", (2.1, 1.62), (51, 58), 128, 4, 9.08, 256, 669, 23780),
       (44, 2): make(44, 2, 15, 35, 15, "6", (2.8, 1.75), (47, 56), 16, 1, 9.06, 320, 635, 21580),
       (87, 3): make(87, 3, 16, 168, 35, "39/4", (4.4, 1.6), (40, 63), 128, 4, 9.16, 384, 1402, 121150),
       (87, 2): make(87, 2, 16, 168, 35, "39/4", (4.4, 1.6), (40, 63), 16, 1, 9.16, 384, 1402, 121150),
       (65, 3): make(65, 3, 17, 380, 76, "43/4", (4.2, 1.64), (44, 65), 128, 4, 9.08, 256, 2083, 62900),
       (65, 2): make(65, 2, 17, 380, 76, "43/4", (4.2, 1.64), (44, 65), 16, 1, 9.08, 256, 2083, 62900)}
ROW.update({(n, "2f"): dict(ROW[n, 2], row=f"{n}/2f", G=32) for n in (44, 87, 65)})      # the same tables, with 32 cells
ROW.update({(n, x): dict(ROW[n, 2], row=f"{n}/{x}", form=3, G=G) for n in (44, 87) for x, G in (("3s", 32), ("3u", 16))})      # the tables of two rounds modulo P, for the forms on deposits
forms = lambda name, form: [ROW[name, 3]] if form == 3 else [dict(ROW[name, k], p=p) for k in (2, "2f") for p in (101, 151, 211)]
# the rows of proofs/frazil.md, for controls
_main = dict(set=65, w=1, m=(4, 5), idx=(3, 4), odd=0, rho=12, weights=(1, 12), nu=3140, caps=(138100, 1912958658), rows="main", alpha=256)
MAIN3 = [dict(_main, row="3", form=3, n=17, k=43, var=("8/3", "8"), v=(8 / 3, 8), s=(2.6, 1.7), t=(48, 59), G=128, k0=4, level=9.13)]
MAIN2 = [dict(MAIN3[0], row=r, form=2, n=18, k=86, G=G, k0=1, level=9.12, p=p) for r, G in (("2", 16), ("2f", 32)) for p in (61, 101, 151, 211)]
MAIN2 += [dict(_main, row="2s", form=2, n=17, k=44, var=("34/15", "34/5"), v=(6.8 / 3, 6.8), s=(3.1, 1.72), t=(47, 59), G=32, k0=1, level=9.14, p=p, small=1) for p in (151, 211)]
MAIN3S = [MAIN3[0], dict(MAIN2[-1], row="3s", form=3, small=0)]
FIT[65, "main"] = (.998, .997, .995, .993, .989, .984, .977, .968, .957, .942, .923, .901, .874, .842)
