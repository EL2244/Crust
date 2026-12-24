from builds import *
BASE = [('AWS-LC', 'aws-lc', 'ref'), ('portable', 'small-portable', 'scalar'), ('mulx', 'small-no-avx2', 'scalar')]
CORES = {'Ice Lake': BASE + [('ifma128', 'small-narrow', '128'), ('avx2', 'small-avx2', '256'), ('ifma', 'small', '256')],
         'Zen 3': BASE + [('avx2', 'small-no-routines', '256'), ('with routines', 'small', '256')]}
us = {c: builds(c) for c in CORES}
gain = [us[c]('aws-lc', k, 'verify') / us[c](l, k, 'verify') for c, z in CORES.items() for _, l, _ in z[1:] for k in CURVES]
s = SVG(540, 640); alt = []
y = s.title("ECDSA verification by backend", f"Microseconds per call, back to back. Color: register width.\nSpeedup over AWS-LC: {min(gain):.1f} to {max(gain):.1f}.") + 16
for core, rows in CORES.items():
    y, a = panel(s, y, core, rows, lambda l, c: us[core](l, c, 'verify'), 165 / max(u('aws-lc', 'P-521', 'verify') for u in us.values()), micro); alt.append(a)
s.h = int(y + 8); s.aria = f"Bars of microseconds per ECDSA verification, back to back, for P-384 and P-521, on one scale; the speedup over AWS-LC is {min(gain):.1f} to {max(gain):.1f}. " + ". ".join(alt) + "."
s.save("08-verify"); print(s.aria)
for core, rows in CORES.items(): print(core, [(n, k, round(us[core]('aws-lc', k, 'verify') / us[core](l, k, 'verify'), 2)) for n, l, _ in rows[1:] for k in CURVES])
