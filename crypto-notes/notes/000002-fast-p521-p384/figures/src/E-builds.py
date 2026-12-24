from builds import *
us = builds('Zen 4')
rows = [('AWS-LC', 'aws-lc', 'ref'), ('portable', 'small-portable', 'scalar'), ('mulx', 'small-no-avx2', 'scalar'), ('avx2', 'small-avx2', '256'), ('ifma', 'small-no-routines', '256')]
s = SVG(540, 900); alt = []
y = s.title("The C implementation by backend", "Microseconds per call, back to back, Zen 4.\nColor: register width. All panels use the same scale.") + 16
for op, name in (('mul_base', '[k]G'), ('ecdh', 'ECDH'), ('sign', 'Signing'), ('verify', 'Verification')):
    more = [('with routine', 'small', '256')] * (op in ('mul_base', 'sign'))      # this core has one routine, [k]G on P-384
    y, a = panel(s, y, name, rows + more, lambda l, c: us(l, c, op), 165 / us('aws-lc', 'P-521', 'verify'), micro); alt.append(a)
s.h = int(y + 8); s.aria = "Bar chart of microseconds per call, back to back, on Zen 4, for P-384 and P-521, all panels on the same scale. " + ". ".join(alt) + "."
s.save("E-builds"); print(s.aria)
