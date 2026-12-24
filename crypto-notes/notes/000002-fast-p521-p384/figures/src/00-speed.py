from builds import *
D = {(r['library'], r['curve'], r['op']): float(r['warm_at_scalar_clock']) / 1000 for r in csv.DictReader(open(RESULTS + '/headline.csv'))
     if (r['machine'], r['batch'], r['variant']) == ('ice-lake', '1', '') and r['warm_at_scalar_clock']}
rows = [('AWS-LC', 'aws-lc', 'ref'), ('portable', 'small-portable', 'scalar'), ('mulx', 'small-no-ifma', 'scalar'), ('ifma128', 'small-narrow', '128'), ('avx2', 'small-avx2', '256'), ('ifma', 'small', '256')]
s = SVG(540, 900); alt = []; k = 160 / D['aws-lc', 'P-521', 'verify']; show = lambda v: f"{v:,.0f}"
y = s.title("Cost of ECDH, signing and verification\nby backend", "Thousand cycles per call at the scalar clock, warm, Ice Lake.\nColor: register width. All panels use the same scale.") + 16
for op, name, other in (('ecdh', 'ECDH', 'X25519'), ('sign', 'Signing', 'Ed25519'), ('verify', 'Verification', 'Ed25519')):
    y, a = panel(s, y, name, rows, lambda l, c: D[l, c, op], k, show, x=(112, 290)); v = D['aws-lc', '25519', op]; y -= 8
    s.text(24, y + 15, other, size=15.5, color=P['sub']); s.rect(112, y + 3, v * k, 14, stroke=P['g2'], sw=1.2); s.text(112 + v * k + 5, y + 15, show(v), size=15.5, color=P['sub'])
    alt.append(f"{a}, {other} in AWS-LC {show(v)}"); y += 32
s.h = int(y + 8); s.aria = "Bar chart of thousand cycles per call at the scalar clock, warm, on Ice Lake, for P-384 and P-521, colored by register width, all panels on the same scale. " + ". ".join(alt) + "."
s.save("00-speed"); print(s.aria)
