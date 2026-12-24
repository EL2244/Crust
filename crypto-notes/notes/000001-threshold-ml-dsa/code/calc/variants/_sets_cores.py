"""The numbers of the three signers' own theorems on each set, in the letters of the entries of code/calc/margins.

Sources: proofs/other-sets-yedoma.md, other-sets-serac.md and other-sets-frazil.md.
"""
CORES = {}

for s, tries, share, ld, means, low, spare in ((44, 4.36, 0.31, -71.5, (315, 171, 172), 127, 281), (87, 3.91, 0.35, -70.5, (506, 235, 195), 255, 281)):
    stat = {"What an attempt shows": "Qp + log2(2**-%d + 3*2**-%d + 2*2**-%d)" % means, "low part of t": str(-low)}
    let = {"Qa": f"Qs + log2({tries})", "Qc": f"max(Qa, Qp + log2({1 / tries:.3f}))"}
    plain = dict(prime=509, over={"ld": ld}, core={
        "let": {**let, "th": f"2**(Qp + ld)*({1 + share} if full and not after else {share})/ln(2)"},
        "stat": {**stat, "draws of the simulator": "Qp - 298 if not Ad or Ad == 2 else Qp + 5 - %d*lp" % (47 if s == 44 else 34),
                 "layout (d)": f"log2(2**Qp + 4*2**G) + 15 - {spare}"}})
    CORES["yedoma", s] = CORES["yedoma, all online", s] = plain

for s, xi, norm, test, lack, p0, order, far, smooth in ((44, 80, 60, 40.5, 69, 0.868, 1024, 221, 273), (87, 81.5, 61.5, 41.5, 69.5, 0.929, 2048, 287, 290)):
    CORES["serac", s] = dict(core={
        "let": {"p0": str(p0), "lack": f"2**-{lack}", "ep": f"2**-{test} + 2**-{norm} + 2*lack + 2**-100", "kap": "log2(1.0044)", "Ln": "2**Qa*T*2**-88.5/ln(2)"},
        "renyi_fn": f"2**Qr*1.01*(2*a*2**-{xi} + lack + a*ep**2*(1 + p0/(2*(1 - p0))))/ln(2)*a/(a - 1)", "renyi_range": [2, order],
        "stat": {"far end": f"1 + Qa - {far}", "matrix does not": str(-smooth)}})

for s, known, smooth, mass, bad, factor, noise, forms in ((44, 213, 273, 440, 243, 1.0016, 89.1, ((256, 177, 0.345), (320, 162, 0.43))),
                                                          (87, 320, 290, 1000, 291, 1.0016, 88.0, ((384, 339, 0.288), (384, 163, 0.294)))):
    for names, (order, far, step) in zip((("frazil", "frazil-robust"), ("frazil, two rounds",)), forms):
        for name in names:
            CORES[name, s] = dict(over={"far": -far}, core={
                "let": {"kap": f"log2({factor})", "Ln": f"2**Qa*M*2**-{noise}/ln(2)"},
                "renyi_fn": f"2**(Qa - 65)*{step}*a/(a - 1)", "renyi_range": [order, order],
                "numbers": [("319", str(known - 1)), ("else 320)", f"else {known})"), ("2**-627", f"2**-{mass}")],
                "stat": {"matrix does not": f"log2(2**-{smooth} + 2**-{bad} + 2**-319)"}})
