"""What is raced: families of formulas, and engines with the options that suit each kind of core."""
D = {"S": "D'"}
# family: (formulas joined by +, feed, doublings a turn)
DOUBLINGS = {
    "textbook": [("dbl-jac-3m5s", {}, 1), ("dbl-jac-4m4s", {}, 1), ("dbl-jacn-neg-4m4s", {}, 1), ("dbl-jac-neg-3m5s", {}, 1)],
    "modified": [("dbl-modified-4m4s", {}, 1), ("dbl-modified-scaled-4m4s", {}, 1), ("dbl-modified-third-4m4s", {}, 1), ("dbl-modified-3m5s", {}, 1), ("dbl-zz-5m3s", {}, 1)],
    "tangent": [("dbl-tangent-4m4s", {}, 1), ("dbl-line3-5m3s", D, 1), ("dbl-lagged-4m4s", {}, 1), ("dbl-ahead-4m4s", {}, 1), ("dbl-line-4m4s", {}, 1)],
    "seven-first": [("dbl-tangent-4m3s", {}, 1), ("dbl-tangent-tripled-4m3s", {}, 1), ("dbl-tangent-cut-4m3s", {}, 1), ("dbl-tangent-open-4m3s", {}, 1)],
    "seven-second": [("dbl-tangent-second-4m3s", {}, 1), ("dbl-tangent-uvf-4m3s", {}, 1), ("dbl-tangent-truey-4m3s", {}, 1)],
    "seven-squares": [("dbl-slope-3m4s", {}, 1), ("dbl-positive-nox-3m4s", {}, 1), ("dbl-quarter-3m4s", {}, 1), ("dbl-halftangent-3m4s", {}, 1), ("dbl-ahead-3m4s", {}, 1),
                      ("dbl-lagged-3m4s", {}, 1)],
    "seven-pair": [("dbl2-slope-5m9s", {}, 2), ("dbl2-slope-differences-5m9s", {}, 2), ("dbl2-tangent-open-7m7s", {}, 2)],
    "six-squares": [("dbl-pairs-2m6s", {}, 1), ("dbl-six-2m6s", {}, 1), ("dbl-ahead-squares-2m6s", {}, 1), ("dbl-two-lane-scaled-2m6s", {}, 1), ("dbl-lagged-2m6s", {}, 1),
                    ("dbl-halftangent-2m6s", {}, 1)],
    "eight-squares": [("dbl-square-rounds-1m8s", {}, 1), ("dbl-squares-1m8s", {}, 1), ("dbl-all-squares-10s", {}, 1)],
    "five-round-pair": [("dbl2-alternating-11m6s", {}, 2), ("dbl2-alternating-9m9s", {}, 2), ("dbl2-5r4", {}, 2), ("dbl2-raw-5r4", {}, 2)],
    "plane": [("plane-dbl-4m4s", {}, 1), ("plane-dbl-one-sum-4m4s", {}, 1), ("plane-dbl-two-terms-5m3s", {}, 1), ("plane-dbl-signs-neg-5m3s", {}, 1)],
    "plane-squares": [("plane-dbl-13s", {}, 1)],
    "complete": [("dbl-complete-rcb-8m3s", {}, 1), ("dbl-projective-two-levels-11m3s", {}, 1)],
}


OUT = {"out": "all"}
# family: (formulas, feed, additions a turn)
ADDITIONS = {
    "run-of-nine": [("chain-add-7m2s", {}, 1), ("chain-add-open-5m2s1d", {"r": "r'"}, 1)],
    "xyzz": [("madd-xyzz-8m2s", {}, 1)],
    "mixed": [("madd-jac-8m3s", {}, 1), ("madd-jac-7m4s", {}, 1)],
    "level-2": [("level-2-pairs", OUT, 2), ("level-2-pairs-positive-later", OUT, 2)],
    "level-4": [("level-4-pairs", OUT, 4)],
    "tree-4": [("tree-4", OUT, 3)],
    "complete": [("madd-complete-rcb-11m", {"X1": "X3", "Y1": "Y3", "Z1": "Z3"}, 1)],
}


FIELD = {n: [("field-" + n, {} if "chain" in n else OUT, 1)] for n in "product square sum product-chain square-chain".split()}


def fits(family, slots):
    """Families that can't be near at this number of multiplications at a time are left out."""
    return {"five-round-pair": slots >= 4, "plane-squares": slots == 8, "eight-squares": slots in (2, 4), "seven-pair": slots <= 2, "six-squares": slots <= 4}.get(family, True)


# short name: (engine for Intel cores, engine for Zen cores)
ENGINES = {
    "p384-128-lanes": ("Ifma384Lanes(2)", "Ifma384Lanes(2, m16=False, raise_by='bytes')"),
    "p384-128-columns": ("Ifma384Columns(2, merge='chain')", "Ifma384Columns(2, m16=False)"),
    "p384-128-row": ("Ifma384Pairs(2)", "Ifma384Pairs(2, merge='shift', lift='bytes')"),
    "p384-256-lanes": ("Ifma384Lanes(4)", "Ifma384Lanes(4, m16=False, raise_by='bytes')"),
    "p384-256-two": ("Ifma384Pairs(4)", "Ifma384Pairs(4, merge='shift', lift='bytes')"),
    "p384-256-row": ("Ifma384Rows(4, 2, bytes=True, start=1)", "Ifma384Rows(4, 2, merge='shift')"),
    "p384-512-lanes": ("Ifma384Lanes(8)", "Ifma384Lanes(8, m16=False, raise_by='bytes')"),
    "p384-512-four": ("Ifma384Pairs(8)", "Ifma384Pairs(8, early=True)"),
    "p384-512-two": ("Ifma384Rows(8, 2, start=1)", "Ifma384Rows(8, 2, right='perm')"),
    "p384-512-row": ("Ifma384Rows(8, 1, start=1)", "Ifma384Rows(8, 1)"),
    "p384-256-vertical": ("Ifma384Lanes(4, True)", "Ifma384Lanes(4, True, m16=False, raise_by='bytes')"),
    "p384-512-vertical": ("Ifma384Lanes(8, True)", "Ifma384Lanes(8, True, m16=False, raise_by='bytes')"),
    "p521-128-lanes10": ("Ten521(2)",) * 2,
    "p521-128-lanes11": ("Ifma521Lanes(2, 11, 2)",) * 2,
    "p521-128-row": ("Tape521(2, 2, cut=2)",) * 2,
    "p521-256-lanes10": ("Ten521(4)",) * 2,
    "p521-256-lanes11": ("Ifma521Lanes(4, 11, 2)",) * 2,
    "p521-256-two": ("Tape521(4, 2, cut=2)",) * 2,
    "p521-256-row": ("Tape521(4)", "Tape521(4, cut=3)"),
    "p521-512-lanes11": ("Ifma521Lanes(8, 11, 1)", "Ifma521Lanes(8, 11, 2)"),
    "p521-512-four": ("Tape521(8, 2, cut=2)",) * 2,
    "p521-512-two": ("Tape521(8)", "Tape521(8, spread='perm')"),
    "p521-512-row": ("Tape521(8, 8)",) * 2,
    "p521-256-vertical11": ("Ifma521Lanes(4, 11, 2, vertical=True)",) * 2,
    "p521-512-vertical11": ("Ifma521Lanes(8, 11, 1, vertical=True)", "Ifma521Lanes(8, 11, 2, vertical=True)"),
    "p521-256-vertical10": ("Ten521(4, True)",) * 2,
    "p521-512-vertical10": ("Ten521(8, True)",) * 2,
}
ENGINES.update({k: (v, v) for k, v in {
    "q384-avx2-lanes": "Fma384Lanes(4)", "q384-avx2-vertical": "Fma384Lanes(4, vertical=True)", "q384-512f-lanes": "Fma384Lanes(8)",
    "q384-512f-vertical": "Fma384Lanes(8, vertical=True, split='chain')", "q384-512f-four": "Fma384Pairs(raw=False)", "q384-512f-four-raw": "Fma384Pairs()",
    "q521-512f-four": "Fma521Pairs(raw=False)", "q521-512f-four-raw": "Fma521Pairs()", "q521-avx2-lanes29": "Int29Lanes(4)", "q521-avx2-vertical29": "Int29Lanes(4, True)",
    "q521-avx2-row58": "Halves58()", "q521-avx2-two29": "Int29Pairs(4)", "q521-avx2-lanes": "Fma521Lanes(4)", "q521-avx2-vertical": "Fma521Lanes(4, vertical=True)",
    "q521-512f-lanes": "Fma521Lanes(8)", "q521-512f-vertical": "Fma521Lanes(8, vertical=True)", "q384-avx2-chain": "Fma384Lanes(4, split='chain')"}.items()})
# ten, eleven and twelve limbs, and the cuts, by layout and width
for bits in (2, 4, 8):
    for way, v in (("lanes", False), ("vertical", True)):
        for name, spec in (("10-digit", "Ten521({}, {})"), ("10-sign", "Sign521({}, {})"), ("11-plain", "Ifma521Lanes({}, 11, 0, vertical={})"),
                           ("11-one-cut", "Ifma521Lanes({}, 11, 1, vertical={})"), ("11-two-cuts", "Ifma521Lanes({}, 11, 2, vertical={})"),
                           ("11-two-cuts-ksq", "Ifma521Lanes({}, 11, 2, vertical={}, ksq=True)"),
                           ("12-one-cut", "Ifma521Lanes({}, 12, 1, vertical={})"), ("12-two-cuts", "Ifma521Lanes({}, 12, 2, vertical={})")):
            ENGINES[f"limbs-{64 * bits}-{way}-{name}"] = (spec.format(bits, v),) * 2
        for name, spec in (("fold-plain", "Ifma384Lanes({}, {}, kara=False)"), ("fold-karatsuba", "Ifma384Lanes({}, {})"), ("fold-columns", "Ifma384Columns({}, {})"),
                           ("montgomery-2", "Mont384({}, {}, steps=2)"), ("montgomery-4", "Mont384({}, {}, steps=4)"), ("montgomery-4-karatsuba", "Mont384({}, {}, steps=4, kara=True)"),
                           ("montgomery-8", "Mont384({}, {}, steps=8)"), ("montgomery-52", "Word384({}, {}, bits=52)"), ("montgomery-50", "Word384({}, {}, bits=50)")):
            ENGINES[f"fields-{64 * bits}-{way}-{name}"] = (spec.format(bits, v),) * 2
for name, spec in (("256-row-11", "Tape521(4)"), ("256-row-11-cut", "Tape521(4, cut=3)"), ("256-row-12", "Tape521(4, 4, 12)"), ("512-two-11", "Tape521(8)"),
                   ("512-two-11-cut", "Tape521(8, cut=3)"), ("512-two-12", "Tape521(8, 4, 12)"), ("512-row-11", "Tape521(8, 8)"), ("512-row-12", "Tape521(8, 8, 12)"),
                   ("512-four-10", "TenPairs521(8)"), ("512-four-11", "Tape521(8, 2)"), ("512-four-11-cut", "Tape521(8, 2, cut=2)"), ("512-four-12-cut", "Tape521(8, 2, 12, cut=2)"),
                   ("256-two-10", "TenPairs521(4)"), ("256-two-11", "Tape521(4, 2)"), ("256-two-11-cut", "Tape521(4, 2, cut=2)"), ("256-two-12-cut", "Tape521(4, 2, 12, cut=2)")):
    ENGINES["limbs-" + name] = (spec,) * 2
# splits of limb products in floating point, and levels of Karatsuba
for width, n in (("avx2", 4), ("512f", 8)):
    for name, spec in (("constants", "split='chain', chain=1, sqchain=1"), ("constants-doubled", "split='chain', sqchain=1, doubled=True"), ("chained", "split='chain'"),
                       ("chained-doubled", "split='chain', doubled=True"), ("chained-one-level", "split='chain', kara=1"), ("chained-schoolbook", "split='chain', kara=0"), ("offset", "split='offset'")):
        ENGINES[f"q384-{width}-vertical-{name}"] = (f"Fma384Lanes({n}, True, {spec})",) * 2
    for cuts, name in enumerate(("schoolbook", "one-cut", "two-cuts")):
        ENGINES[f"q521-{width}-vertical-{name}"] = (f"Fma521Lanes({n}, True, cuts={cuts})",) * 2
ENGINES.update({"q521-avx2-vertical-integers": ENGINES["q521-avx2-vertical29"], "q384-512f-four-pairs": ENGINES["q384-512f-four"], "q521-512f-four-pairs": ENGINES["q521-512f-four"]})

# set open: doublings for one point a lane on P-521, against the second seven-multiplication form
OPEN = ["dbl-tangent-uvf-4m3s", "dbl-tangent-open-4m3s", "dbl2-tangent-open-7m7s", "dbl-positive-3m4s", "dbl-positive-nox-3m4s"]
# set options: comparison: (curve, widths, operations, {form: (name, engine)}); the first form is the baseline
V11, V8 = "Ifma521Lanes({}, 11, vertical=True", "Ifma384Lanes({}, True"
OPTIONS = {
    "squarings": (521, (128, 256, 512), ["square"], {"66 limb products": ("vertical-66", V11 + ")"), "56 limb products": ("vertical-56", V11 + ", ksq=True)"),
                                                     "ten limbs, 55": ("vertical-55", "Ten521({}, True)")}),
    "merges": (521, (256, 512), ["product"], {"shift and addition": ("vertical-shift", V11 + ", merge='shift')"), "start": ("vertical-start", V11 + ")"),
                                              "multiply-add": ("vertical-mad", V11 + ", merge='mad')"), "shift and addition, 7 and 15 units": ("vertical-wide", "sized(" + V11 + ", merge='shift'), 7, 15)")}),
    "bounds": (384, (256, 512), ["product"], {"1 and 1 units, shifts only": ("vertical-shifts", f"sized({V8}, merge='chain', m16=False), 1, 1)"),
                                              **{f"{a} and {b} units": (f"vertical-{a}x{b}", f"sized({V8}, merge='chain'), {a}, {b})") for a, b in ((1, 1), (2, 1), (4, 1), (3, 3))},
                                              "52 bits, schoolbook": ("vertical-16x16", f"sized({V8}, merge='chain', kara=False), 16, 16)")}),
    "folds": (384, (256, 512), ["product", "square"], {"fold and carry in one step": ("vertical-step", V8 + ")"), "fold by multiply-adds": ("vertical-columns", "Ifma384Columns({}, True, cut='')")}),
    "across": (521, (256,), ["square-chain"], {"limb windows": ("row-windows", "Tape521({})"), "broadcast limbs": ("row-broadcast", "Tape521({}, windows=False)"),
                                               "halves of ten limbs": ("two-halves", "TenPairs521({})"), "one a lane": ("vertical-lanes", V11 + ")")}),
    "integers": (521, ("avx2",), ["product", "square"], {"tower, 162": ("vertical-tower", "Int29Lanes(4, True)"), "blocks, 216": ("vertical-blocks", "Int29Lanes(4, True, 'blocks')"),
                                                         "schoolbook, 324": ("vertical-school", "Int29Lanes(4, True, 'school')")}),
}
OPTION = {f"o{c}-{w}-{name}-{k}": (k, form, spec.format(w != "avx2" and w // 64)) for k, (c, ws, _, forms) in OPTIONS.items() for w in ws for form, (name, spec) in forms.items()}
ENGINES.update({name: (x[2],) * 2 for name, x in OPTION.items()})


KINDS = {"textbook": "textbook", "modified": "textbook", "tangent": "tangent", "five-round-pair": "tangent", "seven-first": "seven", "seven-second": "seven", "seven-squares": "seven",
         "seven-pair": "seven", "six-squares": "six squares", "plane": "plane"}
BASE = {(k, c): v for k, v in dict(doubling="textbook", family="modified", points="textbook", additions="mixed", chains="one a lane", orders="timed").items() for c in ("P-384", "P-521")}
BASE.update({("fields", "P-384"): "fold-plain", ("fields", "P-521"): "11-plain"})
BASE.update({("splits", "P-384"): "constants", ("splits", "P-521"): "schoolbook"})
BASE.update({(k, f"P-{x[0]}"): next(iter(x[3])) for k, x in OPTIONS.items()})
BASE["open", "P-521"] = OPEN[0]
ORDERS = ["p384-256-lanes.plane.icx.0", "p384-512-row.tangent.icx.0", "p521-256-row.seven-second.icx.0", "p521-512-two.six-squares.icx.0", "q521-avx2-row58.seven-second.icx.0"]


def per_turn(formula): return next((n for fs in (DOUBLINGS, ADDITIONS) for v in fs.values() for f, _, n in v if f == formula), 1)


def backend(kernel):
    """Curve, backend and multiplications at a time, from the name of a kernel."""
    first, width, layout = kernel.split(".")[0].split("-")[:3]
    curve = {"limbs": "P-521", "fields": "P-384"}.get(first, "P-" + first[1:])
    name = {"avx2": "AVX2", "512f": "AVX-512F"}.get(width, "IFMA-" + width)
    lanes = {"avx2": 4, "512f": 8}.get(width) or int(width) // 64
    return curve, name, dict(row=1, row58=1, two=2, two29=2, four=4).get(layout, lanes)


def cells(r):
    """The rows of vector.csv in which a search takes part: comparison, curve, backend, operation, form."""
    where, timed, engine = (r["curve"], r["backend"]), r["search"].startswith("timed"), r["kernel"].split(".")[0]
    if r["kernel"] in ORDERS:
        yield "orders", *where, r["formula"], r["search"].split("-")[0]
    if not timed:
        return
    if r["set"] == "doublings":
        yield "doubling", *where, "doubling", KINDS[r["family"]]
        yield "family", *where, "doubling", r["family"]
    elif r["set"] == "points":
        yield "points", *where, "doubling", r["family"]
    elif r["set"] == "additions":
        yield "additions", *where, "addition", r["family"]
    elif r["set"] == "open":
        yield "open", *where, "doubling", r["formula"]
    elif r["set"] == "splits":
        yield "splits", *where, r["family"].split("-")[0], engine.split("-", 3)[3] + ("; four at a time; dependent" if "chain" in r["family"] else "")
    elif r["set"] == "options":
        yield OPTION[engine][0], *where, r["family"], "even and odd limbs, 135" if (r["backend"], r["family"]) == ("AVX2", "square") else OPTION[engine][1]
    elif r["set"] == "fields":
        yield "fields", *where, r["family"], engine.split("vertical-")[1]
    else:
        form = {"vertical": "one a lane", "vertical11": "one a lane", "row": "one across lanes", "two": "two across lanes"}[engine.split("-")[2]]
        yield "chains", *where, r["family"].split("-")[0], form + (", dependent" if "chain" in r["family"] else "")
