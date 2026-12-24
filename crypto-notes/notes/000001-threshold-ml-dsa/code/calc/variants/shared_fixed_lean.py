"""Releases of a signer of Pingo that shapes its nonces on values of another active set (proofs/pingo-fixed.md, Table 7).

Run: python3 shared_fixed_lean.py   (five to seven minutes)

The parties are those of shared_fixed_inputs.py. These runs leave out proofs, rotations and idle signers.
"""
from shared_fixed_inputs import *


def lean(fault, drop, seed, count=9000):
    """How far releases lean along c times the difference of the rests of signer 3 in two sets, in deviations of the mean, and the lean of releases that are centred on this difference."""
    net = World(seed, drop)
    lead, total, full, keep = Lead(net, ideal=True, fault=fault, flat=True), [], [], Signer(World(), 3)
    keep.load(store=lead.stores[3])
    gap, var = fft((keep.derive(A_)["rest"] - keep.derive(B_)["rest"]) / 6), np.repeat([lead.var[0], lead.var[1] + 5592406], [1280, 1536])
    while len(total) < count and not net.refused:
        out = lead.start(3) and lead.sign(b"m")
        if out:
            way = ifft(fft(out["c"]) * gap).ravel()
            full.append(np.sqrt(way @ (way / var)))
            total.append(seen(lead, out) @ (way / var) / full[-1])
    return (np.mean(total) * len(total)**0.5, np.mean(full) * len(total)**0.5) if total else None


check("under all rules the tag refuses values of another set", lean(other_set, (), 0) is None)
x, want = lean(other_set, ("set in the tag",), 0)
check("with the set left out of the tag, 9,000 releases lean by %.1f deviations, over 3.5, where %.1f are expected" % (x, want), x > 3.5)
x, _ = lean(same, (), 4)
check("on true values 9,000 releases lean by %.1f deviations, under 3 in size" % x, abs(x) < 3)
sys.exit(1 if bad else 0)
