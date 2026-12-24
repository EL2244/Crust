"""Classes of inputs for the adapter (see tools/ct/inputs.py)."""
import inputs

FEW = "random", "fixed", "0", "-1", "sparse", "bytes-equal", "0101"


def classes(set, op, name, size, r):
    every = inputs.octets(size, r)
    if name == "Sharing":  # a seed that the adapter expands
        return {k: every[k] for k in FEW[:2]}
    if set not in ("core", "gcm", "mlkem") and op != "keygen":
        return {k: every[k] for k in FEW}


def relations(set, op, plain, r):
    """All secret inputs are zeros or ones at once, where an operation has several."""
    public = {"gcm": (1, 3, 4), "split": (1,), "round1": (0, 3), "decaps": (3, 4)}
    kept, n = public.get(set) or public.get(op, ()), len(plain())
    fill = lambda byte: lambda: [x if i in kept else bytes([byte]) * len(x) for i, x in enumerate(plain())]
    several = n > 1 and not op.startswith(("compare", "check", "round2", "sign")) and (op != "keygen" or set == "mlkem")
    return {"zeros": fill(0), "ones": fill(255)} if several else {}
