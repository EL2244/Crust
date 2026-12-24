"""Classes of inputs for the adapter (see tools/ct/inputs.py)."""
import inputs

FEW = "random", "fixed", "0", "-1", "sparse", "bytes-equal", "0101"
LONG = "one_vector vectors finish keygen presign sign sign_fresh local_presign".split()


def classes(set, op, name, size, r):
    every = inputs.octets(size, r)
    if name == "Coins":  # a seed that the adapter expands
        return {k: every[k] for k in FEW[:2]}
    if op in LONG or name in ("Share", "Pairs", "Seed"):
        return {k: every[k] for k in FEW}


def relations(set, op, plain, r):
    """Both factors are zeros, ones or equal."""
    if op not in ("mul", "dot", "add_products"):
        return {}
    fill = lambda byte: lambda: [bytes([byte]) * len(x) for x in plain()]
    return {"zeros": fill(0), "ones": fill(255), "equal": lambda: plain()[:1] * 2}
