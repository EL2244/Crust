"""MQOM 3.0 and SDitH 3.0 at level 1 as selection signatures."""
from . import mqom, sdith

NAMES = list(mqom.SETS) + list(sdith.SETS)


def load(name, compact=False):
    """The parameter set called name, with the plain or the compact table."""
    if name in mqom.SETS:
        return mqom.MQOM(name, compact)
    return sdith.SDitH(name, compact)
