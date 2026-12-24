"""layouts.txt of moulin-unaided."""
from moulin import layout as L
from .tapes import long, nums, words


def layout(name, B):
    return [(name + " counts", nums([B.nc, len(B.pairs), sum(int(o.sum()) for o in B.opened)])),
            (name + " pairs", nums(x for p in B.pairs for x in sorted(p))),
            (name + " opened", long(words(L.opened_runs(B))))]


def layouts():
    kinds = [("key", ("key",)), ("wide key", ("key", 0, True)), ("reshare", ("reshare",))] + [("batch %d" % n, ("batch", n)) for n in range(4, 33, 4)]
    return [line for name, args in kinds for line in layout("layout " + name, L.build(*args))]
