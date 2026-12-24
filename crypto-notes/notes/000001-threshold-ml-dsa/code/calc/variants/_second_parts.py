"""Parts that the hosts of second_hosts_inputs.py share: a network with a box, pads, ideal stock signatures, and hosts with a disk and a memory."""
import copy
import functools

from _inputs_kit import *


def lag(points, i, x=0):
    n = d = 1
    for j in points:
        if j != i:
            n, d = n * (x - j) % PRIME, d * (i - j) % PRIME
    return n * pow(d, -1, PRIME) % PRIME


def through(points, x): return sum((y * lag(list(points), i, x) for i, y in points.items()), Lin())


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.box, n.parts, n.words, n.events = [], {}, [], []

    def keyed(n, kind, sk):
        n.sks[flow(32, kind, sk)] = sk
        return flow(32, kind, sk)

    def pad(n, key, cells, *label, off=False):
        """One pad for each cell. A byte cell and its pad give each other away."""
        out = []
        for p, x in enumerate(cells):
            pc = n.F(key, "cell", p, *label)
            if isinstance(x, Lin):
                out.append(x + n.stream(pc, 1, "v")[0] * (-1 if off else 1))
            else:
                out.append(xor(x, pc))
                ct, pl = (x, out[-1]) if off else (out[-1], x)
                n.rule((pc, ct), pl), n.rule((pl, ct), pc)
        return tuple(out)

    def both(n, a, b):
        """The sum of two keys, which shows once both show."""
        n.rule((a, b), xor(a, b))
        return xor(a, b)

    def spans(n, form):
        """True if the view gives the value of this form."""
        n.keyvars, keys = [len(n.var) + len(n.keyvars) + 1], n.keyvars
        hide = {v: (b"", "key", v) for v in keys}
        n.var.update({k: v for v, k in hide.items()})
        n.forms.append(form + Lin({n.keyvars[0]: 1}))
        out = n.fixes()
        n.forms.pop()
        [n.var.pop(k) for k in hide.values()]
        n.keyvars = keys
        return bool(out)

    def signs(n, msg):
        """A signature on msg comes out if the parts of one session, which show nothing else, and the view give the key."""
        for (m, _), parts in n.parts.items():
            if m == msg:
                n.forms.append(sum(parts, Lin()))
                out = n.fixes()
                n.forms.pop()
                if out:
                    return True
        return bool(n.fixes())


def act(*fields):
    """A step. All that a corrupt host holds shows after it, and all that leaves a host goes through the box of the network."""
    def mark(f):
        @functools.wraps(f)
        def run(s, **m):
            k = len(s.net.box)
            try:
                f(s, **m)
            finally:
                s.corrupt and s.bare()
            return s.net.box[k:]
        return step(*fields)(run)
    return mark


class Machine(Party):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.disk, s.mem = dict(id=s.fresh(), left=[]), {}

    def forms(s, rule):
        """For rules on how all parties form a value."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def base(s, ok):
        if not ok and not s.corrupt:
            raise Refused("base")

    def bare(s): s.net.show([s.disk, s.mem])
    def out(s, **m): s.net.box.append(s.net.show(wire(m)))

    def fall(s):
        """A fall shows disk and memory, and the adversary runs the machine from now on."""
        s.corrupt = True
        s.bare()
        return s
