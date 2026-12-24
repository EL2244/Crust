"""Short programs of additions, subtractions and shifts for a set of sums: a plain start, then annealing (circuit.c).

Atoms have a class: 0, or the number of a shift that still has to be applied to them; sums within a class may be made before the shift.
Some atoms are functions of a target and exist only once it is made. Programs that were found are kept in circuits.json;
CIRCUIT_STEPS=n searches on from what is kept, and writes what is better."""
import ctypes as C
import fcntl
import hashlib
import json
import os
import subprocess
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
STORE = os.path.join(HERE, "circuits.json")
KEPT = json.load(open(STORE)) if os.path.exists(STORE) else {}
ATOM, DERIVE, ADD, SUB, SHIFT = range(5)
DONE = set()


def library(name):
    src = os.path.join(HERE, name + ".c")
    so = os.path.join(tempfile.gettempdir(), name + "-%s.so" % hashlib.sha256(open(src, "rb").read()).hexdigest()[:12])
    if not os.path.exists(so):
        subprocess.run([os.environ.get("CC", "cc"), "-O2", "-shared", "-fPIC", "-o", so + str(os.getpid()), src, "-lm"], check=True)
        os.replace(so + str(os.getpid()), so)
    return C.CDLL(so)


ANNEAL = library("circuit").anneal
ANNEAL.restype = C.c_float


def plain(targets, atoms, cls, place, helpers):
    """Nodes that make each target term by term; helpers: sums that are made first and used where they fit whole."""
    nodes, have = {}, []
    count = [len(place)]

    def new(op, a, b):
        nodes[count[0]] = [op, a, b]
        count[0] += 1
        return count[0] - 1
    shifted = {}

    def make(f, at=None):
        f, terms = dict(f), []
        for h, node in sorted(have, key=lambda x: -len(x[0])):
            for s in (1, -1):
                while len(h) > 1 and all(f.get(a, 0) * c * s >= c * c for a, c in h.items()):
                    f = {a: c - s * h.get(a, 0) for a, c in f.items() if c != s * h.get(a, 0)}
                    terms.append((s, node))
        for a, c in f.items():
            x = place[a]
            if cls[a]:
                x = shifted[a] = shifted.get(a) or new(SHIFT, x, x)
            terms += [(1 if c > 0 else -1, x)] * abs(c)
        terms.sort(key=lambda t: -t[0])
        if terms[0][0] < 0 or (len(terms) == 1 and at is not None):
            terms.insert(0, (1, place["zero"]))
        acc = terms[0][1]
        for s, x in terms[1:]:
            acc = new(ADD if s > 0 else SUB, acc, x)
        if at is not None:
            nodes[at] = nodes.pop(acc)
        return acc if at is None else at
    for f in helpers:
        if len(f) > 1:
            s = 1 if max(f.values()) > 0 else -1
            f = {a: s * c for a, c in f.items()}
            have.append((f, make(f)))
    for name, f in targets:
        have.append((f, make(f, place["T", name])))
    return [[i] + v for i, v in nodes.items()]


def narrowed(nodes, place, cls):
    """A program without the shifts of classes that have none."""
    kind, alias = {i: cls.get(a, 0) for a, i in place.items()}, {}

    def of(i):
        if i in nodes and ("seen", i) not in kind:
            kind["seen", i] = 1
            op, a, b = nodes[i]
            c = of(a), of(b)
            kind[i] = 0 if op == SHIFT else c[0]
            if op == SHIFT and not c[0]:
                alias[i] = alias.get(a, a)
        return kind[i]
    for i in nodes:
        of(i)
    to = lambda i: alias[i] if i in alias and i >= len(place) else i
    return [[i, ADD, place["zero"], to(alias[i])] if i in alias else [i, op, to(a), to(b)] for i, (op, a, b) in nodes.items() if i not in alias or i < len(place)]


def find(targets, cls, after, ready, weight, helpers, general=None):
    """general: finer classes, none of them without its shift; what is found for them serves as a start."""
    atoms = sorted(cls, key=str) + ["zero"]
    place = {a: i for i, a in enumerate(atoms)}
    place.update({("T", name): len(atoms) + i for i, (name, _) in enumerate(targets)})
    key = hashlib.sha256(repr(([(n, sorted(f.items(), key=str)) for n, f in targets], sorted(cls.items(), key=str), weight)).encode()).hexdigest()[:16]
    more = int(os.environ.get("CIRCUIT_STEPS", 0))
    if key not in KEPT or (more and key not in DONE):
        DONE.add(key)
        wider = key not in KEPT and general and general != cls
        nodes = KEPT[key][1] if key in KEPT else narrowed(find(targets, general, after, ready, weight, helpers)[1], place, cls) if wider else plain(targets, atoms, cls, place, helpers)
        for steps, hot in ([(more, 0.25)] if more else [(600000, 0.15)] if wider else [(5000000, 0.3)]):
            number = {i: i for i in range(len(place))}
            for x in nodes:
                number.setdefault(x[0], len(number))
            v, c = [0] * 4 * len(number), {i: cls.get(a, 0) for a, i in place.items()}
            for a, i in place.items():
                v[4 * i:4 * i + 4] = [DERIVE, place["T", after[a]], 0, 0] if a in after else [ATOM, int(a == "zero"), 0, c[i]]
            todo = {number[i]: (op, number[a], number[b]) for i, op, a, b in nodes if op >= ADD}

            def kind(i):
                if i in todo and i not in known:
                    known[i] = 0 if todo[i][0] == SHIFT else kind(todo[i][1])
                return known.get(i, c.get(i, 0))
            known = {}
            for i, x in todo.items():
                v[4 * i:4 * i + 4] = list(x) + [kind(i)]
            out = (C.c_int * 6001)()
            got = ANNEAL(len(number), len(place), (C.c_int * len(v))(*v), (C.c_float * len(number))(*[ready.get(a, 0) for a in atoms]), len(targets),
                            (C.c_int * len(targets))(*range(len(atoms), len(place))), C.c_long(steps), C.c_float(hot), C.c_float(weight), C.c_float(1), C.c_uint64(os.getpid() if more else 1), out)
            nodes = [list(out[1 + 4 * k:5 + 4 * k]) for k in range(out[0]) if out[2 + 4 * k] >= ADD]
        if key not in KEPT or got < KEPT[key][0] - 1e-4:
            KEPT[key] = [round(got, 3), nodes]
            with open(STORE + ".lock", "w") as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)
                old = json.load(open(STORE)) if os.path.exists(STORE) else {}
                if key not in old or got < old[key][0]:
                    old[key] = KEPT[key]
                open(STORE, "w").write("{\n" + ",\n".join(f'"{k}": {json.dumps(old[k], separators=(",", ":"))}' for k in sorted(old)) + "\n}\n")
    return place, {x[0]: x[1:] for x in KEPT[key][1]}


def apply(g, targets, cls, after, value, shift, derive, ready=None, weight=0.05, helpers=(), done=lambda name, r: r, general=None):
    """Builds the targets, [(name, {atom: factor})]. value: {atom: register}; shift(register, class); derive(atom, register of its target). Gives {name: register}."""
    if not targets:
        return {}
    place, nodes = find(targets, cls, after, ready or {}, weight, helpers, general)
    atom = {i: a for a, i in place.items()}
    reg, kind = {place[a]: v for a, v in value.items()}, {place[a]: c for a, c in cls.items()}
    reg[place["zero"]] = None

    def get(i):
        if i not in reg:
            if i in nodes:
                op, a, b = nodes[i]
                x, y = get(a), get(b)
                kind[i] = 0 if op == SHIFT else kind.get(a, 0)
                reg[i] = (shift(x, kind[a]) if op == SHIFT else x if y is None else y if x is None and op == ADD else g.sub(x or g.zero(), y) if op == SUB else
                          g.twice(x) if a == b else g.add(x, y))
                if i in atom:
                    reg[i] = done(atom[i][1], reg[i])
            else:
                reg[i] = derive(atom[i], get(place["T", after[atom[i]]]))
        return reg[i]
    return {name: get(place["T", name]) for name, _ in targets}
