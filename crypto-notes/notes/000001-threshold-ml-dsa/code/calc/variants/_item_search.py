"""A search over all schedules of up to three honest parties and four batches, for rules on items (it needs a C compiler).

A script gives the rules of one party as moves(state), which yields (name, next state, wait). The last field of a state is the set of calls that
the party has made, as bits, and it only grows. wait[g] is the set of calls that party g must have made before the move. The coordinator picks
each move, so any party may make any move whose wait is met. An event happens when each party has made the calls that the event needs of it.
An event says that a batch goes on, or that an attempt of a batch reads items. A fault is a pair of events that clash, a state that the script
calls bad, a batch that goes on after another batch has read an item that it names (AFTER), or a read for a batch after a later batch that
names the item has gone on (BEFORE). For the items in spared these two skip a batch k once a party g has made a call in left(k)[g].

Faults read only the order of waits and calls at each party. So a party may be replaced by its *short form*, the least deterministic graph with the
same sequences of waits and calls: a move with no wait and no call joins the next move, and states with the same calls and futures merge.
"""
import ctypes as C
import subprocess
import tempfile
from functools import cache, cached_property
from pathlib import Path

import numpy as np

_folder = tempfile.TemporaryDirectory()
subprocess.run(["cc", "-O3", "-shared", "-fPIC", "-o", _folder.name + "/s.so", str(Path(__file__).with_suffix(".c"))], check=True)
_lib = C.CDLL(_folder.name + "/s.so")
_lib.search.restype = C.c_uint64
AFTER, BEFORE = "a batch goes on after another has read an item that it names", "an attempt reads an item after a later batch that names it went on"
_at = lambda a: a.ctypes.data_as(C.c_void_p)


class _Party(C.Structure):
    _fields_ = [(x, C.c_void_p) for x in ("first", "to", "guard", "calls", "bad")]


class _Rules(C.Structure):
    _fields_ = [("parties", C.c_int), ("events", C.c_int)] + [(x, C.c_void_p) for x in ("wait", "need", "left", "batch", "items", "goes", "clash")] + [(x, C.c_int) for x in ("after", "before", "spared")]


class Party:
    """All states that one party reaches if each wait is met. A wait is a name here, which search turns into calls for each party."""

    def __init__(s, start, moves, bad=lambda state: None):
        number, states, s.first, s.to, s.waits, s.names = {start: 0}, [start], [0], [], [], []
        for x in states:
            for name, y, wait in moves(x):
                assert y[-1] & x[-1] == x[-1]
                if y not in number:
                    number[y] = len(states)
                    states.append(y)
                s.to.append(number[y]); s.waits.append(wait); s.names.append(name)
            s.first.append(len(s.to))
        s.first, s.to, s.calls, s.bad = np.array(s.first, np.int32), np.array(s.to, np.int32), np.array([x[-1] for x in states], np.uint64), [bad(x) for x in states]
        s.kinds = list(dict.fromkeys(s.waits))
        s.waits = np.array([s.kinds.index(w) for w in s.waits], np.int32)

    @cached_property
    def short(s):
        first, to, calls, waits = s.first.tolist(), s.to.tolist(), s.calls.tolist(), [s.kinds[w] for w in s.waits]
        silent = lambda x, t: waits[t] is None and calls[to[t]] == calls[x]

        @cache
        def near(x): return frozenset({x}).union(*(near(to[t]) for t in range(first[x], first[x + 1]) if silent(x, t)))

        @cache
        def form(xs):      # the calls so far, a bad name, and each wait with the form that it leads to
            steps = {}
            for x in xs:
                for t in range(first[x], first[x + 1]):
                    if not silent(x, t):
                        steps.setdefault((waits[t], calls[to[t]]), set()).update(near(to[t]))
            key = frozenset((w, form(frozenset(ys))) for (w, _), ys in steps.items()), min((s.bad[x] for x in xs if s.bad[x]), default=None), calls[min(xs)]
            return forms.setdefault(key, len(forms))
        forms = {}
        start = form(near(0))
        keys = list(forms)
        return Party((start, 0), lambda x: ((None, (y, keys[y][2]), w) for w, y in sorted(keys[x[0]][0], key=str)), lambda x: keys[x[0]][1])


def search(parties, wait, events, clash, stop=(), spared=0, left=None):
    """events: (calls of each party, batch, items as bits, whether the batch goes on, label). clash(label, label) names a fault or gives None.
    Gives the faults that were met, the number of states and, if a fault in stop was met, a shortest schedule as (party, move)."""
    H, names, keep = len(parties), [None, AFTER, BEFORE], []
    code = lambda x: names.index(x) if x in names else names.append(x) or len(names) - 1
    kinds = list(dict.fromkeys(k for p in parties for k in p.kinds))
    waits = np.array([wait(k) if k else [0] * H for k in kinds], np.uint64)
    assert H <= 3 and len(events) <= 128 and all(e[1] < 4 for e in events) and all(len(p.calls) < 2 ** 17 for p in parties)
    pairs = np.array([[code(clash(a[4], b[4])) if a is not b and not (a[3] or b[3]) else 0 for b in events] for a in events], np.uint8)
    for p in parties:
        keep.append((np.array([kinds.index(k) for k in p.kinds], np.int32)[p.waits], np.array([code(x) for x in p.bad], np.uint8)))
    table = (_Party * H)(*[_Party(_at(p.first), _at(p.to), _at(g), _at(p.calls), _at(b)) for p, (g, b) in zip(parties, keep)])
    need, (batch, items, goes) = np.array([e[0] for e in events], np.uint64), (np.array([e[i] for e in events], np.int32) for i in (1, 2, 3))
    gone = np.array([left(e[1]) if spared and e[3] else [0] * H for e in events], np.uint64)
    rules, states, path = _Rules(H, len(events), _at(waits), _at(need), _at(gone), _at(batch), _at(items), _at(goes), _at(pairs), 1, 2, spared), C.c_uint64(), np.zeros(999, np.int32)
    found = _lib.search(table, C.byref(rules), C.c_uint64(sum(1 << code(x) for x in stop)), C.byref(states), _at(path))
    steps = path[:list(path).index(-1)][::-1]
    return {x for i, x in enumerate(names) if found >> i & 1}, states.value, [(t & 3, parties[t & 3].names[t >> 2]) for t in steps]
