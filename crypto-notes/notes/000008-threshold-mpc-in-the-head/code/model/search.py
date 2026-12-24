"""Symbolic models of protocols and a bounded search for attacks on them.

Values. A value V is a hidden number modulo a prime P together with its
gradient in the unknowns (symbols). Sums, products and quotients are exact,
tests compare the hidden numbers, and "the view determines x" means that the
gradient of x lies in the span of the gradients of the view (the Jacobian
criterion at a random point). Hashes and PRFs are fresh symbols keyed by their
exact inputs; the adversary learns such a symbol once it knows all inputs.

Worlds. A World holds the processes of honest parties, the messages sent, the
state of trusted functionalities, the marks of the monitors and the view of
the adversary. A Model gives the first world, the moves and the checks.

Search. explore tries all paths whose deviations from an honest run cost at
most a bound, and fuzz takes guided random walks. Switches alter a model.
Limits count moves tried, so a run gives the same output on every machine.

The module searchfast (searchfast.c) replaces the inner loops if it is built.
"""
import itertools
import random

try:
    import searchfast
except ImportError:
    searchfast = None

P = 2**61 - 1
SMALL = 1 << 20       # hidden numbers of symbols are at least this, so they differ from small constants
PROTECTED = 1 << 40   # symbols numbered from here on belong to the state of the ideal functionality
MOVES = 10000         # moves tried for each unit of effort

_rng = random.Random(1)
_symbols = {}         # name, or oracle with inputs -> value
_names = {}           # symbol number -> name
_needs = {}           # symbol number of an oracle output -> the secret inputs that give it
_other_needs = {}     # the same output reached from equal inputs with other gradients
_other_log = []       # the entries of _other_needs in the order of creation
_input_forms = set()
_shares = {}
_weights = {}
_EMPTY = {}


class Bad(Exception):
    """A goal of the protocol is violated."""


class Refuse(Exception):
    """The activated party ignores the input, and the move changes nothing."""


class ModelError(Exception):
    """The model itself is wrong, for example the adversary used a value that it does not know."""


# ---- values

def _combine(a, x, b, y):
    """The gradient a x + b y."""
    g = {s: c * a % P for s, c in x.items() if c * a % P}
    for s, c in y.items():
        t = (g.get(s, 0) + c * b) % P
        if t:
            g[s] = t
        else:
            g.pop(s, None)
    return g


class V:
    """A hidden number v with its gradient g, a dictionary from symbol numbers to coefficients."""
    __slots__ = ("v", "g")

    def __init__(self, v, g=_EMPTY):
        self.v, self.g = v % P, g

    def __add__(a, b):
        if not isinstance(b, V):
            return V(a.v + b, a.g)
        return V(a.v + b.v, _combine(1, a.g, 1, b.g))

    __radd__ = __add__

    def __neg__(a):
        return V(-a.v, _combine(-1, a.g, 0, _EMPTY))

    def __sub__(a, b):
        return a + -b

    def __rsub__(a, b):
        return -a + b

    def __mul__(a, b):
        if not isinstance(b, V):
            return V(a.v * b, _combine(b, a.g, 0, _EMPTY))
        return V(a.v * b.v, _combine(b.v, a.g, a.v, b.g))

    __rmul__ = __mul__

    def inverse(a):
        if a.v == 0:
            raise Refuse("division by zero")
        i = pow(a.v, -1, P)
        return V(i, _combine(-i * i, a.g, 0, _EMPTY))

    def __truediv__(a, b):
        return a * (b.inverse() if isinstance(b, V) else pow(b, -1, P))

    def __pow__(a, n):
        result = V(1)
        for _ in range(n):
            result = result * a
        return result

    def __eq__(a, b):
        if isinstance(b, V):
            return a.v == b.v
        return isinstance(b, int) and a.v == b % P

    def __ne__(a, b):
        return not a == b

    def __hash__(a):
        return hash(a.v)

    def __repr__(a):
        if a.v < SMALL:
            return "<%d>" % a.v
        if list(a.g.values()) == [1]:
            return show(*a.g)
        return "<#%04x>" % (a.v & 0xffff)


if searchfast:
    kept = {name: V.__dict__[name] for name in ("inverse", "__truediv__", "__pow__", "__repr__", "__doc__")}
    V = type("V", (searchfast.Value,), dict(__slots__=(), **kept))


def show(s):
    """The name of symbol number s."""
    name = _names[s]
    if isinstance(name, tuple):
        name = ".".join(x if isinstance(x, str) else repr(x) for x in name)
    return name if len(name) < 60 else name[:50] + "~%x" % (s & 0xffff)


def show_gradient(g):
    """A gradient in readable form; k stands for a large coefficient."""
    def factor(c):
        return "" if c == 1 else "-" if c == P - 1 else "%d*" % c if c < 1000 else "k*"
    return " + ".join(factor(c) + show(s) for s, c in sorted(g.items())) or "0"


def const(n):
    return V(n)


def _fresh(name, protected=False):
    s = len(_names) + 1 + (PROTECTED if protected else 0)
    _names[s] = name
    return V(_rng.randrange(SMALL, P), {s: 1})


def sym(name, protected=False):
    """The unknown with this name. Protected unknowns belong to the ideal functionality."""
    x = _symbols.get(("symbol", name))
    if x is None:
        x = _symbols["symbol", name] = _fresh(name, protected)
    elif (min(x.g) >= PROTECTED) != protected:
        raise ModelError("one name, protected and not: %r" % (name,))
    return x


def leaves(x, out=None):
    """All values inside a nested term."""
    if out is None:
        out = []
    if type(x) is V:
        out.append(x)
    elif isinstance(x, dict):
        for k, y in x.items():
            leaves(k, out)
            leaves(y, out)
    elif isinstance(x, (tuple, list, set, frozenset)):
        for y in x:
            leaves(y, out)
    elif x is not None and not isinstance(x, (str, int)):
        raise ModelError("cannot look inside %r" % (type(x),))
    return out


def clone(x):
    """A copy of the mutable containers inside x."""
    if type(x) is dict:
        return {k: clone(v) for k, v in x.items()}
    if type(x) in (list, tuple):
        return type(x)(clone(v) for v in x)
    return set(x) if type(x) is set else x


def _freeze(x):
    t = type(x)
    if t is V:
        return (x.v, frozenset(x.g.items())) if x.g else x
    if t is int:
        return x if x >= 0 else ("-", -x)    # Python hashes -1 and -2 alike
    if t is str:
        return x or ("",)                    # and the empty string like 0
    if t is dict:
        return frozenset((_freeze(k), _freeze(v)) for k, v in x.items())
    if t in (list, tuple):
        return tuple(map(_freeze, x))
    if t in (set, frozenset):
        return frozenset(map(_freeze, x))
    return x


def fingerprint(x):
    """A hash of a nested term that covers the gradients of its values."""
    return hash(_freeze(x))


def _ways(s):
    """The tuples of inputs from which the oracle output s can be computed."""
    return [_needs[s]] + _other_needs.get(s, [])


def oracle(label, *inputs):
    """A random oracle with a domain label, on hashable inputs."""
    key = ("oracle", label, inputs)
    x = _symbols.get(key)
    if x is None:
        x = _symbols[key] = _fresh((label,) + inputs)
    (s,) = x.g
    form = (s, fingerprint(inputs))
    if form not in _input_forms:
        _input_forms.add(form)
        needs = tuple(y for y in leaves(inputs) if y.g)
        if s not in _needs:
            _needs[s] = needs
        elif all(fingerprint(needs) != fingerprint(old) for old in _ways(s)):
            _other_needs.setdefault(s, []).append(needs)
            _other_log.append((s, needs))
    return x


def prf(key, *inputs):
    return oracle("prf", key, *inputs)


class Knowledge:
    """The span of a view, closed under oracles and rules.

    rows: the span in echelon form, by least symbol. A rule "needs give gives"
    waits in watch under the least symbol of the first need that is not yet
    spanned. seen: what has been registered. leaks: the rows that contain
    protected symbols only.
    """
    __slots__ = ("rows", "watch", "seen", "leaks", "others")

    def __init__(self):
        self.rows, self.watch, self.seen, self.leaks = {}, {}, set(), ()
        self.others = len(_other_log)

    def copy(self):
        k = Knowledge()
        k.rows, k.watch, k.seen = dict(self.rows), dict(self.watch), set(self.seen)
        k.leaks, k.others = self.leaks, self.others
        return k

    def reduce(self, g):
        """What remains of the gradient g after elimination; empty if g is spanned."""
        while g:
            least = min(g)
            row = self.rows.get(least)
            if row is None:
                break
            g = _combine(1, g, -g[least], row)
        return g

    def _register(self, x, work):
        """The gradient of x, after adding the rule of each oracle output in it."""
        for s in x.g:
            if s in _needs and s not in self.seen:
                self.seen.add(s)
                for needs in _ways(s):
                    self.wait(needs, {s: 1}, work)
        return x.g

    def wait(self, needs, gives, work, i=0, rest=None):
        """The rule "needs give gives"; rest is what remained of needs[i] at the last try."""
        while i < len(needs):
            g = self.reduce(rest or self._register(needs[i], work))
            if g:
                least = min(g)
                self.watch[least] = self.watch.get(least, ()) + ((needs, gives, i, g),)
                return
            rest = None
            i += 1
        work.append(gives)

    def run(self, work):
        """Adds the items of work: gradients, or lists of terms that the adversary sees."""
        for s, needs in _other_log[self.others:]:
            if s in self.seen and ("shown", s) not in self.seen:
                self.wait(needs, {s: 1}, work)
        self.others = len(_other_log)
        while work:
            x = work.pop()
            if type(x) is list:
                for y in leaves(x):
                    if len(y.g) == 1:
                        (s,) = y.g
                        if s in _needs and s not in self.seen:
                            self.seen.update((s, ("shown", s)))   # a shown output needs no rule
                    work.append(self._register(y, work))
                continue
            g = self.reduce(x)
            if not g:
                continue
            least = min(g)
            if g[least] != 1:
                g = _combine(pow(g[least], -1, P), g, 0, _EMPTY)
            self.rows[least] = g
            if least >= PROTECTED:
                self.leaks += (g,)
            for needs, gives, i, rest in self.watch.pop(least, ()):
                self.wait(needs, gives, work, i, rest)

    def add(self, x):
        self.run([[x]])

    def knows(self, y):
        """Is the value y determined? Changes nothing."""
        new = [s for s in y.g if s in _needs and s not in self.seen]
        for s in new:
            if not any(all(self.knows(z) for z in needs) for needs in _ways(s)):
                return False
        return not self.reduce({s: c for s, c in y.g.items() if s not in new})


if searchfast:
    searchfast.setup(V, _EMPTY, _needs, _other_needs, ModelError, leaves)
    leaves, clone, fingerprint = searchfast.leaves, searchfast.clone, searchfast.fingerprint
    Knowledge.reduce = lambda self, g: searchfast.reduce(self.rows, g)
    Knowledge.knows = lambda self, y: searchfast.knows(self.rows, self.seen, y)


# ---- polynomials and sharings; points are distinct integers

def lagrange(points, x0=0):
    """The Lagrange weights of the points at x0, as a dictionary."""
    key = (tuple(points), x0)
    if key not in _weights:
        weights = {}
        for i in points:
            numerator = denominator = 1
            for j in points:
                if j != i:
                    numerator = numerator * (x0 - j) % P
                    denominator = denominator * (i - j) % P
            weights[i] = numerator * pow(denominator, -1, P) % P
        _weights[key] = weights
    return _weights[key]


def interpolate(values, x0=0):
    """The value at x0 of the polynomial of least degree through {point: value}."""
    weights = lagrange(values, x0)
    return sum((y * weights[i] for i, y in values.items()), const(0))


def evaluate(coefficients, x):
    result = 0
    for c in reversed(coefficients):
        result = c + result * x
    return result


def share(name, x, degree, points):
    """A Shamir sharing of x; the name fixes the random coefficients."""
    key = (name, fingerprint(x), degree, tuple(points))
    if key not in _shares:
        polynomial = [x] + [sym(("coefficient", name, k)) for k in range(1, degree + 1)]
        _shares[key] = {i: evaluate(polynomial, i) for i in points}
    return _shares[key]


# ---- worlds

class Process:
    """An honest party: disk survives a restart, memory does not."""
    __slots__ = ("disk", "memory", "hash")

    def __init__(self, disk, memory):
        self.disk, self.memory, self.hash = disk, memory, None

    def copy(self):
        return Process(clone(self.disk), clone(self.memory))

    def key(self):
        if self.hash is None:
            self.hash = fingerprint((self.disk, self.memory))
        return self.hash


class World:
    """A state of the protocol. Copies share their parts until one of them writes."""
    __slots__ = ("processes", "owned", "sent", "env", "ghost", "draws", "view", "allowed", "owns_view",
                 "owns_allowed", "view_hash", "explained", "secrets", "snapshots", "log", "told", "calls")

    def __init__(self):
        self.processes, self.owned = {}, set()
        self.sent = {}         # messages by kind
        self.env = {}          # state of trusted functionalities
        self.ghost = {}        # marks of the monitors
        self.draws = {}        # number of draws under each name
        self.view, self.allowed = Knowledge(), Knowledge()
        self.owns_view = self.owns_allowed = True
        self.view_hash = 0
        self.explained = 0     # number of leaks already explained by calls of the functionality
        self.secrets, self.snapshots = (), {}
        self.log = None        # a list of lines when a trace is replayed
        self.told = ()         # relations shown by tests in the current move
        self.calls = None

    def copy(self):
        w = World.__new__(World)
        for slot in World.__slots__:
            setattr(w, slot, getattr(self, slot))
        w.processes, w.env, w.ghost, w.told = dict(self.processes), clone(self.env), dict(self.ghost), ()
        w.owned, self.owned = set(), set()
        w.owns_view = w.owns_allowed = self.owns_view = self.owns_allowed = False
        return w

    def key(self):
        """Worlds with equal keys are treated as one state."""
        return fingerprint(({k: p.key() for k, p in self.processes.items()}, self.view_hash, self.env, self.ghost,
                            len(self.allowed.rows), {k: p.key() for k, p in self.snapshots.items()}))

    def say(self, *words):
        if self.log is not None:
            self.log.append(" ".join(map(str, words)))

    # processes

    def add(self, i, disk, memory):
        self.processes[i] = Process(disk, memory)
        self.owned.add(i)

    def process(self, i):
        """Process i, for writing; w.processes[i] is for reading only."""
        if i not in self.owned:
            self.processes[i] = self.processes[i].copy()
            self.owned.add(i)
        p = self.processes[i]
        p.hash = None
        return p

    def attempt(self, step, *args):
        """Runs step(self, *args) inside a move of several steps; on Refuse, undoes it and returns False."""
        w = self.copy()
        try:
            step(w, *args)
        except Refuse:
            for relation in w.told:
                self.learn(relation)
            self.told += w.told
            return False
        w.told = self.told + w.told
        for slot in World.__slots__:
            setattr(self, slot, getattr(w, slot))
        if self.calls:
            self.explain(self.calls)    # leaks are explained step by step
        return True

    def snapshot(self, i):
        self.snapshots = {**self.snapshots, i: self.processes[i].copy()}

    def rollback(self, i):
        self.processes[i] = self.snapshots[i].copy()
        self.owned.add(i)

    def read_disk(self, i):
        self.learn(self.processes[i].disk)

    def draw(self, *name, protected=False):
        """A fresh uniform value."""
        count = self.draws.get(name, 0)
        self.draws = {**self.draws, name: count + 1}
        return sym(name + (count,), protected)

    # the view of the adversary

    def _own_view(self):
        if not self.owns_view:
            self.view, self.owns_view = self.view.copy(), True
        return self.view

    def _is_new(self, entry):
        if entry in self.view.seen:
            return False
        self._own_view().seen.add(entry)
        self.view_hash = (self.view_hash + hash(entry)) % 2**64
        return True

    def learn(self, *x):
        if self._is_new(("learn", fingerprint(x))):
            self.view.add(x)

    def rule(self, needs, gives):
        """A derivation outside the algebra: whoever knows all of needs learns gives."""
        if self._is_new(("rule", fingerprint((needs, gives)))):
            work = []
            self.view.wait(tuple(leaves(needs)), [gives], work)
            self.view.run(work)

    def can(self, x):
        """Can the adversary compute the value x?"""
        if self.view.others < len(_other_log):
            self._own_view().run([])
        return self.view.knows(x)

    def must(self, x):
        if not self.can(x):
            raise ModelError("the adversary uses a value that it does not know: %r" % (x,))

    def test(self, a, b):
        """An honest party tests a == b, and a passed test shows the relation to the adversary."""
        difference = a - b
        if difference == 0 and not self.can(difference):
            self.learn(difference)
            self.told += (difference,)
        return difference == 0

    def send(self, kind, *body):
        """A message that the adversary reads."""
        old = self.sent.get(kind, ())
        if body not in old:
            self.sent = {**self.sent, kind: old + (body,)}
            self.view_hash = (self.view_hash + fingerprint((kind, body))) % 2**64
            self.say("   sends", kind, body)
        self.learn(*body)

    # monitors

    def secret(self, name, *x):
        """No value in x may ever be determined."""
        self.secrets += ((name, x),)

    def allow(self, *x):
        """Outputs of the ideal functionality. Their parts outside protected symbols must be known."""
        if not self.owns_allowed:
            self.allowed, self.owns_allowed = self.allowed.copy(), True
        for y in leaves(x):
            rest = {s: c for s, c in y.g.items() if s < PROTECTED}
            if rest and not self.can(V(SMALL, rest)):
                raise Refuse("input of the functionality not known")
            self.allowed.add(V(y.v, {s: c for s, c in y.g.items() if s >= PROTECTED}))

    def explain(self, calls):
        """Finds legal calls of the functionality whose outputs span all leaks, or raises Bad.

        calls(w) yields (name, outputs, effect) for each call that is legal in w.
        """
        if self.explained == len(self.view.leaks):
            return
        leaks = [g for g in self.view.leaks[self.explained:] if self.allowed.reduce(g)]
        if leaks:
            for slack in (0, 1, 2):
                tries = [400]
                sequence = _find_calls(self, calls, leaks, slack, tries)
                if sequence is not None:
                    break
            else:
                note = "" if tries[0] > 0 else " (limit of the search for calls)"
                raise Bad("leak beyond the functionality%s: %s" % (note, show_gradient(self.allowed.reduce(leaks[0]))))
            for name, outputs, effect in sequence:
                self.allow(outputs)
                self.say("   ideal call", name)
                effect(self)
        self.explained = len(self.view.leaks)

    def once(self, kind, key, value):
        """All values recorded under (kind, key) must be equal."""
        if self.ghost.setdefault((kind, key), value) != value:
            raise Bad("%s: two values for %r" % (kind, key))

    def mark(self, kind, x=True):
        self.ghost[kind] = self.marks(kind) | {x}

    def marks(self, kind):
        return self.ghost.get(kind, frozenset())

    def never(self, condition, message):
        if condition:
            raise Bad(message)


def _unexplained(w, leaks):
    """The rank of the leaks over what is allowed."""
    k = w.allowed.copy()
    before = len(k.rows)
    k.run(list(leaks))
    return len(k.rows) - before


def _find_calls(w, calls, leaks, slack, tries):
    """Legal calls after which the leaks are spanned; at most slack calls may leave the rank as it is."""
    rank = _unexplained(w, leaks)
    candidates = []
    for call in list(calls(w)):
        w2 = w.copy()
        try:
            w2.allow(call[1])
        except Refuse:
            continue
        rank2 = _unexplained(w2, leaks)
        if rank2 == 0:
            return [call]
        candidates.append((rank2, call, w2))
    for rank2, call, w2 in sorted(candidates, key=lambda c: c[0]):
        if (rank2 == rank and not slack) or tries[0] <= 0:
            break
        tries[0] -= 1
        call[2](w2)
        rest = _find_calls(w2, calls, leaks, slack - (rank2 == rank), tries)
        if rest is not None:
            return [call] + rest
    return None


def pick(slots, budget, rng=None, samples=6):
    """Choices of one option from each slot, a list of (cost, option). Yields (cost, options):
    all choices within the budget or, given rng, the first choice and a few random ones."""
    if rng is not None:
        yield from pick([slot[:1] for slot in slots], budget)
        for _ in range(samples):
            choice = [rng.choice(slot) if rng.random() < 2 / max(2, len(slots)) else slot[0] for slot in slots]
            yield sum(cost for cost, _ in choice), tuple(option for _, option in choice)
        return
    for choice in itertools.product(*slots):
        cost = sum(c for c, _ in choice)
        if cost <= budget:
            yield cost, tuple(option for _, option in choice)


def subsets(items, least, most=None):
    for n in range(least, (len(items) if most is None else most) + 1):
        yield from itertools.combinations(items, n)


# ---- models and search

class Model:
    """To be subclassed. Sizes arrive as keyword arguments, and on(name) reads a switch."""
    depth = 60     # longest path
    SWITCHES = {}  # name -> what the switch changes

    def __init__(self, switches=(), **size):
        self.switches, self.read = frozenset(switches), set()
        self.__dict__.update(size)

    def on(self, name):
        if name not in self.read:
            if name not in self.SWITCHES:
                raise ModelError("unknown switch: " + name)
            self.read.add(name)
        return name in self.switches

    def start(self):
        """The first world."""
        raise NotImplementedError

    def moves(self, w, budget, rng):
        """Yields (cost, label, step, *args); step(w2, *args) changes a copy of w.
        Moves of cost 0 are those of an honest coordinator and network."""
        raise NotImplementedError

    def calls(self, w):
        """The legal calls of the functionality; see World.explain."""
        return ()

    def check(self, w):
        for name, x in w.secrets:
            if any(w.can(y) for y in leaves(x)):
                raise Bad("the view determines " + name)
        w.explain(self.calls)

    def at_rest(self, w):
        """Called where no move of cost 0 changes the state: claims on termination and output."""

    def done(self, w):
        """True if an honest run has reached its end, which shows that the model is not void."""
        raise NotImplementedError

    def features(self, w):
        """What makes a state new for fuzz."""
        raise NotImplementedError


class Result:
    def __init__(self, kind):
        self.kind, self.states, self.walks, self.complete = kind, 0, 0, -1
        self.done, self.bad, self.trace = False, None, None

    def violation(self, error, trace):
        self.bad, self.trace = str(error), list(trace)
        return self


def step(model, w, move):
    """The world after the move, or None if the move is refused and shows nothing."""
    w2 = w.copy()
    w2.calls = model.calls
    try:
        move[2](w2, *move[3:])
    except Refuse:
        if not w2.told:
            return None
        told, w2 = w2.told, w.copy()    # what the tests of a refused move showed stays known
        for relation in told:
            w2.learn(relation)
    w2.calls = None
    model.check(w2)
    return w2


def explore(model, bound, limit):
    """All paths whose deviations cost at most b, for b = 0 to bound, within limit moves.
    complete is the largest b that was searched in full."""
    result = Result("explore")
    first = model.start()
    try:
        model.check(first)
    except Bad as error:
        return result.violation(error, [])
    tried = 0
    for b in range(bound + 1):
        best = {first.key(): b}     # state -> greatest budget left on reaching it
        sources, busy = {}, {}      # free moves: predecessors, and a path to each state that has one
        cut = False
        # a frame: world, key, budget left, moves to try, whether a free move applied, move that led here
        stack = [[first, first.key(), b, iter(list(model.moves(first, b, None))), False, None]]
        while stack:
            frame = stack[-1]
            w, key, left, moves = frame[:4]
            move = next(moves, None)
            result.states = max(result.states, len(best))
            try:
                if move is None:
                    if not frame[4]:
                        model.at_rest(w)
                    stack.pop()
                    continue
                if move[0] > left:
                    continue
                if tried >= limit:
                    return result
                tried += 1
                w2 = step(model, w, move)
            except Bad as error:
                return result.violation(error, [f[5] for f in stack[1:]] + ([move] if move else []))
            if w2 is None:
                continue
            key2 = w2.key()
            if key2 == key:
                continue
            if move[0] == 0:
                frame[4] = True
                sources.setdefault(key2, set()).add(key)
                if key not in busy:
                    busy[key] = [f[5] for f in stack[1:]]
            left2 = left - move[0]
            if best.get(key2, -1) >= left2:
                continue
            best[key2] = left2
            result.done = result.done or model.done(w2)
            if len(stack) >= model.depth:
                cut = True
                continue
            stack.append([w2, key2, left2, iter(list(model.moves(w2, left2, None))), False, move])
        # From every state, free moves must be able to reach a state at rest.
        pending = [k for k in sources if k not in busy]
        ending = set(pending)
        while pending:
            for k in sources.get(pending.pop(), ()):
                if k not in ending:
                    ending.add(k)
                    pending.append(k)
        for k in busy:
            if k not in ending:
                return result.violation("free moves never come to rest", busy[k])
        if not cut and result.complete == b - 1:
            result.complete = b
    return result


def fuzz(model, limit, budget=6, deviation=0.25, keep=4000):
    """Random walks from a corpus of states with new features, within limit moves."""
    rng = random.Random(1)
    result = Result("fuzz")
    first = model.start()
    try:
        model.check(first)
    except Bad as error:
        return result.violation(error, [])
    corpus = [(first, (), budget)]
    seen = {model.features(first)}
    tried = 0
    while tried < limit:
        tried += 1
        r = rng.random()
        if r < 0.2:
            w, trace, left = corpus[0]
        elif r < 0.6:
            w, trace, left = rng.choice(corpus)
        else:
            w, trace, left = corpus[-1 - int(rng.random() ** 2 * min(len(corpus), 200))]
        result.walks += 1
        p = rng.choice((deviation / 3, deviation, 2 * deviation))
        for _ in range(model.depth - len(trace)):
            moves = [m for m in model.moves(w, left, rng) if m[0] <= left]
            free, paid = [m for m in moves if m[0] == 0], [m for m in moves if m[0] > 0]
            key, w2, move = w.key(), None, None
            try:
                for _ in range(12):
                    pool = paid if paid and (not free or rng.random() < p) else free
                    if not pool:
                        break
                    kind = rng.choice(sorted({m[1][0] for m in pool}))    # a kind of move first, then a move
                    move = rng.choice([m for m in pool if m[1][0] == kind])
                    pool.remove(move)
                    tried += 1
                    w2 = step(model, w, move)
                    if w2 is not None and w2.key() != key:
                        break
                    w2 = None
                if w2 is None:
                    for move in [m for m in model.moves(w, 0, None) if m[0] == 0]:
                        tried += 1
                        w2 = step(model, w, move)
                        if w2 is not None and w2.key() != key:
                            break
                    else:
                        w2 = move = None
                        model.at_rest(w)
            except Bad as error:
                return result.violation(error, trace + ((move,) if move else ()))
            if w2 is None:
                break
            w, trace, left = w2, trace + (move,), left - move[0]
            result.states += 1
            result.done = result.done or model.done(w)
            features = model.features(w)
            if features not in seen:
                seen.add(features)
                corpus.append((w, trace, left))
                if len(corpus) > keep:
                    del corpus[rng.randrange(1, keep // 2)]
    return result


def replay(model, trace):
    """Runs a trace again and returns its moves and messages as text."""
    lines = []
    w = model.start()
    try:
        for move in trace:
            lines.append("  %d %s" % move[:2])
            w.log = lines
            w = step(model, w, move) or w
        model.at_rest(w)
    except Bad as error:
        lines.append("  violation: %s" % error)
    return "\n".join(lines)


def search(cls, switches, size, factor):
    """Both searches at one size, a tuple (parameters, bound on deviations, effort of explore,
    effort of fuzz). Returns the model and the list of results."""
    parameters, bound, effort_explore, effort_fuzz = size
    model = cls(switches, **parameters)
    results = []
    if effort_explore:
        results.append(explore(model, bound, effort_explore * factor * MOVES))
    if effort_fuzz and not (results and results[-1].bad):
        results.append(fuzz(model, effort_fuzz * factor * MOVES))
    return model, results


def run_unaltered(cls, label, size, factor=1, trace=False):
    """Searches the model as it stands. Returns (violation found, states, random steps,
    honest run ended, text)."""
    model, results = search(cls, (), size, factor)
    parts = ["%d states, complete to cost %d" % (r.states, r.complete) if r.kind == "explore"
             else "%d walks, %d steps" % (r.walks, r.states) for r in results]
    ended = any(r.done for r in results)
    parts.append("honest run ends" if ended else "honest run not reached")
    last = results[-1]
    parts.append("violation in %d moves: %s" % (len(last.trace), last.bad) if last.bad else "no violation")
    text = "%-26s %s" % (label, "; ".join(parts))
    if last.bad and trace:
        text += "\n" + replay(model, last.trace)
    states, steps = (sum(r.states for r in results if r.kind == kind) for kind in ("explore", "fuzz"))
    return bool(last.bad), states, steps, ended, text


def run_altered(cls, switches, sizes, factor=1, trace=False):
    """Searches the model with the switches on, size by size up to the first violation;
    sizes maps labels to sizes. Returns (violation found, text)."""
    name, read = "+".join(switches), False
    for label, size in sizes.items():
        model, results = search(cls, switches, size, factor)
        last = results[-1]
        if last.bad:
            text = "%-37s caught (%s; %s, length %d): %s" % (
                name, label, last.kind, len(last.trace), last.bad[:80])
            return True, text + ("\n" + replay(model, last.trace) if trace else "")
        read = read or set(switches) <= model.read
    if not read:
        raise ModelError("a switch is never read: " + name)
    return False, "%-37s not caught" % name
