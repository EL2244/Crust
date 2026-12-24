"""Plays on the second program of unaided Moulin (code/moulin/unaided/reference), which follows the specifications at full size and meets the crate's vectors.

A Rule names one line of a specification and the change of the program's text that drops it. build() loads the program with these changes and no other.
A Session carries the messages of one run. The adversary is its coordinator: it reads each message, forms each reply, and reads and steers the corrupt processes.
It gets no state of an honest process. Functions whose names begin with judge read such state, and only to test a gain.
A copy of a process is a fork of the operating system's process, in which honest parties that are not hit take no further step.
Sessions run on the lattice engine or on the plain engine of the vectors. The plain engine stands for ideal random values and products. It hides nothing and its final check tests no opened value, so a play may not read its two fields, and a lie inside the program needs the lattice engine wherever the check matters.
"All rules" means those that the second program holds. It leaves out some tests of a host, among them the binding of keys to one committee (section 1) and the sharing in a consent to sign (section 8). A play that needs one adds it by a Rule.
ML-KEM keys, decapsulation and the verifier that judges a forgery come from the package cryptography. The lattice engine needs a C compiler.
"""
import ast
import hashlib
import importlib
import importlib.abc
import importlib.util
import itertools
import os
import pickle
import select
import sys
import traceback
import types
from pathlib import Path

import mpmath  # noqa: F401  (the second program needs it)
import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

import _mldsa65 as stock

SOURCE = Path(__file__).resolve().parents[2] / "moulin" / "unaided" / "reference" / "moulin"
TEXT = {p.stem: p.read_text() for p in SOURCE.glob("*.py") if p.stem != "__init__"}
PLAIN_FIELDS = ("upload", "products")


# ---- The program, whole or with named rules dropped

class Rule:
    """edits holds (module, text that stands once in it, the text in its place)."""

    def __init__(self, name, *edits):
        self.name, self.edits = name, edits


def _imports(text):
    found = set()
    for node in ast.walk(ast.parse(text)):
        if isinstance(node, ast.ImportFrom) and node.level == 1:
            found |= {node.module} if node.module else {a.name for a in node.names}
    return found


class _Loader(importlib.abc.MetaPathFinder, importlib.abc.Loader):
    """Builds share a module if its text and the text of all that it imports are equal."""
    builds, made = {}, {}

    def find_spec(self, fullname, path=None, target=None):
        package, _, name = fullname.partition(".")
        if package in self.builds and name in self.builds[package].text:
            return importlib.util.spec_from_loader(fullname, self, origin=str(SOURCE / (name + ".py")))

    def exec_module(self, module):
        package, _, name = module.__name__.partition(".")
        b = self.builds[package]
        if b.keys[name] in self.made:
            sys.modules[module.__name__] = self.made[b.keys[name]]
            return
        self.made[b.keys[name]] = module
        module.__file__ = str(SOURCE / (name + ".py"))
        exec(compile(b.text[name], module.__file__, "exec"), module.__dict__)


sys.meta_path.append(_Loader())
_numbers = itertools.count()


class Build:
    """Its attributes are the modules of the program."""

    def __init__(self, text):
        self.text, self.package = text, "moulin_build_%d" % next(_numbers)
        needs, self.keys = {m: _imports(t) for m, t in text.items()}, {}
        for m in text:
            seen, todo = set(), [m]
            while todo:
                x = todo.pop()
                if x not in seen:
                    seen.add(x)
                    todo += needs[x]
            self.keys[m] = hashlib.sha256(repr((m, [text[x] for x in sorted(seen)])).encode()).digest()
        sys.modules[self.package] = types.ModuleType(self.package)
        sys.modules[self.package].__path__ = []
        _Loader.builds[self.package] = self

    def __getattr__(self, name):
        if name not in TEXT:
            raise AttributeError(name)
        return importlib.import_module(self.package + "." + name)


def build(*rules):
    text = dict(TEXT)
    for rule in rules:
        for module, old, new in rule.edits:
            if text[module].count(old) != 1:
                sys.exit("the change for '%s' does not apply to %s.py" % (rule.name, module))
            text[module] = text[module].replace(old, new)
    return Build(text)


WHOLE = build()
P, q = WHOLE.field.P, WHOLE.field.q
pack, unpack, mul, fmul, centred, lagrange = (WHOLE.encoding.pack, WHOLE.encoding.unpack, WHOLE.field.mul, WHOLE.field.fmul,
                                              WHOLE.field.centred, WHOLE.field.lagrange)


def finv(a):
    """The inverse in F = F_P[Y]/(Y^3 - 7)."""
    out, a, e = np.array([1, 0, 0]), np.asarray(a) % P, P**3 - 2
    while e:
        out, a, e = fmul(out, a) if e & 1 else out, fmul(a, a), e >> 1
    return out


def framed(text):
    return WHOLE.fips204.format_message(text)


# ---- Processes of the operating system

_frozen = set()        # places that take no further step in this process


def _send(fd, value):
    data = pickle.dumps(value)
    with os.fdopen(os.dup(fd), "wb") as f:
        f.write(len(data).to_bytes(8, "little") + data)


def _take(fd):
    with os.fdopen(os.dup(fd), "rb", buffering=0) as f:
        head = f.read(8)
        if len(head) < 8:
            return ("end", None)
        n, data = int.from_bytes(head, "little"), b""
        while len(data) < n:
            data += f.read(n - len(data))
    return pickle.loads(data)


def _start(work):
    """Runs work() in a fork. Gives a function that waits for its value."""
    r, w = os.pipe()
    sys.stdout.flush()
    pid = os.fork()
    if not pid:
        try:
            _send(w, ("value", work()))
        except BaseException:
            _send(w, ("error", traceback.format_exc()))
        os._exit(0)
    os.close(w)

    def wait():
        kind, value = _take(r)
        os.close(r)
        os.waitpid(pid, 0)
        if kind != "value":
            raise RuntimeError("a fork ended with an error\n%s" % value)
        return value
    wait.fd = r
    return wait


def each(jobs, width=4):
    """The values of the functions in jobs, each run in a fork, a few at a time."""
    out, running, todo = {}, {}, list(enumerate(jobs))
    while todo or running:
        while todo and len(running) < width:
            k, job = todo.pop(0)
            wait = _start(job)
            running[wait.fd] = k, wait
        for fd in select.select(list(running), [], [])[0]:
            k, wait = running.pop(fd)
            out[k] = wait()
    return [out[k] for k in sorted(out)]


class Copy:
    """The state of all processes at this moment. resume(data) runs play(data) on a new copy of it, as often as it is called.
    There the places in good take no step: they are honest and run once."""

    def __init__(self, good, play):
        (self.ask, ask), (tell, self.tell) = os.pipe()[::-1], os.pipe()[::-1]
        sys.stdout.flush()
        self.pid = os.fork()
        if not self.pid:
            os.close(self.ask)
            _frozen.update(id(p) for p in good)
            while True:
                kind, data = _take(ask)
                if kind == "end":
                    os._exit(0)
                try:
                    _send(tell, ("value", _start(lambda: play(data))()))
                except BaseException:
                    _send(tell, ("error", traceback.format_exc()))
        os.close(ask)
        os.close(tell)

    def resume(self, data=None):
        _send(self.ask, ("go", data))
        kind, value = _take(self.tell)
        if kind != "value":
            raise RuntimeError("a copy ended with an error\n%s" % value)
        return value

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        _send(self.ask, ("end", None))
        os.close(self.ask)
        os.close(self.tell)
        os.waitpid(self.pid, 0)


# ---- Sessions

class Session:
    """starts maps an index to (place, function that makes the party's run). Index 0 is the coordinator's run, which follows the public steps.
    New parties of a resharing have the indices above 128."""

    def __init__(self, starts, lattice=False):
        self.lattice, self.places = lattice, {}
        self.gens, self.wait, self.out, self.aborts, self.sent, self.got, self._sums = {}, {}, {}, {}, {}, {}, {}
        for i, (place, make) in starts.items():
            if id(place) not in _frozen:
                self.start(i, place, make)

    def start(self, i, place, make):
        place.build.plain.LATTICE = self.lattice
        self.places[i], self.gens[i] = place, make()
        self.aborts.pop(i, None)
        self._move(i, None)

    def _move(self, i, value):
        if id(self.places[i]) in _frozen:
            raise RuntimeError("party %d is good and runs once" % i)
        try:
            self.wait[i] = self.gens[i].send(value)
            self.sent.setdefault(self.wait[i][1], {})[i] = dict(self.wait[i][3])
        except StopIteration as stop:
            self.wait.pop(i, None)
            self.out[i] = stop.value
        except Exception as e:
            if type(e).__name__ != "Abort":
                raise
            self.wait.pop(i, None)
            self.aborts[i] = e.check

    def round(self):
        """The lowest round in which a party that can still step waits for a reply."""
        return min((w[1] for i, w in self.wait.items() if i and id(self.places[i]) not in _frozen), default=None)

    def message(self, rno, i, name):
        """A field of a message on the wire."""
        if name in PLAIN_FIELDS and not self.lattice:
            raise RuntimeError("the plain engine shows its values in this field")
        return self.sent[rno][i][name]

    def values(self, rno, i, name, m=P):
        data = self.message(rno, i, name)
        return unpack(data, 8 * len(data) // (m - 1).bit_length(), m)

    def put(self, rno, i, name, value):
        """The coordinator takes this value as the field of party i, whoever made it."""
        self.sent.setdefault(rno, {}).setdefault(i, {})[name] = value
        self._sums.pop(rno, None)

    def memory(self, i):
        """The variables of a corrupt process, the outermost function first."""
        if not self.places[i].corrupt:
            raise RuntimeError("party %d is honest" % i)
        return _variables(self.gens[i])

    def reply(self, to):
        """The reply that the messages in hand give."""
        rno = self.wait[to][1]
        have = [i for i, w in self.wait.items() if w[1] == rno]
        fields = self.wait[min(have)][2]
        return dict(WHOLE.net.reply_to(fields, self.sent[rno], to, to > 128, self._sums.setdefault(rno, {})))

    def give(self, to, reply):
        self.got.setdefault(self.wait[to][1], {})[to] = reply
        self._move(to, reply if to == 0 or self.wait[to][0] != "last" else None)

    def step(self, lie=None, only=None):
        """Answers the lowest open round. lie(round, receiver, reply) gives the reply that is sent, or None to send none."""
        rno = self.round()
        to = [i for i in sorted(self.wait) if self.wait[i][1] == rno and id(self.places[i]) not in _frozen and (only is None or i in only)]
        replies = {i: self.reply(i) if i == 0 or self.wait[i][0] != "last" else {} for i in to}
        moved = False
        for i in to:
            if 0 in self.aborts and not lie:        # an honest coordinator sends no reply once its own run has failed a check
                break
            reply = lie(rno, i, replies[i]) if lie else replies[i]
            if reply is not None:
                self.give(i, reply)
                moved = True
        return moved

    def run(self, until=None, lie=None, only=None):
        """Steps until the messages of this round are out, a party aborts or nothing moves. Gives the session."""
        while self.round() is not None and (until is None or self.round() < until) and not any(self.aborts):
            if not self.step(lie, only):
                break
        return self

    def passed(self):
        return not self.aborts and not self.wait


def onward(rno, to, reply):
    """The coordinator tells no lie, and goes on when its own run has failed a check."""
    return reply


def _variables(gen):
    out = {}
    while gen is not None and gen.gi_frame is not None:
        for k, v in gen.gi_frame.f_locals.items():
            out.setdefault(k, v)
        gen = gen.gi_yieldfrom
    return out


def shifted(data, delta, m=P):
    """A packed vector plus delta."""
    return pack((unpack(data, len(delta), m) + delta) % m, m)


def pad(i, S, keys, n, m, purpose, *inp):
    """The zero-share of party i from the pairwise keys that the adversary holds. A key that it lacks is guessed as zeros."""
    run = WHOLE.channel.Run(i, S, keys={j: keys.get(j, bytes(32)) for j in S if j != i})
    return run.zs(n, m, purpose, *inp)


# ---- Committees

class Source:
    """A random source. After repeat(k) its next string is the one that it gave at call k."""

    def __init__(self, name):
        self.name, self.given, self.next = name, [], []

    def __call__(self, n):
        self.given.append(self.next.pop(0) if self.next else hashlib.shake_256(("%s/%d" % (self.name, len(self.given))).encode()).digest(n))
        return self.given[-1]

    def repeat(self, k=-1):
        self.next.append(self.given[k])


def place(b, i, name, corrupt=False, for_keygen=True):
    """A party with fresh keys, which runs the build b."""
    p = b.party.identity(i, hashlib.shake_256(("identity/" + name).encode()).digest(64), for_keygen)
    p.build, p.corrupt, p.rand, p.serves = b, corrupt, Source(name), None
    return p


class Group:
    """A committee with its places and a coordinator. Honest parties run the build b, and corrupt ones the build cheat if it is given.
    approve names the parties whose applications consent, and corrupt parties always do."""

    def __init__(self, b, name, T, N, corrupt=(), order=0, key_set=0, places=None, cheat=None):
        self.places = places or [place(cheat if cheat and i in corrupt else b, i, "%s/%d" % (name, i), i in corrupt, order == 0) for i in range(1, N + 1)]
        self.com = b.party.Committee(T, tuple(p.ek for p in self.places), hashlib.sha256(name.encode()).digest(), order.to_bytes(8, "little"), key_set)
        self.coord, self.name = b.party.Place(), None
        self.coord.build, self.coord.corrupt = b, True

    def __getitem__(self, i):
        return self.places[i - 1] if i else self.coord

    @property
    def public(self):
        return self.coord.shares[self.name]

    @property
    def pk(self):
        return WHOLE.signing.public_key(self.public.rho, self.public.t)

    def _consent(self, parties, approve, word):
        for p in parties:
            if p.corrupt or approve is None or p.i in approve:
                p.told.append(word)

    def open_keygen(self, lattice=False):
        tk = self.task = self.coord.build.party.task(1, 0, self.com, range(1, self.com.N + 1), b"")
        self._consent(self.places, None, ("keygen", self.com))
        return Session({p.i: (p, lambda p=p: p.build.keygen.keygen(p, self.com, tk)) for p in [self.coord] + self.places}, lattice)

    def keygen(self, lattice=False):
        """Honest runs until a key passes its test. Gives the last session."""
        while True:
            s = self.open_keygen(lattice).run()
            if s.passed():
                self.name = s.out[0]
                return s
            assert s.aborts == {0: "C10"}, s.aborts

    def open_batch(self, S, n_a=4, lattice=False, three=False):
        tk = self.task = self.coord.build.party.task(4 if three else 2, n_a, self.com, S, self.name)
        return Session({i: (self[i], lambda p=self[i]: (p.build.three if three else p.build.batch).batch(p, tk)) for i in [0, *S]}, lattice)

    def batch(self, S, n_a=4, lattice=False, three=False):
        """An honest batch. Gives its sid and the attempts that are not void."""
        s = self.open_batch(S, n_a, lattice, three).run()
        assert s.passed(), s.aborts
        return s.out[0], sorted(self.coord.batches[s.out[0]].att)

    def open_sign(self, S, sid, which, Mp, approve=None, three=False):
        self._consent([self[i] for i in S], approve, ("sign", sid, Mp))
        return Session({i: (self[i], lambda p=self[i]: (p.build.three if three else p.build.online).online(p, sid, which, Mp)) for i in [0, *S]})

    def sign(self, S, sid, which, Mp, approve=None, three=False):
        """An honest request. Gives the signatures by attempt."""
        s = self.open_sign(S, sid, which, Mp, approve, three).run()
        return {a: o["sig"] for a, o in (s.out.get(0) or {}).items() if o["sig"]}

    def open_reshare(self, S, new, approve=None, lattice=False):
        k, party = self.public, self.coord.build.party
        tk = self.task = party.task(3, 0, self.com, S, self.name, new.com, party.key_hash(k.rho, k.t, k.img))
        word, told = ("reshare", self.com, new.com, self.name), (tk, self.com, new.com, self.name, k.rho, k.t)
        self.told = told
        self._consent([self[i] for i in S], approve, word)
        self._consent(new.places, None, word)
        new.coord = self.coord
        starts = {0: (self.coord, lambda: self.coord.build.reshare.reshare(self.coord, "coordinator", *told))}
        starts |= {i: (self[i], lambda p=self[i]: p.build.reshare.reshare(p, "old", *told)) for i in S}
        starts |= {128 + p.i: (p, lambda p=p: p.build.reshare.reshare(p, "new", *told)) for p in new.places}
        return Session(starts, lattice)

    def reshare(self, S, new, lattice=False):
        """An honest resharing. Gives the session."""
        s = self.open_reshare(S, new, None, lattice).run()
        assert s.passed(), s.aborts
        new.name = s.out[0]
        return s


# ---- Judges

def judge_memory(session, i):
    return _variables(session.gens[i])


def judge_secret(group, name=None):
    """The vector K of a sharing, from the shares of its first T holders."""
    have = [p for p in group.places if (name or group.name) in p.shares][:group.com.T]
    return sum(mul(p.shares[name or group.name].sh, w) for p, w in zip(have, lagrange([p.i for p in have], P))) % P


def judge_valid(pk, text, sig):
    """The verdict of the stock verifier on a message with an empty context."""
    try:
        mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(sig, text)
        return True
    except (InvalidSignature, ValueError):
        return False


def judge_file(pk, Mp, sig):
    """The verdict of the stock verifier on a key file, whose string M' has no frame."""
    try:
        mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify_mu(sig, WHOLE.fips204.mu_of(pk, Mp))
        return True
    except (InvalidSignature, ValueError):
        return False


def sign_with(pk, s1, text):
    """A signature from the public key and a guess of s1, or None."""
    s1 = centred(np.asarray(s1).reshape(5, 256), q)
    if np.abs(s1).max() > 15:
        return None
    rng, A, t1, mu = np.random.default_rng(1), stock.expand_a(pk[:32]), stock.unpack(pk[32:], 10).reshape(6, 256), stock.message_hash(pk, text)
    for _ in range(300):
        y = rng.integers(-stock.GAMMA1 + 1, stock.GAMMA1 + 1, (5, 256)) // 2
        w1 = stock.high(stock.apply(A, y))
        ct, c = stock.challenge(mu, w1)
        sig = stock.finish(A, t1, w1, ct, c, y + stock.zmul(c, s1))
        if sig:
            return sig


def judge_key(pk, s1):
    """True if this guess of s1 signs a message that nobody approved, for the stock verifier."""
    sig = None if s1 is None else sign_with(pk, s1, b"nobody approved this")
    return bool(sig) and judge_valid(pk, b"nobody approved this", sig)


def table(rows):
    """rows holds (kind, text, job, words). A job gives True or False, or this and a remark. An event must give True, and a control False."""
    def guarded(job):
        try:
            return job()
        except Exception:
            traceback.print_exc()
            return None
    bad = False
    for (kind, text, _, words), got in zip(rows, each([lambda r=r: guarded(r[2]) for r in rows])):
        if got is None:
            print("%-7s | %s | FAILED with an error" % (kind, text), flush=True)
            bad = True
            continue
        got, remark = got if isinstance(got, tuple) else (got, "")
        assert isinstance(got, (bool, np.bool_)), (text, got)
        bad |= bool(got) != (kind == "event")
        print("%-7s | %s | %s%s%s" % (kind, text, words[0] if got else words[1], "; " + remark if remark else "", "" if bool(got) == (kind == "event") else " | UNEXPECTED"), flush=True)
    if bad:
        sys.exit(1)
