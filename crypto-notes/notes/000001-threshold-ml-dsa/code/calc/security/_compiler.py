"""The compiler of security/randomness.md (sections 4 and 6) over toy signers, and a game that stands between plays and honest state.

A play holds honest processes through handles, which pass messages and nothing else. It may start and copy processes, supply
draws, have an earlier draw served again unseen, set a clock, give approvals and make a party fall, which shows its store,
its memory and all stored copies. It runs corrupt parties itself. Judges read the true secrets and never the dropped rules.
Real: the ring and sizes of ML-DSA-65, SHAKE256 for all hashes, tags, seals and masks, X25519 in the place of the KEM, and
the verifier of the package cryptography. A message begins with 16 fixed bytes, so an opened seal can be recognized, which
only helps the adversary. A process returns its node beside its tags, since a node is a hash of values that the play knows.
The bases are toys with no proof. The keys come from a dealer, nonces and noise from a generator of numpy that the coins seed,
and the call of end by a play stands for the timer of a period. Plays never read a nonce from its noisy image w.
"""
import copy
import functools
import itertools

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey

from _mldsa65 import *


def enc(x):
    """An injective encoding."""
    if isinstance(x, np.ndarray):
        kind, body = b"a", enc(x.shape) + x.astype("<i8").tobytes()
    elif isinstance(x, (list, tuple)):
        kind, body = b"l", b"".join(map(enc, x))
    elif isinstance(x, dict):
        kind, body = b"d", b"".join(enc(k) + enc(x[k]) for k in sorted(x))
    elif isinstance(x, bytes):
        kind, body = b"b", x
    else:
        kind, body = b"s", repr(x).encode()
    return kind + len(body).to_bytes(4, "little") + body


H = lambda label, *parts: shake256(enc((label, parts)), 48)  # digests
F = lambda label, *parts, size=32: shake256(enc((label, parts)), size)  # keys, strings, tags and streams
xor = lambda a, b: (np.frombuffer(a, np.uint8) ^ np.frombuffer(b, np.uint8)).tobytes()
generator = lambda coins, label: np.random.default_rng(list(F(label, coins)))
gauss = lambda rng, width, rows: np.rint(rng.normal(0, width, (rows, N))).astype(np.int64)
uniform = lambda *parts, rows: (np.frombuffer(F("stream", *parts, size=8 * rows * N), "<u8") % Q).astype(np.int64).reshape(rows, N)
public_key = lambda secret: X25519PrivateKey.from_private_bytes(secret).public_key().public_bytes_raw()
shared = lambda secret, point: X25519PrivateKey.from_private_bytes(secret).exchange(X25519PublicKey.from_public_bytes(point))
encaps = lambda ek, coins: (public_key(coins), F("kem", shared(coins, ek), public_key(coins)))
decaps = lambda dk, ct: F("kem", shared(dk, ct), ct)
HEAD = b"a message begins"


def wrap(value, size):
    """A message of a length that the round fixes. An abort is None, one more value."""
    body = b"" if value is None else value if isinstance(value, bytes) else value.astype("<i4").tobytes()
    assert len(body) in (0, size)
    return HEAD + bytes([value is not None]) + body.ljust(size, b"\0")


def unwrap(data):
    """(True, the value as bytes or None) for a well-formed message, else (False, None)."""
    return (True, data[17:] if data[16] else None) if data[:16] == HEAD else (False, None)


rows = lambda data: None if data is None else np.frombuffer(data, "<i4").astype(np.int64).reshape(-1, N)


class Form:
    """The description. echo is wait, seal, mask, mac (Theorem 5) or none (Theorem 4), or one of these for each round.
    keys is lasting, or the exchange of link keys: plain, numbered, confirmed or both. named: the coins of a link name the period.
    label is None, window or block. bits is the length of tags. With two draws, string and seed read one each.
    program: the first node hashes a digest of the build. counter: the last round of a session runs once, by a mark that copies share.
    log: a process takes only the input that a log holds first for this session and round. early_erasure: the secret of a ciphertext
    is erased once its link is formed. drop names the rules that honest code leaves out."""

    def __init__(self, base, echo="wait", m=3, h=None, keys="lasting", named=False, label=None, bits=256, draws=1, drop=(), process=None, program=False, counter=False, log=False, early_erasure=False):
        self.base, self.echo, self.m, self.h, self.keys, self.named = base, echo, m, h or m, keys, named
        self.label, self.bits, self.drop = label, bits, frozenset([drop] if isinstance(drop, str) else drop)
        self.process, self.draws, self.program, self.counter, self.log = process or Process, draws, program, counter, log
        self.early_erasure = early_erasure
        self.numbered, self.confirmed = keys in ("numbered", "both"), keys in ("confirmed", "both")

    def keeps(self, rule):
        return rule not in self.drop

    def way(self, r):
        return self.echo if isinstance(self.echo, str) else self.echo[r - 1]

    def tag(self, key, sender, receiver, node):
        return (int.from_bytes(F("tag", key, sender, receiver, node), "little") % (1 << self.bits)).to_bytes(32, "little")

    def pad(self, node, S, i, key, size):
        return F("seal", node, S, i, key, size=size) if self.keeps("own domain") else F("seal", key, size=size)

    def vouch(self, key, sender, receiver, node, message):
        return F("message mac", key, (sender, receiver) if self.keeps("mac names both ends") else None, node, message)

    def coins(self, kappa, draw, sender, receiver, ek, period):
        return F("link coins", kappa, draw, sender, receiver, ek, period if self.named else None)

    def mac(self, pair, sender, receiver, ct, back, period):
        return F("link mac", pair, sender, receiver, ct, back if self.confirmed else None, period if self.numbered else None)

    def link(self, secret, pair, sender, receiver, ct, back):
        return F("link key", secret, pair, sender, receiver, ct, back if self.keeps("both ciphertexts") else None)


class Process:
    """One run of a party. The store is constant, and all else lies in mem, which a copy takes along."""

    CALLS = ("period", "confirm", "take", "end", "draw", "open", "enter", "release")

    def __init__(self, game, i):
        self.game, self.form, self.i, self.store, self.mem, self.slips = game, game.form, i, game.stores[i], {}, set(game.slips[i])

    def twin(self):
        other = copy.copy(self)
        other.mem, other.slips = copy.deepcopy(self.mem), set(self.slips)
        return other

    def source(self):
        if "generator" in self.mem:  # a source whose state lies in memory
            state = self.mem["generator"]
            self.mem["generator"] = F("next", state)
            return F("out", state)
        return self.game.serve(self.i)

    def now(self):
        return self.mem.get("clock", self.game.time)

    # Link keys, steps 1, 2 and 4.
    def period(self):
        if "own" in self.mem:  # one link draw in a period
            return None
        f, mem, draw, p = self.form, self.mem, self.source(), self.now()
        mem.update(p=p, links={}, own={j: encaps(self.game.ek[j], f.coins(self.store["kappa"], draw, self.i, j, self.game.ek[j], p)) for j in self.store["pair"]})
        out = {j: (ct, None if f.confirmed else f.mac(self.store["pair"][j], self.i, j, ct, None, p)) for j, (ct, _) in mem["own"].items()}
        return out, None if f.keeps("string after links") else self.draw()

    def confirm(self, j, ct):
        if "own" in self.mem and j not in self.mem["links"]:
            return self.form.mac(self.store["pair"][j], self.i, j, self.mem["own"][j][0], ct, self.mem["p"])

    def take(self, j, ct, mac):
        f, mem, pair = self.form, self.mem, self.store["pair"][j]
        if "own" not in mem or j in mem["links"]:
            return False
        mine, secret = mem["own"][j]
        if f.keeps("mac") and mac != f.mac(pair, j, self.i, ct, mine, mem["p"]):
            return False
        mem["links"][j] = dict(out=f.link(secret, pair, self.i, j, mine, ct), inn=f.link(decaps(self.store["dk"], ct), pair, j, self.i, ct, mine), cts=(mine, ct))
        if f.early_erasure:
            mem["own"][j] = mine, None
        return True

    def end(self):
        """Ends sessions and exchanges, and erases all but the state of a source in memory and the clock."""
        self.mem = {k: v for k, v in self.mem.items() if k in ("generator", "clock", "height")}

    # Step 0.
    def draw(self):
        f, mem = self.form, self.mem
        links = dict(mem.get("links", {}))
        listed = [(self.i, j, x["cts"]) for j, x in sorted(links.items())], mem["p"] if f.numbered else None
        bound = H("links", listed) if f.keys != "lasting" and f.keeps("links in string") and f.keeps("string after links") else None
        label = {None: None, "window": self.now(), "block": self.game.blocks[mem.get("height", self.game.time)]}[f.label]
        first = self.source()
        draws = dict(string=first, seed=first if f.draws == 1 else self.source())
        string, seed = (F(w if f.keeps("labels") else "draw", self.i, self.store["kappa"], rho, bound, label) for w, rho in draws.items())
        mem["session"] = dict(seed=seed, string=(label, string), links=links, node=None, state={})
        return label, string

    def open(self, S, request, strings):
        f, z = self.form, self.mem.get("session")
        if z is None or z["node"] or self.i not in S or not len(set(S)) == len(S) == len(strings) == f.m or not set(S) - {self.i} <= set(self.store["pair"]):
            return None
        if strings[S.index(self.i)] != z["string"] or any(s[0] != z["string"][0] for s in strings):
            return None
        links = z["links"] if f.keeps("string after links") else self.mem["links"]
        if f.keys != "lasting" and not set(S) - {self.i} <= set(links):
            return None
        keys = {j: dict(out=k, inn=k) for j, k in self.store["pair"].items()} if f.keys == "lasting" else links
        z.update(S=S, request=request, keys={j: keys[j] for j in S if j != self.i}, round=0, waits=False, node=H("open", self.game.pk, S, request, strings, *(f.program and [sorted(self.slips)] or [])))
        z["name"] = z["node"]
        return z["node"]

    # Steps 1 to 3.
    def enter(self, common=None, private=None, digests=None, macs=None):
        """Takes the input of the next round. None if it refuses, which changes nothing, or stops, which is for good."""
        f, z = self.form, self.mem.get("session")
        if not z or not z["node"] or z["waits"] or z["round"] == f.base.rounds:
            return None
        r, S, before = z["round"] + 1, z["S"], z["node"]
        if digests is not None and (len(digests) != len(S) or digests[S.index(self.i)] != H("private", private)) or digests is None and private is not None:
            return None
        if f.keeps("form of inputs") and not f.base.fits(self, r, common, private):
            return None
        if f.log and self.game.log.get((z["name"], r)) != H("entry", common, digests) or f.counter and r == f.base.rounds and (self.i, z["name"]) in self.game.log:
            return None
        if f.way(r) == "mac" and digests and f.keeps("no digests"):
            return None
        if f.way(r) == "mac" and r > 1 and not f.base.unchecked(r):
            listed = private if digests else common["list"] if isinstance(common, dict) else common
            if listed[S.index(self.i)] != z["sent"]:
                return None
            if f.keeps("message mac") and any(macs[j] != f.vouch(k["inn"], j, self.i, before, listed[S.index(j)]) for j, k in z["keys"].items()):
                return None
        if f.counter and r == f.base.rounds:
            self.game.log[self.i, z["name"]] = True
        public = f.base.public(self, r, common, private)
        if public is None:
            z["round"] = f.base.rounds
            return None
        z.update(round=r, input=(common, private, public), node=H("node", before, common, digests, {k: v for k, v in public.items() if f.keeps(k + " in the node")}))
        out, way = dict(node=z["node"]), f.way(r)
        peers = [j for j in f.base.taggers(r, S, common) if j != self.i]
        if way in ("wait", "seal"):
            out["tags"] = {j: f.tag(k["out"], self.i, j, z["node"]) for j, k in z["keys"].items()}
        if way == "wait":
            z["waits"] = True
        elif way == "seal":
            message, key = self.step(), bytes(32)
            for j in peers:
                key = xor(key, f.tag(z["keys"][j]["inn"], j, self.i, z["node"]))
            out["box"] = xor(message, f.pad(z["node"], S, self.i, key, len(message)))
        elif way == "mask":
            value = f.base.run(self, r, *z["input"], coins := self.coins())
            value = uniform("abort", coins, rows=f.base.size(self, r, common) // (4 * N)) if value is None else value
            for j in peers:
                value = value + (1 if self.i < j else -1) * uniform(self.mask_key(j), min(self.i, j), max(self.i, j), z["node"], rows=len(value))
            out["masked"] = value % Q
        else:
            out["message"] = z["sent"] = self.step()
            if way == "mac":
                out["macs"] = {j: f.vouch(k["out"], self.i, j, z["node"], z["sent"]) for j, k in z["keys"].items()}
        return out

    def release(self, tags):
        """The waiting echo. tags lists pairs of a signer and a tag, and false ones are dropped."""
        f, z = self.form, self.mem.get("session")
        if not z or not z["waits"]:
            return None
        peers = f.base.taggers(z["round"], z["S"], z["input"][0])
        true = {j: f.tag(z["keys"][j]["inn"], j, self.i, z["node"]) for j in peers if j != self.i}
        valid = {j for j, t in tags if j in true and t == true[j]}
        if "no test of tags" not in self.slips and len(valid) + 1 < min(f.base.quorum(z["round"], z["input"][0]) or f.h, len(peers)):
            return None
        z["waits"] = False
        return self.step()

    def mask_key(self, j):
        """The one key of the masks of a pair: the lasting key, or a hash of the link keys of both directions."""
        k = self.mem["session"]["keys"][j]
        return k["out"] if self.form.keys == "lasting" else F("masks", *((k["out"], k["inn"]) if self.i < j else (k["inn"], k["out"])))

    def coins(self):
        f, z = self.form, self.mem["session"]
        if z["round"] > 1 and not f.keeps("coins from the node"):
            return self.source()
        return F("coins", z["seed"] if f.keeps("seed") else self.store["kappa"], self.i, z["node"])

    def step(self):
        z = self.mem["session"]
        value = self.form.base.run(self, z["round"], *z["input"], self.coins())
        return wrap(value, self.form.base.size(self, z["round"], z["input"][0]))


class Handle:
    """What a play holds of an honest process."""

    def __init__(self, game, number, i):
        self.i, self.number = i, number
        for name in game.form.process.CALLS:
            setattr(self, name, lambda *a, name=name, **k: copy.deepcopy(getattr(game._processes[number], name)(*copy.deepcopy(a), **copy.deepcopy(k))))


class Game:
    def __init__(self, seed, form, parties=None, slips=None, weak_kappa=()):
        self.form, self.rng, self.time, n = form, np.random.default_rng(seed), 0, parties or form.m
        self.adversary = np.random.default_rng([seed, 1])  # the coins of the play
        rng, self.slips = self.rng, {i: set((slips or {}).get(i, ())) for i in range(n)}
        self._key, pieces = form.base.deal(rng, n, form)
        self.pk, self.A, self.t1 = self._key.pk, self._key.A, self._key.t1
        pair, inner = ({ab: rng.bytes(32) for ab in itertools.combinations(range(n), 2)} for _ in range(2))
        side = lambda keys, i: {j: keys[min(i, j), max(i, j)] for j in range(n) if j != i}
        self.stores = [dict(kappa=rng.bytes(32), dk=rng.bytes(32), pair=side(pair, i), inner=side(inner, i), piece=pieces[i]) for i in range(n)]
        self.ek, self.blocks = [public_key(s["dk"]) for s in self.stores], [rng.bytes(32) for _ in range(10)]
        self._processes, self._next, self._served = [], {i: [] for i in range(n)}, {i: [] for i in range(n)}
        self.approved, self.down, self.log, self.nonces, self.proved = set(), set(), {}, {}, set()
        self.setup_draw = {}
        for i in weak_kappa:  # the own key is the hash of a draw that the adversary knows
            self.setup_draw[i] = rng.bytes(32)
            self.stores[i]["kappa"] = F("own key", self.setup_draw[i])

    def serve(self, i):
        self._served[i].append(self._next[i].pop(0) if self._next[i] else self.rng.bytes(32))
        return self._served[i][-1]

    def _hold(self, process):
        self._processes.append(process)
        return Handle(self, len(self._processes) - 1, process.i)

    # Moves.
    def start(self, i, source_inside=False):
        process = self.form.process(self, i)
        if source_inside:
            process.mem["generator"] = self.rng.bytes(32)
        return self._hold(process)

    def copy(self, p):
        return p.twin() if isinstance(p, Process) else self._hold(self._processes[p.number].twin())

    def supply(self, i):
        """The next draw of party i is a value that the play knows."""
        self._next[i].append(self.adversary.bytes(32))
        return self._next[i][-1]

    def again(self, i, number):
        """The next draw of party i is its draw with this number, which the play does not see."""
        self._next[i].append(self._served[i][number])

    def set(self, p, **reading):
        """Sets the clock of a process, or the height up to which it has seen the chain."""
        assert set(reading) <= {"clock", "height"} and 0 <= reading.get("height", 0) <= self.time
        (p if isinstance(p, Process) else self._processes[p.number]).mem.update(reading)

    def slip(self, p, name):
        """From now on this process runs a build with the named slip, or suffers the named fault."""
        self._processes[p.number].slips.add(name)

    def approve(self, message, *parties):
        self.approved |= {(i, message) for i in parties}

    def post(self, place, entry):
        """A log that nobody can fork keeps the first entry for each session and round."""
        self.log.setdefault(place, entry)

    def fall(self, i):
        self.down.add(i)
        return copy.deepcopy(dict(store=self.stores[i], memories=[p.mem for p in self._processes if p.i == i]))

    def corrupt(self, i):
        """A process that the play runs itself."""
        self.down.add(i)
        return self.form.process(self, i)

    def asks(self, i, message):
        return i in self.down or (i, message) in self.approved

    # Judges.
    def is_piece(self, i, guess, row=slice(None)):
        return guess is not None and bool((guess % Q == self.stores[i]["piece"][row] % Q).all())

    def is_nonce(self, p, guess):
        return guess is not None and any((guess == y).all() for y in self.nonces.get(p.i, ()))

    def yes(self, message, signature):
        """None if the stock verifier refuses, else the parties that approved the message."""
        try:
            MLDSA65PublicKey.from_public_bytes(self.pk).verify(signature or b"", message)
        except InvalidSignature:
            return None
        return {i for i, x in self.approved if x == message}

    def forges(self, s1):
        """The play signs a message that nobody approved from its value for s1. True if the stock verifier accepts."""
        if s1 is None or np.abs(s1).max() > 5000:
            return False
        message = b"never approved"
        for _ in range(300):
            y = self.adversary.integers(-GAMMA1 // 2, GAMMA1 // 2, (L, N))
            w1 = high(apply(self.A, y))
            ct, c = challenge(message_hash(self.pk, message), w1)
            if signature := finish(self.A, self.t1, w1, ct, c, y + zmul(c, s1)):
                return self.yes(message, signature) == set()
        return False


class Signer:
    """The toy signer of section 4. Round 1 commits to w = A y + e, round 2 opens it, round 3 sends z = y + c s for the own piece s.
    message: 'bound' (in the opening request), 'ahead' (a common input of round 3) or 'private' (a private input of round 1).
    reply: what round 3 takes from the coordinator, the 'list' of openings, their 'sum', or the 'digest' that gives c.
    helper: a signer with no piece and no nonce, which only tags, up to the round last_tag."""

    rounds, columns, width, noise = 3, L, 7e4, 3e3

    def __init__(self, message="bound", reply="list", helper=None, last_tag=3, holders=None):
        self.message, self.reply, self.helper, self.last_tag, self.holders = message, reply, helper, last_tag, holders

    def deal(self, rng, n, form):
        pieces = rng.integers(-ETA, ETA + 1, (n, L, N))
        pieces[[i for i in range(n) if i == self.helper or self.holders and i not in self.holders]] = 0
        return Key(rng, s1=pieces.sum(0)), pieces

    def taggers(self, r, S, common):
        return [j for j in S if j != self.helper or r <= self.last_tag]

    def quorum(self, r, common):
        return None

    def unchecked(self, r):
        return r == 3 and self.reply != "list"

    def size(self, p, r, common):
        return {1: 48, 2: 4 * K * N}.get(r, 4 * self.columns * N)

    def fits(self, p, r, common, private):
        """The form of an input."""
        if r == 1:
            return common is None and (private is None or self.message == "private")
        if common is not None and private is not None:
            return False
        x = private if common is None else common
        if r == 3 and self.message == "ahead":
            x = x["list"] if isinstance(x, dict) and set(x) == {"list", "message"} else None
        if self.unchecked(r):
            return isinstance(x, bytes) and len(x) == (48 if self.reply == "digest" else 4 * K * N)
        size = (48 if r == 2 else 4 * K * N) + (17 if p.form.way(1) == "mac" else 0)
        return isinstance(x, list) and len(x) == p.form.m and all(isinstance(v, bytes) and len(v) == size for v in x)

    def mu(self, p, message):
        """A build with the slip 'no prefix' leaves out the two bytes that FIPS 204 puts before the message."""
        return shake256(shake256(p.game.pk, 64) + message, 64) if "no prefix" in p.slips else message_hash(p.game.pk, message)

    def nonce(self, p, coins):
        rng, state = generator(coins, "nonce"), p.mem["session"]["state"]
        state["y"] = self.sample(rng) * (p.i != self.helper)
        state["w"] = (apply(p.game.A[:, :self.columns], state["y"]) + gauss(rng, self.noise, K) * (p.i != self.helper)) % Q
        p.game.nonces.setdefault(p.i, []).append(state["y"])

    def sample(self, rng):
        return gauss(rng, self.width, self.columns)

    def listed(self, p, common, private):
        """The list of the last round's values. In the form of Theorem 5 it holds whole messages."""
        x = common["list"] if isinstance(common, dict) else common if private is None else private
        return [unwrap(v)[1] for v in x] if p.form.way(1) == "mac" else x

    def public(self, p, r, common, private):
        """The public values of round r, or None if the process stops, as it does with no approval."""
        z = p.mem["session"]
        message = None
        if (self.message, r) in (("bound", 1), ("private", 1), ("ahead", 3)):
            message = z["request"] if self.message == "bound" else private if r == 1 else common["message"]
            message = message[1] if isinstance(message, tuple) else message  # a request may hold an identifier first
        if message is not None:
            if p.form.keeps("approval") and not p.game.asks(p.i, message):
                return None
            z["state"]["message"] = message
        if r != 3:
            return {}
        if self.reply == "digest":
            return dict(verdict=True, challenge=common)
        ws = [common] if self.reply == "sum" else self.listed(p, common, private)
        fits = self.reply == "sum" or [H("commit", w) for w in ws] == z["state"]["commitments"]
        total = sum(rows(w) for w in ws if w is not None) % Q
        return dict(verdict=fits, challenge=challenge(self.mu(p, z["state"]["message"]), high(total))[0])

    def run(self, p, r, common, private, public, coins):
        state = p.mem["session"]["state"]
        if r == 1:
            self.nonce(p, coins)
            return H("commit", state["w"].astype("<i4").tobytes())
        if r == 2:
            state["commitments"] = self.listed(p, common, private)
            return state["w"]
        return self.respond(p, sample_in_ball(public["challenge"]), coins) if public["verdict"] else None

    def respond(self, p, c, coins):
        """The slips act in the secret part, after the challenge was hashed."""
        y = p.mem["session"]["state"]["y"].copy()
        if "a sign of c turns" in p.slips:
            c[p.game.rng.choice(np.flatnonzero(c))] *= -1
        if "no nonce in the last polynomial" in p.slips:
            y[-1] = 0
        return y + zmul(c, p.store["piece"][:self.columns])


class Narrow(Signer):
    """One secret polynomial and a Gaussian nonce of deviation 1,400, four times the bound 350 on the length of c s.
    A coin of round 3 decides whether z leaves, so that what leaves does not depend on s. It makes no ML-DSA signature."""

    columns, width, bound = 1, 1400.0, 350.0

    def chance(self, z, v):
        alpha = self.width / self.bound
        return np.minimum(1, np.exp(((v * v).sum(-1) - 2 * (z * v).sum(-1)) / (2 * self.width**2) - 12 / alpha - 1 / (2 * alpha**2)))

    def respond(self, p, c, coins):
        z = super().respond(p, c, coins)
        return z if generator(coins, "coin").random() < self.chance(z, zmul(c, p.store["piece"][:1]))[0] else None


class Flooded(Signer):
    """Round 3 sends A y + e for the nonce y of this session, with a noise e of deviation 4 from the coins of this round."""

    def size(self, p, r, common):
        return 48 if r == 1 else 4 * K * N

    def respond(self, p, c, coins):
        return (apply(p.game.A, p.mem["session"]["state"]["y"]) + gauss(generator(coins, "flood"), 4, K)) % Q


class Net:
    """The coordinator with all that the play knows. It tries each key and tag that follows from this, in events and controls alike."""

    def __init__(self, game):
        self.game, self.form, self.known, self.stores, self.cts, self.tags, self.cache = game, game.form, set(), {}, set(), {}, {}
        self.mine, self.made = set(), {}

    def learn(self, x):
        self.cache = {}
        if isinstance(x, bytes) and len(x) == 32:
            self.known.add(x)
        for v in x.values() if isinstance(x, dict) else x if isinstance(x, (list, tuple)) else ():
            self.learn(v)
        return x

    def fall(self, i):
        view = self.learn(self.game.fall(i))
        self.stores[i] = view["store"]
        return view

    def corrupt(self, i):
        p = self.game.corrupt(i)
        self.stores[i] = self.learn(p.store)
        self.mine.add(i)
        return p

    def saw(self, sender, receiver, ct, secret=None):
        self.cts.add((sender, receiver, ct))
        if self.learn(secret):
            self.made[ct] = secret

    def keys(self, j, i):
        """Candidates for the key of tags from j to i: each known value as this key, as the KEM secret, as coins or as a draw."""
        if (j, i) not in self.cache:
            f, out, known = self.form, set(self.known), sorted(self.known)
            pair = self.stores[j]["pair"][i] if j in self.stores else self.stores[i]["pair"][j] if i in self.stores else None
            ek, sent = self.game.ek[i], {ct for a, b, ct in self.cts if (a, b) == (j, i)}
            if j in self.mine:  # corrupt from the start, so the play made each ciphertext that a process took under this name
                out = {pair} | {f.link(self.made[ct], pair, j, i, ct, back) for ct in sent for a, b, back in self.cts if (a, b) == (i, j)}
            elif f.keys != "lasting" and pair:
                coins = known + [f.coins(self.stores[j]["kappa"], x, j, i, ek, p) for x in known for p in range(self.game.time + 1) if j in self.stores]
                secrets = known + [encaps(ek, x)[1] for x in coins if public_key(x) in sent]
                secrets += [decaps(s["dk"], ct) for s in self.stores.values() for ct in sent]
                out |= {f.link(x, pair, j, i, ct, back) for x in secrets for ct in sent for a, b, back in self.cts if (a, b) == (i, j)}
            self.cache[j, i] = sorted(out)
        return self.cache[j, i]

    # Links.
    def hello(self, P):
        sent = {i: p.period() for i, p in P.items()}
        for i, (out, _) in sent.items():
            for j, (ct, _) in out.items():
                self.saw(i, j, ct, P[i].mem["own"][j][1] if isinstance(P[i], Process) else None)
        self.strings = {i: x[1] for i, x in sent.items()}
        return {i: x[0] for i, x in sent.items()}

    def link(self, P, sent=None):
        """An honest exchange. It gives each ciphertext with its MAC."""
        sent = sent or self.hello(P)
        full = {i: {j: (ct, mac or P[i].confirm(j, sent[j][i][0])) for j, (ct, mac) in sent[i].items() if j in P} for i in P}
        assert all([P[i].take(j, *full[j][i]) for i in P for j in P if j != i])
        return full

    def false(self, j, i, back, period, coins=None):
        """A ciphertext of the play to i under the name j, with a MAC under the pair key if it holds this key."""
        ct, secret = encaps(self.game.ek[i], coins or self.game.adversary.bytes(32))
        self.saw(j, i, ct, secret)
        pair = self.stores[j]["pair"][i] if j in self.stores else self.game.adversary.bytes(32)
        return ct, self.form.mac(pair, j, i, ct, back, period)

    # Sessions.
    def begin(self, P, request, S=(0, 1, 2), strings=None):
        """strings gives entries of the list. Other processes draw, and other places get random strings under the first label."""
        got = dict(strings or {})
        got.update({i: p.draw() for i, p in P.items() if i not in got})
        label = next(iter(got.values()))[0]
        self.list = [got.get(j) or (label, self.game.adversary.bytes(32)) for j in S]
        self.S, self.name = S, H("open", self.game.pk, S, request, self.list)
        return [p.open(S, request, self.list) for p in P.values()]

    def round(self, P, r, common=None, each=None):
        """All of P take one input. It gives what the play can read of each message: bytes, None for an abort, or no entry."""
        if self.form.log:
            self.game.post((self.name, r), H("entry", common, next(iter((each or {0: {}}).values())).get("digests")))
        sent = {i: p.enter(common, **(each or {}).get(i, {})) for i, p in P.items()}
        for i, out in sent.items():
            for j, t in (out or {}).get("tags", {}).items():
                self.tags.setdefault((i, j), []).insert(0, t)
        return {i: value for i, out in sent.items() if out for ok, value in [self.read(P[i], r, common, out)] if ok}

    def read(self, p, r, common, out):
        f, i = self.form, p.i
        if "message" in out:
            return unwrap(out["message"])
        if "masked" in out:
            return True, out["masked"]
        peers = [j for j in f.base.taggers(r, self.S, common) if j != i]
        for wide in (False, True):  # first the tags that it has seen and those of corrupt parties, then all that it can form
            tries = {j: self.tags.get((j, i), []) * (j not in self.mine) + [f.tag(k, j, i, out["node"]) for k in (self.keys(j, i) if wide or j in self.mine else ())] for j in peers}
            if "box" not in out and (message := p.release([(j, t) for j in peers for t in tries[j]])):
                return unwrap(message)
            for tags in itertools.product(*tries.values()) if "box" in out else ():
                key = functools.reduce(xor, tags, bytes(32))
                if xor(out["box"][:16], f.pad(out["node"], self.S, i, key, 16)) == HEAD:
                    return unwrap(xor(out["box"], f.pad(out["node"], self.S, i, key, len(out["box"]))))
        return False, None

    def session(self, P, message=None, until=3, start=1, seen=None):
        """Honest relays of rounds start to until of the signer. It gives the values of each round, in the order of S."""
        seen = dict(seen or {})
        for r in range(start, until + 1):
            x = seen.get(r - 1)
            got = self.round(P, r, dict(list=x, message=message) if r == 3 and self.form.base.message == "ahead" else x)
            seen[r] = [got.get(j) for j in self.S]
        return seen

    def challenge(self, message, ws):
        return challenge(message_hash(self.game.pk, message), high(sum(map(rows, ws)) % Q))

    def signature(self, message, ws, zs):
        if any(x is None for x in ws + zs):
            return None
        ct, c = self.challenge(message, ws)
        return finish(self.game.A, self.game.t1, high(sum(map(rows, ws)) % Q), ct, c, sum(map(rows, zs)))

    def other(self):
        """Another nonce for a corrupt signer: y, the bytes of w and the commitment."""
        y = gauss(self.game.adversary, self.form.base.width, L)
        w = ((apply(self.game.A, y) + gauss(self.game.adversary, self.form.base.noise, K)) % Q).astype("<i4").tobytes()
        return y, w, H("commit", w)

    def branch(self, twin, seen, message, second=None):
        """A process of party 1 that holds the nonce of the run seen meets another nonce of party 0 in round 2, or a second message
        in round 3. It gives the quotient of the two responses."""
        ws = list(seen[2])
        if second is None:
            _, ws[0], commitment = self.other()
            self.round({1: twin}, 2, [commitment] + seen[1][1:])
        z = self.round({1: twin}, 3, dict(list=ws, message=second) if second else ws).get(1)
        return quotient(rows(seen[3][1]), self.challenge(message, seen[2])[1], rows(z), self.challenge(second or message, ws)[1])

    def drive(self, side, message):
        """The processes of side, party 1 among them, run three rounds on values of the play for parties 0 and 2. It gives z and c."""
        first, (_, w0, c0), (_, w2, c2) = self.round(side, 1).get(1), self.other(), self.other()
        w1 = first and self.round(side, 2, [c0, first, c2]).get(1)
        return (rows(self.round(side, 3, [w0, w1, w2]).get(1)), self.challenge(message, [w0, w1, w2])[1]) if w1 else (None, None)


def quotient(z, c, z2, c2):
    """(z - z') / (c - c'), or None."""
    return None if z is None or z2 is None else divide(z - z2, c - c2)


def show(kind, text, play, seeds=5, words=("recovered", "not recovered")):
    results = {bool(play(seed)) for seed in range(seeds)}
    assert len(results) == 1, text
    report(kind, text, results.pop(), words)
