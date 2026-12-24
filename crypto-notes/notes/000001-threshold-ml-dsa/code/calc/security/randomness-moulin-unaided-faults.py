"""Faults at honest parties of unaided Moulin (security/randomness-faults.md: pads, calls under a key, spare parties and the two rows on unaided Moulin).

Run:  python3 randomness-moulin-unaided-faults.py   (about four minutes on four cores)

The parties run the second program of unaided Moulin at full size (_moulin_unaided_plays.py says what is real and what is ideal), on the plain engine, whose two fields no play reads.
The committee is 3 of 4. Parties 1 and 2 and the coordinator are corrupt. A fault is a change of the program that one honest party runs in one session. The adversary picks its constants from public values.
The form "with a loader" is the least change that the page names, for batches that sign in four rounds. A loader apart from the worker keeps the stored share, the lasting pair keys and the coin secret,
hands the worker pair keys for the batch, and forms the load and the batch share once, under keys of the batch that it keeps. C1 and round 0 count as steps of the loader, which no fault strikes. Each batch has a worker of its own, unless a row says otherwise.
"The key" means that the recovered s1 signs a message that nobody approved, for the verifier of the package cryptography.
"""
import functools

from _moulin_unaided_plays import *

PRF, join, label, sp = WHOLE.encoding.PRF, WHOLE.encoding.join, WHOLE.encoding.label, WHOLE.sp800185
FOUR, THREE, NK = [1, 2, 3, 4], [1, 2, 3], WHOLE.deal.NK

# ---- Forms

LOADER = Rule("a loader apart", ("batch", "class Batch:", '''class Loader:
    def __init__(self, run, share):
        self.share, self.own = share, Run(run.idx, run.S, keys={j: PRF(k, "loader", run.sid).read(32) for j, k in run.keys.items()})
        run.keys, run.hk = {j: PRF(k, "batch", run.sid).read(32) for j, k in run.keys.items()}, None

    def public(self):
        return dataclasses.replace(self.share, sh=None, sq=None, keys=None)

    def load(self, run, M, rest, dg, lw):
        own, share, self.own, self.share = self.own, self.share, None, None
        fields = own.padded_sums([("load", np.concatenate([load_share(own, share, M), rest]), False)], "load", dg, lw)
        return fields, ((lagrange(own.S, q)[own.S.index(own.idx)] * share.sq + own.zs(1280, q, "share", dg, lw)) % q).reshape(5, 256) if own.idx else None


class Batch:'''),
              ("batch", "from .encoding import Hash, pack", "import dataclasses\nfrom .encoding import Hash, PRF, pack"),
              ("batch", "    yield from run.start(tk, S)\n", "    yield from run.start(tk, S)\n    loader = Loader(run, share)\n    share = loader.public()\n"),
              ("batch", "    msg = np.concatenate([load_share(run, share, M), ((w - digit.m.reshape(n_a, 768)[live]) % P).ravel()])\n"
                        '    got = yield from run.round(*run.padded_sums([("load", msg, False)], "load", dg, lw))\n',
               "    fields, s1 = loader.load(run, M, ((w - digit.m.reshape(n_a, 768)[live]) % P).ravel(), dg, lw)\n    got = yield from run.round(*fields)\n"),
              ("batch", '((lagrange(S, q)[S.index(i)] * share.sq + run.zs(1280, q, "share", dg, lw)) % q).reshape(5, 256) if i else None', "s1"))
WORKER_PAD = Rule("the pad on the share of s1 under the worker's keys", ("batch", 'own.zs(1280, q, "share"', 'run.zs(1280, q, "share"'))
WORKER_LOAD = Rule("the pad on the load under the worker's keys", ("batch", 'own.padded_sums([("load"', 'run.padded_sums([("load"'))
SPARE = Rule("C1 refuses fewer than T + 1 signers", ("batch", "len(S) >= share.committee.T", "len(S) >= share.committee.T + 1"))
SPARE_LOADER = Rule("the loader refuses fewer than T + 1 signers", ("batch", "        self.share, self.own = share, Run(", '        run.need(len(run.S) == len(set(run.S)) > share.committee.T, "the loader")\n        self.share, self.own = share, Run('))

# ---- Faults. Names in capitals are set by the play.

NONCE = ("online", 'sg.response_share(at["y"], ', 'sg.response_share(0 * at["y"], ')
NO_NONCE = Rule("round 4 drops the nonce", NONCE)
BARE = Rule("round 4 drops nonce, cover and pad", NONCE, ("online", ".ravel() + cov) % P", ".ravel()) % P"), ("online", "counted, unpack", "counted, pack, unpack"),
            ("online", "    fs = fields(last)\n", "    fs = fields(last)\n    fs[0].value = pack(last[a], P)\n"))
OTHER_C = Rule("the product of round 4 reads c + ERROR", ("online", "pick[a][3], b.s1)", "pick[a][3] + ERROR, b.s1)"))
NO_MASK = Rule("the mask M is zeroed before the load", ("batch", "M = np.concatenate([mpc.value", "M = 0 * np.concatenate([mpc.value"))
TAGS = "{j: self._tag(f.name, self.idx, j, f.value) for j in f.receivers if j != self.idx}"
TAG_INPUT = Rule("the tag for party 4 in the echo NAME reads another input", ("channel", TAGS, TAGS + " | ({4: PRF(self.keys[4], *INPUT(self)).read(32)} if f.name == NAME else {})"))
TAG_INSIDE = Rule("the tag for party 4 on load-commit runs through KECCAK", ("channel", TAGS, TAGS + ' | ({4: KECCAK(self.keys[4], f.name, self.idx, 4, self.dg, f.value)} if f.name == "load-commit" else {})'))
PAD_INPUT = Rule("round 4 sends zeros under a pad on another input", ("online", "    fs = fields(last)\n", '    fs = run.padded_sums([("online-4", 0 * last[a], False)], *INPUT)\n'))
OLD_DIGEST = Rule("the digest after round 16 is OLD", ("channel", 'self.dg = Hash("view", self.dg, *self._seen)', 'self.dg = OLD if self.rno == 16 else Hash("view", self.dg, *self._seen)'))
SHOWS_KEY = Rule("a party sends its memory at the end of key generation", ("keygen", "    place.shares[share.name] = share\n", '    yield ("round", run.rno, [], dict(shown=MEMORY(locals())))\n'))
SHOWS = Rule("the worker sends its memory after the load", ("batch", "    yield from AssertZero(", '    yield ("round", run.rno, [], dict(shown=MEMORY(locals())))\n    yield from AssertZero('))


def memory(frame):
    """Each array and string that the worker reaches from its variables, by path. The loader lies apart, and so does the place, which holds the store and other batches."""
    out, seen, todo = {}, set(), [((k,), v) for k, v in frame.items() if k != "place"]
    while todo:
        path, x = todo.pop()
        if isinstance(x, (np.ndarray, bytes)):
            out[path] = x
        elif id(x) not in seen and type(x).__name__ != "Loader" and not isinstance(x, (type, types.ModuleType, types.FunctionType)):
            seen.add(id(x))
            parts = x.items() if isinstance(x, dict) else enumerate(x) if isinstance(x, (list, tuple)) else getattr(x, "__dict__", {}).items()
            todo += [(path + (k,), v) for k, v in parts]
    return out


# KMACXOF256 on a Keccak-f[1600] whose AND step gives 0 if stuck is set.
ROUNDS, LANE, _r = [], 2**64 - 1, 1
for _ in range(24):
    ROUNDS.append(0)
    for _j in range(7):
        ROUNDS[-1] |= (_r & 1) << 2**_j - 1
        _r = (_r << 1 ^ (_r >> 7) * 0x71) & 255
TURN, _x, _y = {(0, 0): 0}, 1, 0
for _t in range(24):
    TURN[_x, _y], _x, _y = (_t + 1) * (_t + 2) // 2 % 64, _y, (2 * _x + 3 * _y) % 5
rot = lambda v, n: (v << n | v >> 64 - n) & LANE


def tag(key, name, i, j, dg, x, stuck=False):
    data = bytearray(sp.bytepad(sp.encode_string(b"KMAC") + sp.encode_string(label("echo")), 136) + sp.bytepad(sp.encode_string(key), 136) + join([name, i, j, dg, x]) + sp.right_encode(0) + b"\x04")
    data += bytes(-len(data) % 136)
    data[-1] |= 128
    a = {xy: 0 for xy in TURN}
    for at in range(0, len(data), 136):
        for k in range(17):
            a[k % 5, k // 5] ^= int.from_bytes(data[at + 8 * k:at + 8 * k + 8], "little")
        for constant in ROUNDS:
            c = [a[x, 0] ^ a[x, 1] ^ a[x, 2] ^ a[x, 3] ^ a[x, 4] for x in range(5)]
            b = {(y, (2 * x + 3 * y) % 5): rot(a[x, y] ^ c[x - 1] ^ rot(c[(x + 1) % 5], 1), n) for (x, y), n in TURN.items()}
            a = b if stuck else {(x, y): b[x, y] ^ (~b[(x + 1) % 5, y] & b[(x + 2) % 5, y]) for x, y in b}
            a[0, 0] ^= constant
    return b"".join(a[k, 0].to_bytes(8, "little") for k in range(4))


assert tag(bytes(range(32)), "final", 3, 4, bytes(64), bytes(81)) == PRF(bytes(range(32)), "echo", "final", 3, 4, bytes(64), bytes(81)).read(32)


# ---- Sessions

class World:
    """The group g under one form, with one ready batch of four signers if asked."""

    def __init__(w, g, *form, ready=False):
        w.g, w.form, w.sound, w.count = g, form, build(*form), 0
        w.cheat = build(*(rule for rule in form if rule not in (SPARE, SPARE_LOADER)))
        w.A = w.prepare() if ready else None

    def strike(w, faults):
        """faults maps a party to its fault and the constants of the fault. All others run the form, and corrupt ones take sets of T."""
        for i in [0] + FOUR:
            fault, given = faults.get(i, (None, {}))
            w.g[i].build = b = build(*w.form, fault) if fault else w.sound if i > 2 else w.cheat
            for name, value in given.items():
                setattr(getattr(b, fault.edits[0][0]), name, value)

    def prepare(w, S=FOUR, n_a=4, faults={}, until=20, dg=None):
        """A batch up to the messages of round until, with what the coordinator's own run holds: the digests by round, sid and lw."""
        w.strike(faults)
        s, dg = w.g.open_batch(S, n_a), {} if dg is None else dg
        while s.round() is not None and not any(s.aborts):
            run = s.memory(0)["run"]
            dg[s.round()] = run.dg
            if s.round() >= until:
                break
            s.step()
        return types.SimpleNamespace(s=s, S=S, dg=dg, sid=dg.get(1) and run.sid, lw=WHOLE.batch.lagrange_hash(S), free=list(range(n_a)))

    def request(w, B, faults={}):
        """One attempt on a message that all applications approve. Gives the session and the pick."""
        w.strike(faults)
        w.count += 1
        a, Mp = B.free.pop(0), framed(b"approved %d" % w.count)
        s = w.g.open_sign(B.S, B.sid, [a], Mp).run(until=4)
        if s.round() != 4:
            return w.request(B, faults)
        m = s.memory(0)
        return s, m["pick"][a], m["att"][a]["y_pub"][:5]

    def keys(w, B, i, use):
        """The keys of corrupt parties with party i: lasting ones, or those of batch B for the loader or the worker."""
        lasting = {c: w.g[c].shares[w.g.name].keys[i] for c in (1, 2)}
        return {c: PRF(k, use, B.sid).read(32) for c, k in lasting.items()} if LOADER in w.form else lasting

    def join(w, S, x, m):
        """s1 from the weighted point of party 3 in S and the shares of the corrupt parties."""
        part = (lambda sh: sh.sq) if m == q else (lambda sh: sh.sh[:1280])
        pts = [part(w.g[c].shares[w.g.name])[:len(x)].astype(object) for c in (1, 2)] + [np.asarray(x, object) * pow(lagrange(S, m)[2], -1, m)]
        return centred((sum(p * l for p, l in zip(pts, lagrange(THREE, m))) % m).astype(np.int64), m)

    def unpad(w, B, share, more={}):
        """s1 from the batch share of party 3, less the pads under the keys in hand."""
        use = "batch" if WORKER_PAD in w.form else "loader"
        return w.join(B.S, (share - pad(3, B.S, w.keys(B, 3, use) | more, 1280, q, "share", B.dg[17], B.lw)) % q, q)

    def bare(w, B, i):
        """The batch share of party i, from one message of round 4."""
        s, pick, _ = w.request(B, {i: (BARE, {})})
        return stock.divide(s.values(4, i, "online-4").reshape(5, 256) % q, pick[3]).ravel() % q

    def right(w, guess):
        """The judge: how many of these first coefficients are those of s1."""
        return int((guess == centred(judge_secret(w.g)[:len(guess)], P)).sum())

    def key(w, guess):
        return judge_key(w.g.pk, guess % q), "%d of 1280 coefficients right" % w.right(guess)


def opened(s, S):
    """The sum of round 4 modulo q if the cover has cancelled."""
    total = sum(s.values(4, i, "online-4") for i in S) % P
    return total % q if total.max() < len(S) * q else None


# ---- Plays

def honest(w):
    w.strike({})
    sigs = w.g.sign(FOUR, w.A.sid, w.A.free, framed(b"approved"))
    return bool(sigs) and all(judge_valid(w.g.pk, b"approved", x) for x in sigs.values()), "%d signatures of 4 attempts" % len(sigs)


def no_nonce(w, S):
    """With the corrupt responses taken off, the sum is c times the batch share of party 3, plus the responses of other honest signers."""
    B = w.prepare(S, 8)
    if B.s.aborts:
        return False, "party 3 refuses at %s" % B.s.aborts[3]
    while True:
        s, pick, _ = w.request(B, {3: (NO_NONCE, {})})
        z = opened(s, S)
        if z is not None:
            own = sum(WHOLE.signing.response_share(m["att"][a]["y"], pick[3], m["b"].s1) for c in (1, 2) for m in [s.memory(c)] for a in m["att"])
            return w.key(w.unpad(B, stock.divide((z.reshape(5, 256) - own) % q, pick[3]).ravel()))


def other_c(w):
    """c + K in the product gives z + K sigma for the batch share sigma. Each opened sum narrows sigma, and the next K is larger.
    The bound on z is 5.1 deviations of 72,437, the root of (sigma_x/10)^2 + 4 * 11,432^2 (specs/moulin-signing.md, Tables 1 and 2). The width gains 1/2 from rounding until K is large enough to fix sigma."""
    B, bound, guess, width, used = w.prepare(FOUR, 16), 370000, np.zeros(1280, np.int64), None, 0
    while (width is None or width >= 0.5) and B.free:
        K = 1 if width is None else int((q / 2 - bound) / width)
        s, pick, y_pub = w.request(B, {3: (OTHER_C, dict(ERROR=K * (np.arange(256) == 0)))})
        z = opened(s, FOUR)
        if z is not None:
            seen = centred(z + (WHOLE.signing.offset(pick[0]) + y_pub).ravel() - K * guess, q)
            guess, width, used = (guess + np.rint(seen / K).astype(np.int64)) % q, bound / K + 0.5 * (K < 2 * bound), used + 1
    key, remark = w.key(w.unpad(B, guess))
    return np.array_equal(guess, w.g[3].batches[B.sid].s1.ravel()) and not key, "%d opened sums of %d attempts; less the pads with corrupt parties, %s" % (used, 16 - len(B.free), remark)


def bare_one(w, judge):
    x = w.bare(w.A, 3)
    return np.array_equal(x, w.g[3].batches[w.A.sid].s1.ravel()) if judge == "share" else w.key(w.unpad(w.A, x))


def bare_two(w, same):
    """The batch shares of parties 3 and 4, less the pads with corrupt parties, and the weighted shares of these."""
    total = sum(l * w.g[c].shares[w.g.name].sq for c, l in zip((1, 2), lagrange(FOUR, q)))
    for i, B in ((3, w.A), (4, w.A if same else w.prepare())):
        total = total + w.bare(B, i) - pad(i, [1, 2, i], w.keys(B, i, "loader"), 1280, q, "share", B.dg[17], B.lw)
    return w.key(centred(total, q))


def tag_input(w):
    """The batch share of A shows. In round 2 of a later batch a tag reads the input of the pad between 3 and 4 on that share."""
    x = w.bare(w.A, 3)
    later = w.prepare(faults={3: (TAG_INPUT, dict(NAME="toss-1", INPUT=lambda run: ("share", 3, 4, w.A.dg[17], w.A.lw)))}, until=2)
    words = np.frombuffer(later.s.message(2, 3, "toss-1")[1][4][:30], np.uint8).reshape(10, 3).astype(np.int64) @ (1, 256, 65536) % 2**23
    stream = words[words < q]
    rest = (x - pad(3, THREE, w.keys(w.A, 3, "loader"), 1280, q, "share", w.A.dg[17], w.A.lw))[:len(stream)]
    n = w.right(w.join(FOUR, (rest - stream) % q, q))
    assert n in (0, len(stream))
    return n > 0, "%d of %d coefficients right" % (n, len(stream))


def tag_same(w):
    """A zeroed mask, and the next tag reads the input of the pad between 3 and 4 on this load."""
    seen = {}
    both = Rule("", *TAG_INPUT.edits, *NO_MASK.edits)
    B = w.prepare(faults={3: (both, dict(NAME="load-commit", INPUT=lambda run: ("load", 3, 4, seen[17], WHOLE.batch.lagrange_hash(FOUR))))}, until=18, dg=seen)
    t = B.s.message(18, 3, "load-commit")[1][4]
    stream = np.array([x for k in range(5) for x in [int.from_bytes(t[6 * k:6 * k + 6], "little") % 2**44] if x < P])
    load = B.s.values(17, 3, "load")[:1280] - pad(3, THREE, w.keys(B, 3, "batch" if WORKER_LOAD in w.form else "loader"), 1280, P, "load", B.dg[17], B.lw)
    n = w.right(w.join(FOUR, (load[:len(stream)] - stream) % P, P))
    assert n in (0, len(stream))
    return n > 0, "%d of %d coefficients right" % (n, len(stream))


def old_digest(w, wrong):
    """Party 3 zeroes its mask in batch B. In a later batch party 4 zeroes its mask, and its digest after round 16 is that of B, so its pad toward party 3 returns."""
    B = w.prepare(faults={3: (NO_MASK, {})}, until=17)
    later = w.prepare(faults={4: (Rule("", *OLD_DIGEST.edits, *NO_MASK.edits), dict(OLD=B.dg[17])) if wrong else (NO_MASK, {})}, until=17)
    total = sum(mul(w.g[c].shares[w.g.name].sh[:1280], l) for c, l in zip((1, 2), lagrange(FOUR, P)))
    for i, X, dg in ((3, B, B.dg[17]), (4, later, (B if wrong else later).dg[17])):
        total = total + X.s.values(17, i, "load")[:1280] - pad(i, [1, 2, i], w.keys(X, i, "loader"), 1280, P, "load", dg, B.lw)
    return w.key(centred(total % P, P))


def pad_input(w):
    """A load with a zeroed mask, and then zeros under the pad of that load in round 4 of a request."""
    B = w.prepare(faults={3: (NO_MASK, {})}, until=17)
    s, _, _ = w.request(w.A, {3: (PAD_INPUT, dict(INPUT=("load", B.dg[17], B.lw)))})
    sent = s.values(4, 3, "online-4") - pad(3, THREE, w.keys(w.A, 3, "batch"), 1280, P, "load", B.dg[17], B.lw)
    load = B.s.values(17, 3, "load")[:1280] - pad(3, THREE, w.keys(B, 3, "loader"), 1280, P, "load", B.dg[17], B.lw)
    return w.key(w.join(FOUR, (load - sent) % P, P))


def tag_inside(w, stuck):
    """With the AND step at 0 a tag is affine in the 256 bits of the key. A sound tag of round 2 tests the few solutions."""
    both = Rule("", *TAG_INSIDE.edits, *NO_MASK.edits)
    B = w.prepare(faults={3: (both, dict(KECCAK=lambda *a: tag(*a, stuck=stuck)))}, until=18)
    x, tags = B.s.message(18, 3, "load-commit")
    image = lambda key: int.from_bytes(tag(key.to_bytes(32, "little"), "load-commit", 3, 4, B.dg[18], x, stuck=True), "little")
    base, lead, free = image(0), {}, []
    for bit in range(256):                  # each row: the image of a sum of key bits, and this sum
        v, k = image(1 << bit) ^ base, 1 << bit
        while v and v.bit_length() in lead:
            v, k = v ^ lead[v.bit_length()][0], k ^ lead[v.bit_length()][1]
        lead.update({v.bit_length(): (v, k)}) if v else free.append(k)
    v, k = int.from_bytes(tags[4], "little") ^ base, 0
    while v and v.bit_length() in lead:
        v, k = v ^ lead[v.bit_length()][0], k ^ lead[v.bit_length()][1]
    old, old_tags = B.s.message(2, 3, "toss-1")
    fits = [key for pick in itertools.product((0, 1), repeat=len(free)) for key in [functools.reduce(int.__xor__, (f for f, p in zip(free, pick) if p), k).to_bytes(32, "little")]
            if PRF(key, "echo", "toss-1", 3, 4, B.dg[2], old).read(32) == old_tags[4]]
    known = w.keys(B, 3, "loader") | dict(zip([4], fits))
    load = B.s.values(17, 3, "load")[:1280] - pad(3, FOUR, known, 1280, P, "load", B.dg[17], B.lw)
    got, remark = w.key(w.join(FOUR, load % P, P))
    return got, "rank %d, %s, %s" % (256 - len(free), "a key that gives the tag of round 2" if fits else "no key that gives the tag of round 2", remark)


def shows(w, S):
    """The adversary tries the batch share, and the load with the mask, under the worker's key for party 4, and then the stored share if it lies in the worker's memory."""
    B = w.prepare(S, faults={3: (SHOWS, dict(MEMORY=memory))}, until=18)
    if B.s.aborts:
        return False, "party 3 refuses at %s" % B.s.aborts[3]
    m, true = B.s.message(18, 3, "shown"), w.g[3].shares[w.g.name]
    lasting = [true.sq, true.sh, w.g[3].hk, true.keys[4], PRF(true.keys[4], "loader", B.sid).read(32)]
    held = [name for name, x in zip(("sq", "sh", "hk", "the lasting key with 4", "the loader's key with 4"), lasting) if any(type(x) is type(y) and np.array_equal(x, y) for y in m.values())]
    more = {4: m["run", "keys", 4]} if 4 in S else {}
    load = B.s.values(17, 3, "load")[:1280] + m["M",][:1280] - pad(3, S, w.keys(B, 3, "loader") | more, 1280, P, "load", B.dg[17], B.lw)
    tries = [w.unpad(B, m["b", "s1"].ravel(), more), w.join(S, load % P, P)] + ([w.join(S, m["share", "sq"] * lagrange(S, q)[2] % q, q)] if ("share", "sq") in m else [])
    got, remarks = zip(*map(w.key, tries))
    return any(got), "%s; memory holds %s" % (" and ".join(remarks), ", ".join(held) or "no lasting secret")


def shows_two(w, same):
    total = sum(l * w.g[c].shares[w.g.name].sq for c, l in zip((1, 2), lagrange(FOUR, q)))
    for who in [(3, 4)] if same else [(3,), (4,)]:
        B = w.prepare(faults={i: (SHOWS, dict(MEMORY=memory)) for i in who}, until=18)
        for i in who:
            total = total + B.s.message(18, i, "shown")["b", "s1"].ravel() - pad(i, [1, 2, i], w.keys(B, i, "loader"), 1280, q, "share", B.dg[17], B.lw)
    return w.key(centred(total, q))


def one_process(w, shared):
    """A value fault at party 3 in the ready batch A, and a worker fault at party 4 in a later batch, whose process may also hold A."""
    total = sum(l * w.g[c].shares[w.g.name].sq for c, l in zip((1, 2), lagrange(FOUR, q)))
    B = w.prepare(faults={4: (SHOWS, dict(MEMORY=lambda frame: memory(frame | (dict(ready=frame["place"].batches) if shared else {}))))}, until=18)
    m = B.s.message(18, 4, "shown")
    for i, x in ((3, w.bare(w.A, 3)), (4, m.get(("ready", w.A.sid, "s1"), m["b", "s1"]).ravel())):
        total = total + x - pad(i, [1, 2, i], w.keys(w.A, i, "loader"), 1280, q, "share", w.A.dg[17], w.A.lw)
    return w.key(centred(total, q))


def key_run():
    """Party 3 shows its memory at the end of key generation. The share in it signs beside the corrupt ones, and its key with party 1 is the one that this party stores."""
    g = Group(WHOLE, "faults", 3, 4, corrupt=(1, 2))
    g[3].build = build(SHOWS_KEY)
    g[3].build.keygen.MEMORY = memory
    s = g.open_keygen()
    while "shown" not in s.sent[s.round()][3]:
        s.step()
    share = s.memory(1)["share"]
    m = s.message(s.round(), 3, "shown")
    pts = [s.memory(c)["share"].sq for c in (1, 2)] + [m["share", "sq"]]
    return m["share", "keys", 1] == share.keys[3] and judge_key(WHOLE.signing.public_key(share.rho, share.t), sum(x * l for x, l in zip(pts, lagrange(THREE, q))) % q)


if __name__ == "__main__":
    group = Group(WHOLE, "faults", 3, 4, corrupt=(1, 2))
    group.keygen()
    printed, apart = World(group, ready=True), World(group, LOADER, ready=True)
    spare, spare_apart, worker, both = World(group, SPARE), World(group, LOADER, SPARE_LOADER), World(group, LOADER, WORKER_PAD), World(group, LOADER, WORKER_LOAD)
    KEY, SHARE, PART = ("the key", "no key"), ("the batch share", "not the batch share"), ("part of s1", "nothing")
    table([
        ("event", "no fault, as printed", lambda: honest(printed), ("signs", "fails")),
        ("event", "no fault, with a loader", lambda: honest(apart), ("signs", "fails")),
        ("event", "worker fault in key generation", key_run, KEY),
        ("event", "value fault after the load: c + K in the product of round 4, four signers", lambda: other_c(printed), ("the batch share and no key", "another result")),
        ("event", "value fault: nonce, cover and pad dropped in one message of round 4, four signers", lambda: bare_one(printed, "share"), SHARE),
        ("control", "the same share, less the pads with corrupt parties", lambda: bare_one(printed, "key"), KEY),
        ("event", "this fault at parties 3 and 4 in one batch", lambda: bare_two(printed, True), KEY),
        ("control", "at party 3 in one batch and at party 4 in another", lambda: bare_two(printed, False), KEY),
        ("event", "value fault: the nonce dropped in round 4, and the coordinator names a set of T", lambda: no_nonce(printed, THREE), KEY),
        ("control", "the same fault in a set of T + 1", lambda: no_nonce(printed, FOUR), KEY),
        ("control", "a set of T, where C1 refuses fewer than T + 1", lambda: no_nonce(spare, THREE), KEY),
        ("event", "a tag on the input of an earlier batch's pad, with that batch's share", lambda: tag_input(printed), PART),
        ("control", "the same, with a loader", lambda: tag_input(apart), PART),
        ("event", "a zeroed mask before a load, then zeros under the pad of that load", lambda: pad_input(printed), KEY),
        ("control", "the same, with a loader", lambda: pad_input(apart), KEY),
        ("event", "with a loader, but the pad on the load under the worker's keys: a zeroed mask, and a tag on the input of that pad", lambda: tag_same(both), PART),
        ("control", "the same, with that pad under the loader's keys", lambda: tag_same(apart), PART),
        ("event", "a zeroed mask at party 3 in one batch, and at party 4 in another, where its digest is that of the first", lambda: old_digest(printed, True), KEY),
        ("control", "the same, with a sound digest", lambda: old_digest(printed, False), KEY),
        ("control", "the same, with the old digest and a loader", lambda: old_digest(apart, True), KEY),
        ("event", "a zeroed mask, and the AND step of Keccak at 0 in one tag", lambda: tag_inside(printed, True), KEY),
        ("control", "a zeroed mask and a sound tag", lambda: tag_inside(printed, False), KEY),
        ("control", "a zeroed mask and the AND step at 0, with a loader", lambda: tag_inside(apart, True), KEY),
        ("event", "worker fault after the load, as printed, four signers", lambda: shows(printed, FOUR), KEY),
        ("control", "the same, with a loader", lambda: shows(apart, FOUR), KEY),
        ("event", "with a loader, but the pad on the share of s1 under the worker's keys", lambda: shows(worker, FOUR), KEY),
        ("event", "with a loader, worker faults at parties 3 and 4 in one batch", lambda: shows_two(apart, True), KEY),
        ("control", "at party 3 in one batch and at party 4 in another", lambda: shows_two(apart, False), KEY),
        ("event", "with a loader, a value fault at party 3 in one batch and a worker fault at party 4 in another, where one process holds both batches", lambda: one_process(apart, True), KEY),
        ("control", "the same, with a process for each batch", lambda: one_process(apart, False), KEY),
        ("event", "with a loader, in a set of T", lambda: shows(apart, THREE), KEY),
        ("control", "with a loader that refuses fewer than T + 1", lambda: shows(spare_apart, THREE), KEY),
    ])
