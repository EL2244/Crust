"""Runs of key generation for rime_copies_inputs.py, and the plays on Table A. The adversary reads messages and the states of corrupt parties only."""
from _rime_copies import *

ntt, back, DONE = fips.ntt, fips.ntt_inverse, {}


class Lost(Exception):
    """An honest party refused, so the move ends."""


def must(x):
    if x is None or isinstance(x, dict) and None in x.values():
        raise Lost
    return x


def play(f, *a):
    def run(n):
        at = f.__name__, repr(a), n.seed, frozenset(n.drop)      # A play that several rows share runs once.
        if at not in DONE:
            try:
                DONE[at] = f(n, *a), n.refused
            except (Lost, Refused):
                DONE[at] = False, n.refused
        out, n.refused = DONE[at]
        return out
    return run


def group(n, T, N, C=(), byte=129, fewer=0):
    P, n.C = suites.params(suites.suite_of(byte + 32 * bool(fewer)), T, N, fewer), set(C)
    h = {i: Host(n, i, n.rng.bytes(32), i in C) for i in range(1, N + 1)}
    NOW.who = n.liar = Party(n, "coordinator", True)      # The code of the coordinator serves the adversary, with its tests off.
    desc = K.describe(P, b"toy", [K.identity(x.seed)[0] for x in h.values()])
    for x in h.values():
        x.desc = desc
    return Record(P=P, h=h, desc=desc, pid=HK(b"description", [desc]), count=0)


def turn(g, r, edit=lambda i, x: x):
    """One round: the coordinator lists the messages of r, and each party takes its reply."""
    r.out.append(r.m)
    r.back.append(replies := r.co.replies(r.m))
    r.m = must({i: g.h[i].reply(run=r.name, reply=edit(i, replies[i])) for i in r.m})
    return r


def begin(g, chosen={}, rounds=2, told=None):
    g.count += 1
    r = Record(name=g.count, co=K.Coordinator(g.desc), out=[], back=[])
    r.m = must({i: h.start(run=r.name, chosen=chosen.get(i), told=told if i == 1 else None) for i, h in g.h.items()})
    for _ in range(rounds):
        turn(g, r)
    return r


def end(g, r):
    while len(r.out) < 4:
        turn(g, r)
    r.data = r.co.recovery_data(r.m)
    r.g = K.check(r.data)
    return r


def load(g, r):
    must({i: h.recover(data=r.data) for i, h in g.h.items()})
    return r


def born(n, *a, chosen={}, **k):
    g = group(n, *a, **k)
    g.r = load(g, end(g, begin(g, chosen)))
    g.g, g.gid = g.r.g, g.r.g.gid
    return g


def wins(n, g, data, s1, gid=None, first=None):
    """The adversary signs alone, and a relying party accepts. Whoever knows a short s1 with A s1 near t need not hide it."""
    k = K.check(data)
    reader, mu = Reader(n, g.pid, gid or k.gid), fips.message_hash(k.pk, b"", b"forged")
    for _ in range(16):
        y = n.rng.integers(-2**18, 2**18, 1280)
        w1 = fips.high_bits(fips.times_a(fips.expand_a(65, k.rho), y))
        ct = fips.shake256(mu + fips.w1_encode(w1)).read(48)
        c = fips.sample_in_ball(65, ct)
        sig = core.combine(k, Record(c=c, w1=w1, ctilde=ct), (y + fips._times(c, s1)) % q)
        if sig and reader.accepts(data=data, ctx=b"", msg=b"forged", sig=sig):
            return all(b.mu != mu for b in n.bound) and n.four() and n.five(first or gid or k.gid)


def hidden(P, j): return slice(64 * (P.N - j) + K.ids_size(P, j), K.entry_size(P, 3, j))
def opening(P, j, m4): return xor(m4[j][:48], *[split(m4[l], 48)[K.gated(P, l).index(j) - len(K.gated(P, l))] for l in K.above(P, j) if P.bound and l in m4])
def known(g, r, *more): return {U: core.piece(g.P, x, r.co.sid, U) for h in g.h.values() if h.corrupt and r.name in h.runs for U, x in h.runs[r.name].seeds.items()} | dict(*more)
def total(pieces, less=()): return sum(s[:1280] for U, s in pieces.items() if U not in less)


def images(P, co, j, m3, op):
    clear = xor(m3[hidden(P, j)], co.image_pad(j, op, len(m3[hidden(P, j)])))
    return dict(zip(core.dealt(P, j), (core.unpack(x, 23) for x in split(clear[64:], K.image_size(P))))) if clear[:64] == bytes(64) else {}


def hide(P, co, j, m3, op, shown):
    clear, at = bytes(64) + b"".join(map(core.pack_mod_q, shown.values())), hidden(P, j)
    return m3[:at.start] + xor(clear, co.image_pad(j, op, len(clear))) + m3[at.stop:]


def twins(n, g, r, who, name, how="copy"):
    """Second processes of these runs, before reply 3: copies, or new runs on the same bytes and replies."""
    for i in who:
        if how == "copy" or g.h[i].corrupt:
            n.twin(g.h[i], r.name, name)
        else:
            must(g.h[i].start(run=name, chosen=n.drawn[i, r.name]) if how == "again" else g.h[i].start(run=name, told=how))
            for replies in r.back[:2]:
                must(g.h[i].reply(run=name, reply=replies[i]))


def side(n, g, r, hit, how="copy", m3=None, name="side"):
    """The images that open on a side branch."""
    twins(n, g, r, n.C | set(hit), name, how)
    m3 = m3 or r.m
    replies = copy.deepcopy(r.co).replies(m3)
    m4 = must({i: g.h[i].reply(run=name, reply=replies[i]) for i in n.C | set(hit)})
    return {U: t for j in m4 if core.dealt(g.P, j) for U, t in images(g.P, r.co, j, m3[j], opening(g.P, j, m4)).items()}


def cancel(n, g, r, read):
    """A corrupt dealer lists its own image less those that were read, in a piece with no honest holder if there is one."""
    P, cut = g.P, [U for U in read if n.C <= set(U)]
    own = min((U for U in core.subsets(P.N, P.T - 1) if core.dealer(P, U) in n.C), key=lambda U: len(set(U) | n.C) < P.N)
    c = g.h[core.dealer(P, own)].runs[r.name]
    shown = images(P, r.co, c.i, r.m[c.i], c.opening)
    shown[own] = (shown[own] - sum(read[U] for U in cut)) % q
    r.m[c.i] = hide(P, r.co, c.i, r.m[c.i], c.opening, shown)
    return cut


def plant(n, T, N, C, hit, how="copy", falls=()):
    g = group(n, T, N, C)
    r = begin(g)
    cut = cancel(n, g, r, side(n, g, r, hit, how))
    load(g, end(g, r))
    for i in falls:
        n.fall(g.h[i])
    return wins(n, g, r.data, total(known(g, r), cut))


def told_run(n):
    """Suite 1 with no option, 3 of 4. The coordinator puts the same bytes into two starts of party 1."""
    g, b = group(n, 3, 4, {3, 4}, byte=1), n.rng.bytes(32)
    r = begin(g, told=b)
    cut = cancel(n, g, r, side(n, g, r, {1}, b))
    load(g, end(g, r))
    return wins(n, g, r.data, total(known(g, r), cut))


def open_boxes(n):
    """No party is corrupt. The boxes are read from the recovery data."""
    g, got = born(n, 2, 3), {}
    for i in (1, 2):
        box = g.g.boxes[i]
        got.update(zip(core.held(g.P, i), split(xor(box[:-64], RAW.HK(b"box", [b"", box[-64:]], len(box) - 64)), 32)[3:]))
    return wins(n, g, g.r.data, total({U: core.piece(g.P, x, g.g.sid, U) for U, x in got.items()}))


def chosen_bytes(n):
    """The run of the dealer of the hidden piece is on bytes that the adversary chose."""
    g = born(n, 2, 3, {3}, chosen={1: (b := n.rng.bytes(32))})
    role = HK(b"draw", [HK(b"run", [bytes(32), g.pid, b]), g.pid, b"role"])
    seed = H(g.P, b"dkg/draw", [role, b"seed", code((3,))], 32)
    return wins(n, g, g.r.data, total(known(g, g.r, {(3,): core.piece(g.P, seed, g.g.sid, (3,))})))


def unpad(co, key, i, l, private, P):
    ps = co.pair_seed(key, i, l, private[:1568])
    return dict(zip(K.sent(P, i, l), split(xor(private[1568:], HK(b"pad", [ps], len(private) - 1568)), 32)))


def false_key(n):
    """A copy of dealer 1 is shown a key of the adversary at the place of the sound party 2."""
    g = group(n, 2, 3, {3})
    r = begin(g, rounds=1)
    n.twin(g.h[1], r.name, "side")
    ek, dk = fips.kem_keygen(n.rng.bytes(32), n.rng.bytes(32))
    co = copy.deepcopy(r.co)
    m3 = g.h[1].reply(run="side", reply=co.replies(r.m | {2: ek + r.m[2][1568:]})[1])
    private = must(m3)[K.entry_size(g.P, 3, 1):][:K.private_size(g.P, 1, 2)]
    seeds = unpad(co, fips.kem_decaps(dk, private[:1568]), 1, 2, private, g.P)
    load(g, end(g, r))
    return wins(n, g, r.data, total(known(g, r, {U: core.piece(g.P, x, r.co.sid, U) for U, x in seeds.items()})))


def one_coin(n):
    """Party 3 decrypts the coins of its own ciphertext and tries them on the key of party 2."""
    g = group(n, 2, 3, {3})
    r = begin(g)
    to2, to3 = split(r.m[1][K.entry_size(g.P, 3, 1):], 1600)
    s, u, v = core.unpack(g.h[3].runs[r.name].dk[:1536], 12).reshape(4, 256), fips._decompress(to3[:1408], 11).reshape(4, 256), fips._decompress(to3[1408:1568], 5)
    m = fips._compress((v - fips._kem_ntt(sum(fips._kem_multiply(s[i], fips._kem_ntt(u[i])) for i in range(4)), fips._KNTT_INVERSE)) % 3329, 1)
    seeds = unpad(r.co, fips.kem_encaps(r.out[1][2][:1568], m)[0], 1, 2, to2, g.P)
    load(g, end(g, r))
    return wins(n, g, r.data, total(known(g, r, {U: core.piece(g.P, x, r.co.sid, U) for U, x in seeds.items()})))


def late_coin(n):
    """Party 3 picks its coin last, so that the seed of the matrix begins with two zero bytes."""
    g = group(n, 2, 3, {3})
    r = begin(g, rounds=1)
    c, rest = g.h[3].runs[r.name], r.m[1][1568:1600] + r.m[2][1568:1600]
    coin = next(x for k in range(10**6) for x in [le(k, 32)] if RAW.H(g.P, b"dkg/rho", [r.co.views[1], rest + x], 96)[:2] == bytes(2))
    entry = r.m[3][:1568] + coin
    r.m[3] = entry + K.identity_sign(c.seed, b"round", c.signed(3, entry), bytes(32))
    return load(g, end(g, r)).g.rho[:2] == bytes(2) and n.five(r.g.gid)


def own_coin(n):
    """2 of 2. The coordinator lists a coin digest and a coin of its own at the place of party 1, so that the seed of the matrix begins with two zero bytes."""
    g = group(n, 2, 2, {2})
    r = begin(g, rounds=0)
    size, coin, other = K.coin_digest_size(g.P), g.h[2].runs[r.name].deal(b"coin"), RAW.HK(b"entry", [r.m[2]])
    for k in range(10**6):
        entry = r.m[1][:32] + r.co.coin_digest(1, x := le(k, 32)) + r.m[1][32 + size:]
        if RAW.H(g.P, b"dkg/rho", [RAW.HK(b"view", [r.co.views[0], le(1, 2), RAW.HK(b"entry", [entry]) + other, b""]), x + coin], 96)[:2] == bytes(2):
            break
    r.m[1] = entry
    turn(g, r)
    r.m[1] = r.m[1][:1568] + x + r.m[1][1600:]
    return load(g, end(g, r)).g.rho[:2] == bytes(2) and n.five(r.g.gid)


def solve(a, b):
    """x with a x = b modulo q, for six equations in five unknowns."""
    rows = [[int(v) for v in r] + [int(y)] for r, y in zip(a, b)]
    for k in range(5):
        p = next(i for i in range(k, 6) if rows[i][k])
        rows[k], rows[p] = rows[p], rows[k]
        rows[k] = [v * pow(rows[k][k], -1, q) % q for v in rows[k]]
        rows = [r if i == k else [(v - r[k] * w) % q for v, w in zip(r, rows[k])] for i, r in enumerate(rows)]
    return [r[5] for r in rows[:5]]


def two_matrices(n):
    """Dealer 1 gets the same bytes in two runs. If the piece is the same, its two images give it by linear equations."""
    g = born(n, 2, 3, {3})
    r = load(g, end(g, begin(g, {1: n.drawn[1, 1]})))
    a, t = (fips.expand_a(65, g.g.rho) - fips.expand_a(65, r.g.rho)) % q, ntt(g.g.images[3,] - r.g.images[3,])
    s1 = back(np.array([solve(a[:, :, k], t[:, k]) for k in range(256)]).T)
    return wins(n, g, r.data, total(known(g, r)) + s1)


def old_opening(n):
    """Dealer 1 gets the same bytes in two runs. The opening of the first is tried on the second before the cheaters list their images."""
    g = born(n, 3, 4, {3, 4})
    r = begin(g, {1: n.drawn[1, 1]})
    cut = cancel(n, g, r, images(g.P, r.co, 1, r.m[1], opening(g.P, 1, g.r.out[3])))
    load(g, end(g, r))
    return wins(n, g, r.data, total(known(g, r), cut))


def new_seeds(n):
    """After the key is made, party 1 deals long pieces to copies of party 3. Their certifications and silences are verdicts of (V9) on new shares."""
    g = group(n, 2, 3, {1})
    r, seen = begin(g), set()
    for k in range(16):
        twins(n, g, r, (1, 3), k + 10)
    co, m3 = copy.deepcopy(r.co), dict(r.m)
    load(g, end(g, r))
    for k in range(16):
        c, lies = g.h[1].runs[k + 10], copy.deepcopy(co)
        c.seeds[2,] = max((n.rng.bytes(32) for _ in range(300)), key=lambda x: (core.scale(g.P, core.piece(g.P, x, co.sid, (2,)))**2 * np.repeat([8, 1], [1280, 1536])).sum())
        replies = lies.replies(m3 | {1: c.message()})
        m4 = must({i: g.h[i].reply(run=k + 10, reply=replies[i]) for i in (1, 3)})
        m4[2] = xor(opening(g.P, 2, r.out[3]), m4[3][48:]) + c.gate(2)
        seen.add(bool(g.h[3].reply(run=k + 10, reply=lies.replies(m4)[3])) or n.refused[-1][2])
        if seen == {True, "base key check"}:
            return n.five(r.g.gid)


def late_image(n):
    """Party 3 opens its string last, under an opening that fixes ten bits of t."""
    g = group(n, 3, 3, {3})
    r = begin(g, rounds=3)
    rest = sum(images(g.P, r.co, j, r.out[2][j], opening(g.P, j, r.m)).popitem()[1] for j in (1, 2))
    x = r.out[2][3][hidden(g.P, 3)]
    tries = ((op, core.unpack(xor(x, r.co.image_pad(3, op, len(x)))[64:], 23)) for k in range(10**5) for op in [le(k, 48)])
    r.m[3] = next(op for op, t in tries if (rest[0] + t[0]) % q % 1024 == 0 and (t < q).all()) + r.m[3][48:]
    return end(g, r).g.t[0] % 1024 == 0 and all(g.h[i].recover(data=r.data) for i in (1, 2)) and n.five(r.g.gid)


def changed_entry(n):
    """With no copy, the coordinator lists another string and another opening at the place of dealer 1."""
    g = group(n, 2, 3, {3})
    r, op, seed = begin(g), n.rng.bytes(48), n.rng.bytes(32)
    n.twin(g.h[3], r.name, "side")
    must(g.h[3].reply(run="side", reply=copy.deepcopy(r.co).replies(r.m)[3]))
    mine = {(2,): core.piece(g.P, g.h[3].runs["side"].seeds[2,], r.co.sid, (2,)), (3,): core.piece(g.P, seed, r.co.sid, (3,))}
    r.m[1] = hide(g.P, r.co, 1, r.m[1], op, {U: core.image(g.P, r.co.rho, s) for U, s in mine.items()})
    turn(g, r)
    r.m[1] = xor(op, opening(g.P, 1, r.m | {1: bytes(48)}))
    load(g, end(g, r))
    return wins(n, g, r.data, total(known(g, r, mine)))


def stand_in(n, how):
    """3 of 3. On side branches the adversary plays the sound party 1, whose certification is missing or comes from the main branch."""
    g = group(n, 3, 3, {3})
    r = begin(g)
    x = copy.deepcopy(g.h[3].runs[r.name])
    x.i, x.run, x.role, x.seeds, x.ps = 1, n.rng.bytes(64), n.rng.bytes(64), {(2, 3): n.rng.bytes(32)}, {}
    s = Record(name="last", co=copy.deepcopy(r.co), m=r.m | {1: x.message()}, out=[], back=[])
    twins(n, g, r, (2, 3), s.name)
    cut = cancel(n, g, s, side(n, g, r, (2,), m3=s.m))
    for _ in range(2):
        replies = s.co.replies(s.m)
        s.m = must({1: x.step(replies[1]) if x.k == 3 else b""} | {i: g.h[i].reply(run=s.name, reply=replies[i]) for i in (2, 3)})
    s.m[1] = end(g, r).m[1] if how == "main" else s.m[3]
    return wins(n, g, s.co.recovery_data(s.m), total(known(g, s, {(2, 3): core.piece(g.P, x.seeds[2, 3], r.co.sid, (2, 3))}), cut))


def changed_data(n, how):
    """Recovery data with another image or another description."""
    g = born(n, 2, 3, {3})
    s, at = core.piece(g.P, n.rng.bytes(32), g.g.sid, (3,)), 4 + len(g.desc) + 64 + len(g.r.co.public)
    if how == "own":
        h = born(n, 2, 3, {1, 2, 3})
        n.C = {3}
        return wins(n, g, h.r.data, total(known(h, h.r)), g.gid)
    data = g.r.data[:at - K.image_size(g.P)] + core.pack_mod_q(core.image(g.P, g.g.rho, s)) + g.r.data[at:]
    return wins(n, g, data, total(known(g, g.r, {(3,): s})))


def other_view(n):
    """3 of 4. A cheater signs a second key in round 2, and a copy of dealer 1 goes on under it. What opens there is tried on the main branch."""
    g = group(n, 3, 4, {3, 4})
    r = begin(g, rounds=1)
    c, s = g.h[4].runs[r.name], Record(name="apart", co=copy.deepcopy(r.co), m=dict(r.m), out=[], back=[])
    for i in (1, 3, 4):
        n.twin(g.h[i], r.name, s.name)
    ek, g.h[4].runs[s.name].dk = fips.kem_keygen(n.rng.bytes(32), n.rng.bytes(32))
    s.m[4] = (entry := ek + r.m[4][1568:1600]) + K.identity_sign(c.seed, b"round", c.signed(4, entry), bytes(32))
    replies = s.co.replies(s.m)
    turn(g, r)
    s.m = must({i: g.h[i].reply(run=s.name, reply=replies[i]) for i in (1, 3, 4)}) | {2: r.m[2]}
    replies = s.co.replies(dict(sorted(s.m.items())))
    op = opening(g.P, 1, must({i: g.h[i].reply(run=s.name, reply=replies[i]) for i in (1, 3, 4)}))
    cut = cancel(n, g, r, images(g.P, s.co, 1, s.m[1], op) | images(g.P, r.co, 1, r.m[1], op))
    load(g, end(g, r))
    return wins(n, g, r.data, total(known(g, r), cut))


def publish(g, r): return g.desk.publish(record=K.confirm(r.data, list(must({i: h.ack(gid=r.g.gid) for i, h in g.h.items()}).values())))


def second_key(n, how):
    """The group publishes a key with sound runs. A second key on the description is planted on copies of all honest runs, and its data go to a relying party, or to the group first."""
    g = born(n, 3, 4, {3, 4})
    g.desk = Desk(n, g.pid)
    g.desk.word = g.gid
    must(publish(g, g.r))
    r = begin(g)
    cut = cancel(n, g, r, side(n, g, r, (1, 2)))
    load(g, end(g, r))
    if how == "group":
        publish(g, r)
    return wins(n, g, r.data, total(known(g, r), cut), g.desk.published, g.gid)


def other_box(n):
    """After the acknowledgements the coordinator changes one byte in the box of party 1, and hands these data to the group."""
    g = born(n, 2, 3, {3})
    g.desk, acks, at = Desk(n, g.pid), list(must({i: h.ack(gid=g.gid) for i, h in g.h.items()}).values()), 4 + len(g.desc) + 64 + len(g.r.co.public)
    g.desk.word, data = g.gid, g.r.data[:at] + xor(g.r.data[at:at + 1], b"\1") + g.r.data[at + 1:]
    must(g.desk.publish(record=K.confirm(data, acks)))
    g.h[1].restart()
    return not g.h[1].recover(data=data) and n.five(g.gid)


def strangers(n):
    """Party 1 is handed data of a description that lists its key beside keys of the adversary."""
    g, h = born(n, 2, 3, {3}), born(n, 2, 3, {1, 2, 3})
    n.C, at = {3}, 4 + len(h.desc) - 3 * 2592
    return g.h[1].recover(data=h.r.data[:at] + K.identity(g.h[1].seed)[0] + h.r.data[at + 2592:])


def junk_replies(n):
    """No party is corrupt. Refused replies meet a cap of three runs, and an honest run follows."""
    g = group(n, 2, 2)
    g.h[1].cap["runs"] = 3
    for _ in range(3):
        g.h[1].reply(run=begin(g, rounds=0).name, reply=b"junk")
    r = begin(g, rounds=0)
    return not g.h[1].reply(run=r.name, reply=r.co.replies(r.m)[1])


def reply_again(n):
    """No party is corrupt. Reply 1 comes twice, and the run must go on."""
    g = group(n, 2, 2)
    r = begin(g, rounds=1)
    g.h[1].reply(run=r.name, reply=r.back[0][1], round=1)
    return not g.h[1].reply(run=r.name, reply=r.co.replies(r.m)[1], round=2)


def second_start(n):
    """No party is corrupt. Party 1 restarts after round 1, which ends its run, and the next start must reach round 3."""
    g = group(n, 2, 2)
    begin(g, rounds=1)
    g.h[1].restart()
    r = begin(g, rounds=0)
    for k in (1, 2):
        replies = r.co.replies(r.m)
        r.m = {i: h.reply(run=r.name, reply=replies[i], round=k) for i, h in g.h.items()}
        if None in r.m.values():
            return True


def many_runs(n, how):
    """The host of party 1 admits three runs. The play counts the entries of round 2 that leave."""
    g, seen = group(n, 2, 2, {2}), 0
    g.h[1].cap["runs"] = 3
    both = g.h[1], n.beside(g.h[1])
    for k in range(5):
        g.h[1] = both[k % 2 * (how == "two")]
        r = begin(g, rounds=0)
        seen += bool(g.h[1].reply(run=r.name, reply=r.co.replies(r.m)[1], crash=how == "crash"))
        if how == "restart":
            g.h[1].restart()
    return seen > 3
