"""Graupel, a stored record that loads with no checksum: zeros in the share, and a table swapped with its hash.

Run: python3 attacks-graupel-record.py   (about three minutes on four cores)
Parties: those of _graupel.py at 2 of 3. A host loads the bytes of its record by the tests of specs/graupel.md, section
12.1, which refuse a zero key. The rule that is dropped is the checksum.
Zeros over the residues at five of the six primes, 268,800 of the share's 322,560 bytes, leave a share of v of the form m / q_0 plus a public value. The message
of R2 has 46 bits and q_0 has 28, so it shows m, an exact linear equation modulo q_0 on the share, once its pad is off.
The pad comes off in three ways: (a) the other signer is corrupt, (b) both signers have the hole and the pads cancel,
(c) the hole runs on to the last byte of the pair key, and the coordinator guesses this byte and plays the other signer.
One attempt gives one equation, so the count is at most the degree of the ring, if the second halves have full rank. It is
run whole on 6 and 10 components, and on the ring of the specification the equations of one batch are tested. A hole on
sectors 109 to 633 of 512 bytes, in a record that starts on a sector, leaves ten residues at q_5. In way (a) each is one of
three values, and a search finds them. A page of zeros serves in a resharing (attacks-graupel-reshare-lists.py).
The last plays drop the duty that nobody else writes the store. A writer that replaces the table's hash can load a table in which the payload of the conjugate rows is moved by a known
value. The evaluation is ideal, so this is a stand-in that holds s + D in place of s. Beside a corrupt signer, responses
then leave that the true test rejects. The play stops there, and attacks-graupel-rejected.py counts what such responses
give. The checksum stops a change of a part by a writer who neither reads the record nor sees a load. It passes a whole
record of the writer's own.
"""
from multiprocessing import Pool

from _graupel_builds import *

S, MESSAGE, AT, SECTORS, PAGE = [1, 2], b"approved", 2083, (109 * 512, 634 * 512), (20 * 4096, 21 * 4096)


def seal(record):
    return record + Hash("stored", record)[:32]


def load(data, R, checksum=True):
    record, i, N = data[:-32], data[AT - 1], data[65]
    if checksum and seal(record) != data:
        raise Refuse("the checksum")
    keys = AT + 21 * R.n
    pair, ck, committee = split(record[keys:keys + 32 * N], 32), record[keys + 32 * N:][:32], record[keys + 32 * N + 40:][:64]
    if not any(ck) or not any(committee) or any(not any(k) for j, k in enumerate(pair, 1) if j != i):
        raise Refuse("a zero key")
    return dict(group=record[:AT - 1], i=i, share=record[AT:keys], pair=pair, ck=ck)


def holed(deal, i, primes=5, more=0):
    """The sealed record of party i with zeros over the last primes of the share and some bytes after it, or over a range."""
    data, limb = seal(deal.stored(i)), deal.ring.n * 7 // 2
    start, end = primes if type(primes) is tuple else (AT + (6 - primes) * limb, AT + 6 * limb + more)
    return data[:start] + bytes(end - start) + data[end:]


def equations(c, n, way, blocks=8, primes=5):
    """One batch up to R2. Gives rows on the residues of the unknown element modulo q_0 and q_5, and the messages with no pad."""
    deal = DEALS[c]
    R, co = deal.ring, Coordinator(deal.group)
    new = lambda record, i: Party(record, deal.loaded, source=Source(f"{i}, {n}"))
    parties = {1: new(load(holed(deal, 1, primes, 63 * (way == "c")), R, False), 1)}
    if way == "c":
        parties[2] = new(dict(deal.records[2], share=bytes(21 * R.n), ck=bytes(32), pair=[bytes(32)] * 3), 2)
    else:
        parties[2] = new(load(holed(deal, 2, primes), R, False) if way == "b" else deal.records[2], 2)
    one, two, _ = prepare(co, parties, blocks)
    made = co.evaluate(deal.loaded, co.relay(one), co.relay(two))
    request = co.request(range(7 * blocks), b"", MESSAGE)
    first = parties[1].R1(request, b"", MESSAGE)
    if way == "c":
        view1 = Hash("opening-view", parties[2].b["view0"], request[64:], co.mu)
        fits = lambda k: PRF(k, "view-key", 1, 2, view1, 2).read(32) == first[-32:]
        parties[2].pair = [next(k for k in (bytes(31) + bytes([x]) for x in range(256)) if fits(k))] * 3
    sent = each(parties, "R2", co.after_R1({1: first, 2: parties[2].R1(request, b"", MESSAGE)}))
    rows, values = [], []
    for at, j in enumerate(co.picked):
        cv, hv = deal.loaded.ev.ct_v(made[j // 7], j % 7, co.picked[j][3])
        y = unpack(sent[1][6 * at:6 * at + 6], V_MOD, 1)
        y = y + (parties[2].pad("pad-v", co.view2, j, hv, V_MOD, 1) if way in "ac" else unpack(sent[2][6 * at:6 * at + 6], V_MOD, 1))
        values.append((int(y[0]) - int(crt(R.co(cv[0])[:, 0, :1])[0]) * V_MOD // Q) % V_MOD)
        row = lambda p: (lambda c1: SHAPE[c] @ np.concatenate([c1[:, :1], -c1[:, :0:-1]], axis=1) % QS[p])(R.co1(cv[1][p], p)).ravel()
        rows.append(np.concatenate([row(0), row(5)[-10:]]))
    return np.array(rows, dtype=np.int32), np.array(values)


def read(y):
    """The residue modulo q_0 behind m / q_0 on the scale of R2."""
    return np.array([(2 * int(x) * QS[0] + V_MOD) // (2 * V_MOD) * (Q // QS[0]) % QS[0] for x in y])


def last_ten(deal, rows, y):
    """Way (a) on a hole that leaves the last ten residues at q_5. Gives the ten values of ok and the messages less their term."""
    p, (alpha, of) = QS[5], weights(1, S, [2])
    guess = np.indices((3,) * 10).reshape(10, -1) - 1
    share = (residues(alpha)[5, 0] * guess + residues(of[2])[5, 0] * deal.ring.co(deal.party(2).ok)[5].ravel()[-10:, None]) % p
    m = sum(rows[:, -10 + t, None].astype(np.int64) * share[t] % p for t in range(10)) % p * pow(Q // p, -1, p) % p
    left = (y[:, None] - np.rint(m * (V_MOD / p)).astype(np.int64)) % V_MOD
    off = left * (QS[0] / V_MOD) % 1
    best = int(np.minimum(off, 1 - off).max(axis=0).argmin())
    return guess[:, best], left[:, best]


def unknown(deal, way):
    """For the judge: the element that the equations weigh, by coefficient modulo q_0."""
    share = deal.ring.co(deal.party(1).ok)[0]
    return (deal.secret["ok"] if way == "b" else share * lagrange(1, S)) % QS[0]


def exact(c, way, primes=5):
    rows, y = equations(c, 0, way, 1, primes)
    x = unknown(DEALS[c], way).ravel().astype(object)
    if primes == SECTORS:
        ten, y = last_ten(DEALS[c], rows, y)
        assert (ten == DEALS[c].secret["ok"].ravel()[-10:]).all()
        x[-10:] = 0
    return int((rows[:, :-10].astype(object) @ x % QS[0] == read(y)).sum()), len(y)


def whole(c, way):
    deal, p = DEALS[c], QS[0]
    rows, values = (np.concatenate(x) for x in zip(*POOL.starmap(equations, [(c, n, way) for n in range(deal.ring.n // 56 + 1)])))
    rows, values = rows[:deal.ring.n + 4, :-10], read(values[:deal.ring.n + 4])
    rank, agree, x = solve(rows, values, p)
    x = x.reshape(c, 256)
    if way == "a":
        alpha, of = weights(1, S, [2])
        x = (x - residues(of[2])[0] * deal.ring.co(deal.party(2).ok)[0]) % p * residues(1 / alpha)[0] % p
    return len(values), x


def swapped(deal, moved, checksum, renamed):
    """Party 1 loads the written record and table, and party 2 is corrupt. Gives the released attempts and those of them
    that the test on the true key rejects."""
    shift = np.zeros((11, 256), dtype=np.int64)
    shift[0, 0] = moved
    name = Hash("table", deal.hash, shift.tobytes())
    loaded = Loaded(deal.ring, deal.table, name, StandIn(deal.ring, dict(deal.secret, s=deal.secret["s"] + shift)))
    write = lambda data: data[:2018] + name + data[2082:] if renamed else data
    records = {1: load(write(seal(deal.stored(1))), deal.ring, checksum), 2: load(write(seal(deal.stored(2))), deal.ring, False)}
    parties, co = {i: Party(r, loaded) for i, r in records.items()}, Coordinator(records[2]["group"])
    prepare(co, parties, 8)
    blocks = parties[1].b["block"]
    v, sent = session(co, parties, range(56), MESSAGE)
    released = [j for j in v if np.abs(co.unmask(j, co.sums(j, sent)[1], decode(co.sums(j, sent)[0], 2))).max() < 2**19]
    def passes(j):
        a, c = blocks[j // 7]["attempts"][j % 7], co.picked[j][3]
        return block.accepts(block.v_of(a["Er"], c, block.u_of(a["x"], deal.secret["s"]), block.e_of(c), deal.secret["Gamma"]), a["cell"])
    return len(released), sum(not passes(j) for j in released)


def stops(play, *inputs):
    try:
        return play(*inputs)
    except Refuse as stop:
        return str(stop)


DEALS = {c: Deal(2, 3, "record", c) for c in (6, 10, 60)}
SHAPE = {c: structure(d.ring)[0].T.astype(np.int64) for c, d in DEALS.items()}
full = DEALS[60]
for text, data, checksum in (("a hole, under the checksum", holed(full, 1), True), ("zeros to the end, with no checksum", holed(full, 1, 5, 297), False),
                             ("a hole over a whole pair key, with no checksum", holed(full, 1, 5, 64), False)):
    stop = stops(load, data, full.ring, checksum)
    report("control", f"{text}: the loader stops at {stop}; the record loads", type(stop) is dict)
WAYS = {"a": "the other signer is corrupt", "b": "both signers have the hole", "c": "one byte of the pair key is left", "d": "one hole, nobody corrupt"}
for way, primes in (("d", 5), ("a", 4), ("a", PAGE), ("a", 5), ("a", SECTORS), ("b", 5), ("c", 5)):
    right, count = exact(60, way, primes)
    assert count
    where, gains = {PAGE: "on one page", SECTORS: "on 525 sectors"}.get(primes, f"at {primes} primes"), way != "d" and primes in (5, SECTORS)
    report("play" if gains else "limit", f"60 components, zeros {where}, {WAYS[way]}: {right} of {count} equations are exact", right == count if gains else right)
with Pool(4) as POOL:
    for c, way in ((6, "a"), (10, "a"), (6, "b"), (6, "c")):
        count, x = whole(c, way)
        deal = DEALS[c]
        if way == "c":
            report("play", f"{c} components, {WAYS[way]}: {count} attempts give the share modulo q_0", (x == unknown(deal, way)).all())
        else:
            report("play", f"{c} components, {WAYS[way]}: {count} attempts give ok, then a forgery", forges(deal.pk, s1_from_ok(deal.loaded, centred(x, QS[0]))))
deal = DEALS[6]
for text, inputs in (("the hash replaced, under the checksum", (10**4, True, True)), ("the table alone replaced", (10**4, False, False))):
    report("control", f"{text}: the party stops at {stops(swapped, deal, *inputs)}; an attempt opens", type(stops(swapped, deal, *inputs)) is tuple)
own = seal(deal.group + bytes([1]) + bytes(21 * deal.ring.n) + bytes(32) + bytes(range(96)) + deal.stored(2)[-137:])
report("play", "a whole record that the writer formed and sealed loads under the checksum", type(stops(load, own, deal.ring)) is dict)
for moved in (0, 10**4):
    released, rejected = swapped(deal, moved, False, True)
    assert released
    report("play" if moved else "control", f"table and hash replaced, payload moved by {moved}: {released} of 56 responses leave, and the true test rejects {rejected} of them", rejected)
