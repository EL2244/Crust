"""Graupel: recorded answers of one copied signer, read after the good signers have fallen.

Run: python3 adaptive-graupel-later-falls.py   (about two minutes on four cores)
Parties, messages and sizes are those of _graupel.py at 17 of 17, on the whole ring, under all rules of the text. While
the batch runs nobody is corrupt, signer 1 is copied, and each other signer runs each step once. The coordinator records
all messages. Later it gets the stored records (share and pair keys) of the signers that fall, and no state of the batch.
Four answers to R3 give g_0. Eight more give g_1 and g_2, and a mean over 64 answers gives g_3. With these four
secrets, two answers of a copy that was led to a second challenge give the key, with no search over v'.
"""
from multiprocessing import Pool

from _graupel_lock import *

T, OWN, GAP, MEAN = 17, 86, 6, 64
deal = lean(Deal(T, T, "later falls"))
g, msg = deal.secret["g"], b"approved"
parties = {i: deal.party(i) for i in range(1, T + 1)}
co = Coordinator(deal.group)

# The batch, with a copy of signer 1 before End, and sessions up to the first release, with a copy before R3.
task = co.task(1, sorted(parties))
cms = co.relay(each(parties, "P1", task))
ops = co.relay(each(parties, "P2", cms))
three = each(parties, "P3", ops)
early = parties[1].clone()
reply = co.after_P3(three)
each(parties, "End", reply)
for j in range(7):
    heard = {}
    v = run_to_R3(co, parties, [j], msg, heard)
    late = parties[1].clone()
    sent = each(parties, "R3", co.values(v))
    if v and co.finish(j, sent):
        break
v, c, tilde, openers = v[j], co.picked[j][3], co.picked[j][2], heard["openers"]
released = decode(co.sums(j, sent)[0], T)[0]

# The reports on which the late copy answers. For g_n, two close values of digit 2 - n cross two values of digit 3 - n.
cross = lambda n: [with_digits(v, **{"d%d" % (2 - n): a, "d%d" % (3 - n): b}) for a in (5, 5 + GAP) for b in (100, 500)]
again = [with_digits(v, d0=digit(v, 0) + 1, d1=k) for k in range(MEAN)]


def answer(report):
    return late.clone().R3(co.values({j: report}))


# The early copy gets another sum of bodies, the same request and the openers that have shown.
for shift in range(1024, 16384, 1024):
    other = Coordinator(deal.group)
    other.task(1, sorted(parties))
    false_reply = other.after_P3(three, lambda k, body: body + shift)
    led = early.clone()
    led.End(false_reply)
    led.R1(co.bid + bytes([j]), b"", msg)
    second_v = led.R2(openers)
    if second_v:
        break
blind = {x: led.clone().R3(co.values({j: x})) for x in (0, HALF * P**3)}


def fallen(first, seen_reply):
    return [deal.party(i, kind=Shadow).follow(task, cms, ops, seen_reply, [j], msg, openers) for i in range(first, T + 1)]


def bare(job):
    first, report, message = job
    return bare_lock(fallen(first, reply), 1, j, {j: report}, message)


def read(pool, first, recorded):
    """What the records of the signers from first to T give."""
    y = dict(zip(recorded, pool.map(bare, [(first, x, m) for x, m in recorded.items()])))
    B = lambda x, n: rows(co.bid, j, tilde, x, T, n)
    found = {}
    for n in range(3):
        a, b, c_, d = cross(n)
        found[n] = ternary((B(a, n) - B(b, n))[OWN:] * (GAP * LOCK_MOD / P**2), ring_centred(y[a] - y[c_] - y[b] + y[d])[OWN:])
    rest = np.array([(y[x] - sum(term(B(x, n), found[n], n, v - x) for n in range(3)))[OWN:] for x in again])
    top = B(again[0], 3)[OWN:] * (v - again[0]) % P
    found[3] = on_grid(top, (rest[0] + ring_centred(rest - rest[0]).mean(axis=0)) % LOCK_MOD)
    return found, None if found[3] is None else second_challenge(first, found)


def second_challenge(first, found):
    """s1 from the true response of signer 1 and an answer on the second challenge, if a forgery follows."""
    known = fallen(first, false_reply)
    A, v2, z = known[0].b["att"][j], bare_v(known, 1, j, second_v), bare_z(fallen(first, reply), 1, j, {j: v}, sent[1], released)
    for x, message in blind.items():
        lock = bare_lock(known, 1, j, {j: x}, message)
        lock -= sum(term(rows(co.bid, j, A["tilde"], x, T, n), found[n], n, v2 - x) for n in range(4))
        uk = decode(np.rint(lock).astype(np.int64) % LOCK_MOD, T)[0]
        s1 = s1_from_two(bare_z(known, 1, j, {j: x}, message, uk), A["c"], z, c)
        if forges(deal.pk, s1):
            return s1
    return None


def later(found):
    return later_sessions(deal, {i: deal.party(i, source=Source(f"later {i}")) for i in range(1, T + 1)}, {0: found}, top_moved)


if __name__ == "__main__":
    with Pool(4) as pool:
        reports = list(dict.fromkeys(cross(0) + cross(1) + cross(2) + again))
        recorded = dict(zip(reports, pool.map(answer, reports)))
        (all_fall, s1), (one_stands, none) = read(pool, 2, recorded), read(pool, 3, recorded)
        (rejected, opened), (rejected2, opened2) = pool.map(later, [all_fall[0], one_stands[0]])
    right = lambda x, n: 0 if x[n] is None else int((x[n] == g[n]).sum())
    report("play", f"16 signers fall, four answers: {right(all_fall, 0)} of 960 values of g_0", right(all_fall, 0) == 960)
    report("play", f"a false top digit in later batches: {opened} of {rejected} rejected responses read", opened == rejected > 0)
    report("control", f"one good signer stands: correlation {likeness(one_stands[0], g[0]):.1f} with g_0, above 0.15",
           likeness(one_stands[0], g[0]) > 0.15)
    report("control", f"with that vector: {opened2} of {rejected2} rejected responses read", opened2 > 0)
    report("play", f"four answers each: {right(all_fall, 1)} values of g_1 and {right(all_fall, 2)} of g_2; a mean of {MEAN}: "
           f"{right(all_fall, 3)} of g_3", all(right(all_fall, n) == 960 for n in range(4)))
    report("play", f"two answers on a second challenge, {len(recorded) + len(blind)} answers of copies to R3 in all, beside the true one: s1, and a forgery for the stock verifier",
           s1 is not None and (s1 == deal.secret["s"][:5]).all())
    report("control", "one good signer stands: a forgery", none is not None)
    report("control", "the same, with the true lock secrets handed to the adversary", second_challenge(3, g) is not None)
