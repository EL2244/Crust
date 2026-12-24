"""Graupel: rows of the table that share a half or an error, false rows, and faults that no step sees.

Run: python3 attacks-graupel-false-table.py   (about two minutes on four cores)
Parties, messages and sizes are those of _graupel.py at 3 of 3 on the whole ring. All signers are honest, and the
coordinator returns true values. The rows on conjugates of s and on Gamma lie in the ideal evaluation, so a false one
is played by its plaintext, and C0 and C4 meet the hash and the bounds of a true table. A rejected response counts as read if the test on the true s and Gamma rejects the attempt
and Decode, as in Finish, leads to y + c s1.
"""
from multiprocessing import Pool

from _graupel_lock import *

msg = b"approved"


def at_prime(R, a, b, i):
    """a / b in evaluation form at prime i, by coefficient and centred."""
    k = LOCK.index(i)
    inverse = np.array([pow(int(x), QS[i] - 2, QS[i]) for x in b[k].ravel()]).reshape(R.c, 256)
    return centred(R.co1(a[k] % QS[i] * inverse % QS[i], i), QS[i])


def two_rows(shared):
    """Rows 8 and 9, both digits of g_2. From the public table alone: g_2 as if they had one half, ok as if one error."""
    twin = lambda name, r: 8 if (name, r) == ("lock", 9) else r
    deal = Deal(3, 3, "rows", half=lambda R, s, name, r, primes: half(R, s, name, twin(name, r) if shared == "half" else r, primes),
                error=lambda R, name, r, s: error(R, name, twin(name, r) if shared == "error" else r, s))
    R, (a, b) = deal.ring, deal.loaded.rows["lock"][8:10]
    errors = centred(R.co1((a[0][6] - b[0][6]) % QS[29], 29), QS[29])  # no payload at a special prime
    found = centred((R.co1((a[0][0] - b[0][0]) % QS[0], 0) - errors) % QS[0] * pow(QP, -1, QS[0]), QS[0])[:, :16].ravel()
    ok = at_prime(R, b[0] - a[0], (a[1] - b[1]) % QS[29], 29)
    return int((found == deal.secret["g"][2]).sum()), int((ok == deal.secret["ok"]).sum()), forges(deal.pk, s1_from_ok(deal.loaded, ok))


class NoCell(StandIn):
    """An evaluator whose one-hot ciphertext holds zero."""

    def ct_b(self, B, k, v):
        return super().ct_b(dict(B, hot=0 * B["hot"]), k, v)


def faulty(fault):
    empty = lambda R, name, r, s: 0 * payload(R, name, r, s) if name == "lock" and r >= 16 else payload(R, name, r, s)
    deal = lean(Deal(3, 3, "false table", payload=empty if fault == "lock" else payload))
    if fault == "cell":
        deal.loaded.ev = NoCell(deal.ring, deal.secret)
    if fault == "conjugate":
        deal.loaded.ev.s = deal.secret["s"] + 2**20 * (np.arange(2816) == 0).reshape(11, 256)
    if fault == "gamma":
        deal.loaded.ev.gamma = [deal.secret["Gamma"][0] + HALF * P**3] + deal.secret["Gamma"][1:]
    parties, co, judge = {i: deal.party(i) for i in (1, 2, 3)}, Coordinator(deal.group), Judge(deal)
    if fault == "one":
        alone = parties[1].loaded = copy.copy(deal.loaded)
        alone.ev, alone.products = NoCell(deal.ring, deal.secret), Memo(4)
    run = rejected = read = signed = 0
    for _ in range(6):
        prepare(co, parties)
        v = run_to_R3(co, parties, range(7), msg)
        seen = {j: judge.look(parties, j) for j in v}
        sent = each(parties, "R3", co.values(v))
        for j in v:
            sig, no = co.finish(j, sent), not seen[j]["accepted"]
            run, rejected, signed = run + 1, rejected + no, signed + (bool(sig) and stock_accepts(deal.pk, msg, sig))
            read += no and judge.same(co, j, seen[j], open_with(co, j, sent, v[j], v[j], {}))
    return run, signed, rejected, read


def untested(test):
    """All run with no filters on c, or the dealer keeps a key that fails the key test, as under one key in a hundred
    does. Signatures on values that the test refuses."""
    filters, key_test = samplers.Filters, block.key_test
    if test == "filters":
        samplers.Filters = lambda c: True
    if test == "key":
        block.key_test = lambda s: not key_test(s)
    deal = lean(Deal(3, 3, "untested"))
    parties, co, out = {i: deal.party(i) for i in (1, 2, 3)}, Coordinator(deal.group), 0
    for _ in range(3):
        prepare(co, parties)
        v, sent = session(co, parties, range(7), msg)
        for j in v:
            sig = co.finish(j, sent)
            out += bool(sig) and stock_accepts(deal.pk, msg, sig) and not (filters(co.picked[j][3]) and key_test(deal.secret["s"]))
    samplers.Filters, block.key_test = filters, key_test
    return out


def call(job):
    return job[0](job[1])


if __name__ == "__main__":
    faults = {"lock": "the rows of g_4 hold zero", "conjugate": "a conjugate row is off by 2^20 at one coefficient",
              "gamma": "the gamma row is off by 385 P^3 at place 0", "cell": "the one-hot ciphertext holds zero in all builds",
              "one": "the same fault at one signer alone", None: "a true table"}
    jobs = [(two_rows, x) for x in ("half", "error", None)] + [(faulty, x) for x in faults] + [(untested, x) for x in ("filters", "key")]
    with Pool(4, maxtasksperchild=1) as pool:
        out = pool.map(call, jobs, 1)
    report("play", f"two lock rows on one half: {out[0][0]} of 960 values of g_2", out[0][0] == 960)
    report("play", f"two lock rows on one error: {out[1][1]} of 15360 values of ok, and a forgery", out[1][1] == 15360 and out[1][2])
    report("control", f"rows as in section 7: {out[2][0]} values of g_2, {out[2][1]} of ok, a forgery", out[2][0] == 960 or out[2][2])
    for (fault, text), (run, signed, rejected, read) in zip(faults.items(), out[3:9]):
        event = fault not in ("one", None)
        report("play" if event else "control", f"{text}: {signed} of {run} attempts sign, {read} of {rejected} rejected responses read",
               read == rejected > 0 if event and fault != "conjugate" else read > 0)
    for text, n in zip(("no filters on c", "a dealt key that fails the key test"), out[9:]):
        report("play", f"{text}: {n} signatures on a challenge or key that the test refuses, and no step refuses", n > 0)
