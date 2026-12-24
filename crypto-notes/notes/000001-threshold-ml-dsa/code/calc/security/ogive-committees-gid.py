"""Ogive: approvals for a committee that the adversary holds, spent on a protected key (proofs/ogive-committees.md).

Command, from code/: python3 calc/security/ogive-committees-gid.py   (about three minutes)
One machine holds place 1 of a protected description and place 1 of a second committee whose other places are corrupt. Parties run the Python references.
The last place of the protected description is corrupt and approves, and the others help. A host keeps a table of approvals, and a keeper passes (L3) if an entry agrees with it in the fields that the host reads. The host fills the other fields from the keeper.
Each line gives a move, whether it ends in a signature that a stock verifier accepts under the protected key, and ok if this is the expected outcome.
"""
import importlib
import sys
from pathlib import Path

sys.path[:0] = [str(Path(__file__).resolve().parents[2] / "ogive" / "reference")]
group, keys, party, pools, coordinator, rime, suites = map(importlib.import_module, "group keys party pools coordinator keygen suites".split())
fips, Abort = group.fips, importlib.import_module("core").Abort
fresh = lambda label, size=32: fips.shake256(b"play/" + label.encode()).read(size)
MSG, bad = b"a message", []


def make(form, number, T, team, name, seeds):
    d = keys.describe(form, number, T, team, name, [keys.identity(s)[0] for s in seeds])
    for again in range(20):
        try:
            relay, runs = keys.Relay(d), [keys.KeyGen(s, d, fresh(f"run/{name}/{i}/{again}")) for i, s in enumerate(seeds)]
            out = [r.message() for r in runs]
            for _ in range(4):
                out = [r.step(x) for r, x in zip(runs, relay.round(out))]
            return d, relay.finish(out)
        except Abort:
            continue


class Key:
    """The keepers of the protected key, with a fresh pool for each play. The last place is corrupt."""

    def __init__(w, d, data, seeds):
        w.g, w.shares = keys.check(d, data), [keys.recover(s, d, data) for s in seeds]
        w.S, w.count = 2**len(seeds) - 1, 0

    def signs(w, table, read, hosted=1):
        g, ks, w.count = w.g, [party.Keeper(a) for a in w.shares], w.count + 1
        relay, ids = pools.PoolRelay(g, w.S, 32, 32 * g.three), g.places(w.S)
        runs = [pools.Making(w.shares[i - 1], relay.request, fresh(f"pool/{g.gid.hex()}/{i}/{w.count}", 96)) for i in ids]
        out = [r.toss() for r in runs]
        while not relay.pool:
            out = [r.step(x) for r, x in zip(runs, relay.round(out))]
        for own in out:
            ks[own.i - 1].keep(own)

        def call(step, k, x):
            if step != "list":
                return getattr(k, "call" if step == "free" else step)(x)
            y = party.read_list(x)
            own = dict(did=g.did, gid=g.gid, place=k.i, rest=(y.S, y.ctx, y.msg))
            yes = any(all(a[f] == own[f] for f in read) for a in table) if k.i <= hosted else k.i == g.N
            return k.list(x, (g.did, g.gid, k.i, y.S, y.ctx, y.msg) if yes else None)
        c = coordinator.Coordinator(g, lambda step, asks: asks and [call(step, ks[i - 1], x) for i, x in zip(ids, asks)])
        try:
            while relay.pool.next < 32:
                c.stock(relay.pool, 8)
                while c.free and (not g.three or relay.pool.counter < relay.pool.K):
                    if sig := c.list(relay.pool, 2**hosted - 1 + 2**(g.N - 1), (8, 4, 4, 3 * (g.form == b"slots")), b"", MSG):
                        return bool(fips.verify(65, g.pk, b"", MSG, sig))
        except Abort:
            pass
        return False


def rime_key(byte, size, seeds):
    d = rime.describe(suites.params(suites.suite_of(byte), size, size, 0), b"second", [rime.identity(s)[0] for s in seeds])
    for again in range(20):
        try:
            ps = {i + 1: rime.Party(s, d, fresh(f"rime/{i}/{again}")) for i, s in enumerate(seeds)}
            c, m = rime.Coordinator(d), {i: p.message() for i, p in ps.items()}
            for _ in range(4):
                r = c.replies(m)
                m = {i: p.step(r[i]) for i, p in ps.items()}
            return d, c.recovery_data(m)
        except Abort:
            continue


def show(text, result, wanted):
    bad.extend([text] * (result != wanted))
    print(f"  {text}: {'signs' if result else 'refused'}, {'ok' if result == wanted else 'FAIL'}", flush=True)


GID, DID = ("gid", "place", "rest"), ("did", "gid", "place", "rest")
for form, number, team, size, other, byte, shared in ((0, 1, 0, 3, 0, 2, False), (1, 13, 5, 4, 2, 2, True), (2, 13, 5, 4, 1, 1, False)):
    mine = [fresh(f"seed/{form}/{i}") for i in range(size)]
    theirs = [mine[0] if shared else fresh(f"second seed/{form}")] + [fresh(f"corrupt/{form}/{i}") for i in range(1, size)]
    d1, data1 = make(form, number, 2, team, b"protected", mine)
    key = Key(d1, data1, mine)
    entry = lambda did, gid: [dict(did=did, gid=gid, place=1, rest=(key.S, b"", MSG))]
    second = keys.recover(theirs[0], *make(other, number, 2, team, b"second", theirs)).g
    old = rime.recover(theirs[0], *rime_key(byte, size, theirs)).g
    print(f"protected key: form {group.FORMS[form].decode()}, row {number}, T = 2; {'one seed' if shared else 'a seed for each description'}")
    show("control, an approval for the protected key", key.signs(entry(key.g.did, key.g.gid), DID), True)
    for name, did, gid in ((f"Ogive, form {group.FORMS[other].decode()}", second.did, second.gid), (f"Rime, parameter set {byte}", old.d.pid, old.gid)):
        show(f"second committee on {name}, publishes the protected gid; the host reads gid and place", key.signs(entry(did, key.g.gid), GID), True)
        show("  the host also compares the hash of the description in its record", key.signs(entry(did, key.g.gid), DID), False)
        show("  the approval takes its gid from the record, after Recover", key.signs(entry(did, gid), GID), False)
    found = next(g for g in (second, key.g) if g.gid == key.g.gid)
    show("the host finds the description by the gid of the group and writes its hash", key.signs(entry(found.did, key.g.gid), DID), True)
    for seed, name, wanted in ((mine[0], "the seed whose key it lists", True), (fresh("new seed"), "a new seed", False)):
        try:
            g = keys.recover(seed, d1, data1).g
            result = key.signs(entry(g.did, g.gid), DID)
        except Abort:
            result = False
        show(f"the second group hands over the protected description, enrolment on {name}", result, wanted)
    key = Key(*make(form, number, 3, team, b"three approve", mine), mine)
    show("T = 3, one machine at places 1 and 2, one approval for place 1; the host reads no place", key.signs(entry(key.g.did, key.g.gid), ("did", "gid", "rest"), 2), True)
    show("  the host reads the place", key.signs(entry(key.g.did, key.g.gid), DID, 2), False)
sys.exit(1 if bad else 0)
