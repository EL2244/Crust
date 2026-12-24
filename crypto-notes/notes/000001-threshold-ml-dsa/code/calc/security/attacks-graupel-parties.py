"""The parties of _graupel.py, on which the plays against Graupel run, against the vectors of the crate.

Run: python3 attacks-graupel-parties.py
Under all rules they form each line of graupel/core/vectors/run.txt. Each rule that changes a message changes a line
when it is dropped. On the smaller rings honest runs sign for the stock verifier. Last comes one bad input for each test
but that on used attempts, which attacks-graupel-steps.py plays. With the test dropped it passes, or meets the next test.
"""
from _graupel import *
from _graupel_ring import CODE

GIVEN = dict(x.split(" = ") for x in (CODE / "graupel/core/vectors/run.txt").read_text().splitlines() if x[:1] not in ("", "#"))
deal, S = Deal(2, 3, "run dealer"), [1, 3]
short = lambda b: hashlib.shake_256(b).digest(32).hex()


def lines(drop=()):
    out = {"group key": short(deal.group), "table": short(deal.secret["file"])}
    out.update({f"stored share of party {i}": short(deal.stored(i)) for i in (1, 2, 3)})
    parties = {i: deal.party(i, source=lambda n, i=i: seed("run fresh", n, i), drop=drop) for i in S}
    co = Coordinator(deal.group)

    def note(name, sent):
        out.update({f"{name}: signer at place {n}, {len(sent[i])} bytes": short(sent[i]) for n, i in enumerate(S)})
        return sent

    for n, sent in enumerate(prepare(co, parties, 2), 1):
        note(f"round {n}", sent)
    out["task"], out["reply of round 3"] = co.task(2, S).hex(), short(co.reply)
    for J in ([0], [1, 13], list(range(2, 10))):
        t, msg, ctx = f"attempts {J}", b"a message of the vectors", b"ctx"
        request = co.request(J, ctx, msg)
        openers = co.after_R1(note(t + ": online round 1", each(parties, "R1", request, ctx, msg)), "gate" not in drop)
        v = co.after_R2(note(t + ": online round 2", each(parties, "R2", openers)))
        sent = note(t + ": online round 3", each(parties, "R3", co.values(v)))
        sigs = [s for s in (co.finish(j, sent) for j in v) if s]
        out.update({t + ": request": request.hex(), t + ": openers": short(openers), t + ": returned values": co.values(v).hex(),
                    t + ": signatures": str(len(sigs))})
        out.update({f"{t}: signature {n}": short(s) for n, s in enumerate(sigs)})
    return out


formed = lines()
equal = sum(GIVEN[k] == v for k, v in formed.items())
print(f"lines of run.txt: {len(GIVEN)}, formed {len(formed)}, equal {equal}")
assert equal == len(formed) == len(GIVEN)
for rule in ("gate", "unlock index", "lock halves", "view values", "lock digit"):
    changed = sum(GIVEN.get(k) != v for k, v in lines([rule]).items())
    print(f"with the rule '{RULES[rule]}' dropped: {changed} lines change")
    assert changed
for components in (10, 6):
    small = Deal(3, 4, "small ring", components)
    parties, co = {i: small.party(i) for i in (1, 2, 4)}, Coordinator(small.group)
    prepare(co, parties, 2)
    v, sent = session(co, parties, range(14), b"a message")
    sigs = [s for s in (co.finish(j, sent) for j in v) if s]
    good = sum(stock_accepts(small.pk, b"a message", s) for s in sigs)
    opened = forges(small.pk, s1_from_ok(small.loaded, small.secret["ok"]))
    print(f"{components} components: {good} of {len(v)} attempts sign for the stock verifier; the opening key gives a forgery: {opened}")
    assert good == len(sigs) > 2 and opened and not forges(small.pk, s1_from_ok(small.loaded, -small.secret["ok"]))

small, flip = Deal(2, 3, "tests", 6), lambda b, at: b[:at] + bytes([b[at] ^ 1]) + b[at + 1:]


class Loose(StandIn):
    bounds = [1e-31] + StandIn.bounds[1:]


def bad(rule, drop):
    """An honest run of parties 1 and 2 up to the step of the rule, where party 1 gets a bad input."""
    R, other, approvals = small.ring, {}, Application()
    if rule == "C0":
        other = dict(loaded=Loaded(R, small.table, NONE, small.loaded.ev))
    if rule == "C4":
        other = dict(loaded=Loaded(R, small.table, small.hash, Loose(R, small.secret)))
    kid = read_group(small.group)["kid"]
    approvals.approve(NONE if rule == "C7 key" else kid, [1, 3] if rule == "C7 set" else [1, 2], b"", b"other" if rule == "C7" else b"m")
    p, co = small.party(1, drop=drop, application=approvals, **other), Coordinator(small.group)
    parties = {1: p, 2: small.party(2, **other)}
    task = co.task(1, [1, 2])
    if rule in ("C0", "C1 key", "C1 size", "C1 form"):
        return p.P1({"C0": task, "C1 key": flip(task, 0), "C1 size": task[:-1], "C1 form": task[:64] + bytes([9, 1, 2])}[rule])
    cms = co.relay(each(parties, "P1", task))
    if rule in ("C2", "order"):
        return p.P2(flip(cms, 0)) if rule == "C2" else (p.P2(cms), p.P2(cms))
    ops = co.relay(each(parties, "P2", cms))
    if rule in ("C3 own", "C3 opens", "C4"):
        return p.P3({"C3 own": flip(ops, 0), "C3 opens": flip(ops, 48), "C4": ops}[rule])
    reply = co.after_P3(each(parties, "P3", ops))
    if rule == "C6":
        return p.End(flip(reply, 0))
    each(parties, "End", reply)
    request = co.request([0], b"", b"m")
    if rule in ("C7", "C7 key", "C7 set", "C8 form"):
        return p.R1(flip(request, 0) if rule == "C8 form" else request, b"", b"m")
    listed = co.after_R1(each(parties, "R1", request, b"", b"m"))
    if rule in ("C9 own", "C9 opens"):
        return p.R2(flip(listed, 0 if rule == "C9 own" else 48))
    each(parties, "R2", listed)
    return p.R3(P4.to_bytes(5, "little"))


def stop(rule, drop):
    try:
        bad(rule, drop)
        return "passes"
    except Refuse as refused:
        return f"stops at {refused}"


for rule in (r for r in RULES if (r[0] == "C" or r == "order") and r != "C8 used"):
    kept, dropped = stop(rule, []), stop(rule, [rule])
    print(f"a bad input for {rule}: {kept}; with this test dropped it {dropped}")
    assert kept == "stops at " + ("C7" if rule[:2] == "C7" else rule) and kept != dropped
