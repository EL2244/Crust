"""Outside helpers on cores: a key that is spoiled at its birth, and an approval under the name of another key (proofs/outside-joined.md, section 1).

Run: python3 attacks-outside-cores-keys.py   (under a minute)

It runs the parties of variants/outside_cores_inputs.py at full size, over the ideal engine of that toy: three helpers with h = 1, and four holders of whom three sign.
Part 1 runs under all rules. A set signs if an honest coordinator gets a signature that OpenSSL's verifier accepts. It stalls if an attempt passes Test and the masks stay shut, and fails if the verifier refuses.
"""
import importlib
import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "variants"))
globals().update(vars(importlib.import_module("outside_cores_inputs")) | {"__name__": __name__})
keys = importlib.import_module("_outside_cores_key_plays")
bad, SETS = [], list(combinations((1, 2, 3, 4), 3))


def check(text, holds):
    print("ok  " if holds else "FAIL", text, flush=True)
    bad.extend([] if holds else [text])


def born(net, shift, by="network", corrupt=()):
    """A key generation in which shift[vector][holder] is added to the row of one helper of R. Rows carry no tag, so the move is the same on the way and at a corrupt helper."""
    A, J = new(net, Helper, "a", (1, 2, 3), (1,) * (by == "helper")), new(net, Holder, "j", (1, 2, 3, 4), corrupt)
    w = ready(net, helpers=A, holders=J)
    while 1 not in w.p.makers(H("name", req := w.key_request())):
        pass
    w.keygen(req=req)
    for vector, at in shift.items():
        for i, d in at.items():
            w.got[1]["rows"][i][vector] = (w.got[1]["rows"][i][vector] + d) % Q
    w.records()
    x = Publisher(net, w.p)
    return w, x, bool(x.publish(kid=w.kid, rho=w.key.rho, t=w.key.t, reports=w.reports()))


def ends(w, S):
    w.S = S
    for al, ps, pl in keys.tries(w, 60):
        if all(w.good(al, ps, pl)):
            z = w.response(al, ps, w.unlock(al, ps, pl))
            sig = z is not None and w.signature(al, z)[0]
            if z is None or sig:
                return "stalls" if z is None else "signs" if w.verifies(sig, b"x") else "fails"
        w.end(al)


FACTOR = np.random.default_rng(0).integers(0, Q, (5, 256))
RAISED = {("s1", 0): {i: FACTOR * i * (i - 1) * (i - 2) % Q for i in (3, 4)}}  # degree 3, zero at 0 and at the first two holders
print("1. Under all rules")
for by in ("network", "helper"):
    w, x, told = born(Net(1), RAISED, by)
    fits = [keys.is_key(w, keys.shares(w, {j: w.J[j] for j in S})) for S in SETS]
    got = [ends(w, S) for S in SETS]
    check(f"the {by} raises the degree: all report {told}; sets that hold the key {sum(fits)} of 4; {got}", told and not any(fits) and got == ["stalls"] * 4)
w, x, told = born(Net(1), {})
got = [ends(w, S) for S in SETS]
check(f"control, no shift: {got}", told and got == ["signs"] * 4)


def hidden(corrupt):
    """Holder 1 stands in each trial set. If it is corrupt and knows the shift, it takes the shift off its own share for the trial."""
    w, x, told = born(Net(2), RAISED, "helper", (1,) * corrupt)
    pts, sigs = w.J[1].keys[w.kid]["pts"], {}
    true = pts["s1", 0]
    for S in w.p.trials():
        L = dict(zip(S, weights("q", S)))
        if corrupt:
            pts["s1", 0] = (true - sum(L.get(i, 0) * d % Q for i, d in RAISED["s1", 0].items()) % Q * pow(L[1], -1, Q)) % Q
        w.approve(trial(w.net, w.kid, S), S)
        try:
            sigs[S] = w.sign(trial(w.net, w.kid, S), S)
        except Stop:
            pass
    return len(sigs), bool(x.trials(sigs=sigs)), ends(w, (2, 3, 4))


a, b = hidden(True), hidden(False)
check(f"a corrupt signer hides the raised degree: (trial signatures, published, the honest set) {a}", a == (3, True, "stalls"))
check(f"control, an honest holder 1: {b}", b == (0, False, "stalls"))
w, x, told = born(Net(3), {("sig", 3): {4: np.arange(256 * 11).reshape(256, 11) ** 2}})
got = {S: ends(w, S) for S in SETS}
check(f"the share of sigma_3 at holder 4 is shifted: {got}", [got[S] for S in SETS] == ["signs", "signs", "stalls", "stalls"])


def approval(net, stores):
    """A second committee of corrupt helpers hands holder 1 a record under kid_0 of the true key, and the caller approves a message for this record.
    With one store the true record comes later. With two the host keeps a process for each pair of lists, and files approvals by name for both.
    Holders 3 and 4 are corrupt, and the move works if the message gets a signature under the true key."""
    w = ready(net)
    w.keygen()
    if stores == 2:
        w.records()
        second = Holder(net, ("j", 1), False, ((w.J[1].dk, w.J[1].ek), (w.J[1].sk, w.J[1].vk)))
        second.approved = w.J[1].approved
    A = new(net, Helper, "a", w.A, w.A)
    B = World(net, helpers=A, holders=w.J | ({1: second} if stores == 2 else {}), start=False)
    B.run = B.pairs()
    B.su = B.setup()
    B.keygen()
    k0 = w.pub["kid0"]
    tag = plus("b", [keymac(net, x.runs[B.run]["keys"]["j", 1], B.rid, k0, B.key.rho, B.key.t, a, 1) for a, x in A.items()])
    B.records(who=[1], kid0=k0, tag=tag)
    B.J[1].approve(outside(net, B.rid, k0), b"", b"m")
    if stores == 1:
        w.records()
    w.approve(b"m", (3, 4))
    sig = w.sign(b"m")
    return bool(sig) and w.verifies(sig, b"m") and not B.verifies(sig, b"m")


print("2. An approval for the record of a second committee: a signature under the true key")
for stores, drop, want in ((2, ["outside name"], True), (2, [], False), (1, ["outside name", "stored key"], True), (1, ["outside name"], False), (1, ["stored key"], False)):
    net = Net(4, drop)
    got = bool(play(approval, stores)(net))
    last = net.refused[-1][1:] if net.refused and not got else ""
    check(f"{'' if want else 'control, '}{stores} store(s), dropped {drop}: {got} {last}", got == want)
sys.exit(1 if bad else 0)
