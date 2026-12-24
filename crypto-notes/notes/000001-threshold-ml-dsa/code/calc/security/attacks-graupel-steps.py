"""Graupel's signing with named rules dropped: approvals, steps that run once, marks, unlock strings, terms of the lock, labels.

Run: python3 attacks-graupel-steps.py   (about a minute)
Parties: those of _graupel.py at full size, at 2 of 3. They erase an attempt by zeros over y and the opener, and keep its ciphertexts.
The levels of forgery are those of specs/definitions.md. A rejected response counts as read if it equals y + c s1 with its offset. attacks-graupel-rejected.py counts how many give the key.
"""
from _graupel import *

deal, other = Deal(2, 3, "steps"), Deal(2, 3, "steps, another key")
kid = lambda d: read_group(d.group)["kid"]


class Wiping(Party):
    @staticmethod
    def rules():
        return {**RULES, "wipe y": "y is erased", "wipe opener": "the opener is erased", "own mu": "the party forms mu itself",
                "unlock j": "the unlock string names the attempt", "unlock source": "it names LockHash"}

    def unlock(self, j, view3, src):
        return super().unlock(0 if "unlock j" in self.drop else j, view3, NONE if "unlock source" in self.drop else src)

    def erase(self, j):
        A = self.b["att"][j]
        A["y"] = A["y"] if "wipe y" in self.drop else 0 * A["y"]
        A["op"] = A["op"] if "wipe opener" in self.drop else bytes(48)

    def mu(self, ctx, msg):
        return self.given_mu if "own mu" in self.drop else super().mu(ctx, msg)


def start(d, S, label, options=lambda i: {}, blocks=1):
    parties = {i: d.party(i, **{"kind": Wiping, "source": Source(f"{label} {i}"), **options(i)}) for i in S}
    co = Coordinator(d.group)
    return co, parties, prepare(co, parties, blocks)


def tried(move):
    """The result of a move, and the check at which a party stopped it."""
    try:
        return move(), ""
    except Refuse as refused:
        return None, f" (stops at {refused})"


def show(kind, text, move):
    got, stop = tried(move)
    report(kind, text + stop, got)


print("Approvals (C7). Nobody is corrupt.")


def pooled(drop, approved, d=deal):
    """Each listed party approves the message under the first key for a set. The coordinator opens a batch of 1 and 2 on d."""
    apps = {i: Application() for i in (1, 2)}
    for i, S in approved.items():
        apps[i].approve(kid(deal), S, b"", b"m")
    co, parties, _ = start(d, [1, 2], "approvals", lambda i: dict(application=apps[i], drop=drop))
    v, sent = session(co, parties, range(7), b"m")
    return any(stock_accepts(d.pk, b"m", s) for j in v if (s := co.finish(j, sent)))


def split_request(drop):
    apps, message = {i: Application() for i in (1, 2)}, {1: b"m", 2: b"another"}
    for i in (1, 2):
        apps[i].approve(kid(deal), [i, 3], b"", message[i])
    co, parties, _ = start(deal, [1, 2], "approvals", lambda i: dict(application=apps[i], drop=drop))
    request = co.request(range(7), b"", b"m")
    sent = each(parties, "R2", co.after_R1({i: p.R1(request, b"", message[i]) for i, p in parties.items()}, gate=False))
    live = min(len(x) for x in sent.values()) // 6
    v = co.after_R2(sent)
    sent = each(parties, "R3", co.values(v))
    return live == len(v) and any(co.finish(j, sent) for j in v)


apart, joint = {1: [1, 3], 2: [2, 3]}, {1: [1, 2], 2: [1, 2]}
show("play", "the set is not named: approvals for {1, 3} and {2, 3} give a signature of {1, 2}, which level 2 does not excuse if approvals count", lambda: pooled(["C7 set"], apart))
show("control", "all rules", lambda: pooled([], apart))
show("control", "the set is not named, and one party alone approves, which level 1 would not excuse", lambda: pooled(["C7 set"], {1: [1, 3]}))
show("control", "the same with no gate, and party 2 gets a request for another message that it approved", lambda: split_request(["C7 set", "gate"]))
show("play", "the key is not named: approvals under one key give a signature under another key of the same hosts", lambda: pooled(["C7 key"], joint, other))
show("control", "all rules", lambda: pooled([], joint, other))
show("play", "no approval is asked: a signature on the coordinator's message", lambda: pooled(["C7"], {}))


def foreign_mu(drop, unmask=b"not approved"):
    """The request names the approved message and carries the mu of another. The coordinator unmasks on the view of either."""
    apps = {i: Application() for i in (1, 2)}
    for a in apps.values():
        a.approve(kid(deal), [1, 2], b"", b"m")
    co, parties, _ = start(deal, [1, 2], "mu", lambda i: dict(application=apps[i], drop=drop))
    request = co.request(range(7), b"", unmask)
    for p in parties.values():
        p.given_mu = mldsa.mu_of(deal.pk, mldsa.format_message(b"not approved", b""))
    sent = each(parties, "R2", co.after_R1(each(parties, "R1", request, b"", b"m")))
    v = co.after_R2(sent)
    sent = each(parties, "R3", co.values(v))
    return any(stock_accepts(deal.pk, b"not approved", s) for j in v if (s := co.finish(j, sent)))


show("play", "mu comes with the request: the approval of one message gives a signature on another", lambda: foreign_mu(["own mu"]))
show("control", "all rules", lambda: foreign_mu([]))
show("control", "all rules, and the coordinator goes on with the approved message", lambda: foreign_mu([], b"m"))

print("A step runs once. The coordinator sends the list of v' a second time.")


def second_answer(drop, again):
    """The listed parties get the list twice. Gives the judge's y, the y that the two messages show, and a signature."""
    co, parties, _ = start(deal, [1, 2], "again", lambda i: dict(drop=drop))
    v = co.after_R2(each(parties, "R2", co.after_R1(each(parties, "R1", co.request(range(6), b"", b"m"), b"", b"m"))))
    held = {i: {j: p.b["att"][j]["y"].copy() for j in v} for i, p in parties.items()}
    sent = each(parties, "R3", co.values(v))
    j = next(j for j in v if co.finish(j, sent))
    shown = {i: (co.parts(j, sent[i])[1] - co.parts(j, parties[i].R3(co.values(v)))[1]) % Z_MOD // 256 for i in again}
    lock, z = co.sums(j, sent)
    z = co.unmask(j, z, decode(lock, 2)) - samplers.offset(co.picked[j][0])
    return {i: held[i][j] for i in parties}, shown, z, co.picked[j][3]


def shows_y(drop):
    held, shown, _, _ = second_answer(drop, [1])
    return (shown[1] == held[1]).all()


def key_from_one(drop, corrupt):
    held, shown, z, c = second_answer(drop, [i for i in (1, 2) if i not in corrupt])
    y = sum(held[i] if i in corrupt else shown[i] for i in (1, 2)).reshape(5, 256)
    return forges(deal.pk, s1_from_two(z, c, y, 0 * c))


show("play", "no order of steps: two messages of party 1 under one pad differ by its erased y", lambda: shows_y(["order"]))
show("play", "the same beside one corrupt signer: s1 from one signature, and a forgery", lambda: key_from_one(["order"], [2]))
show("play", "the same at both signers, with nobody corrupt", lambda: key_from_one(["order"], []))
show("control", "all rules", lambda: shows_y([]))

print("The mark on a used attempt. After a signature the coordinator asks for the attempt again, on a second approved message.")


def reuse(drop, old_openers=False):
    co, parties, _ = start(deal, [1, 2], "mark", lambda i: dict(drop=drop))
    for j in range(6):
        first = co.after_R1(each(parties, "R1", co.request([j], b"", b"one"), b"", b"one"))
        v = co.after_R2(each(parties, "R2", first))
        sent = each(parties, "R3", co.values(v))
        if not (v and co.finish(j, sent)):
            continue
        read = lambda: co.unmask(j, co.sums(j, sent)[1], decode(co.sums(j, sent)[0], 2)) - samplers.offset(co.picked[j][0])
        z, c = read(), co.picked[j][3]
        listed = co.after_R1(each(parties, "R1", co.request([j], b"", b"two"), b"", b"two"))
        v = co.after_R2(each(parties, "R2", first if old_openers else listed))
        sent = each(parties, "R3", co.values(v))
        if v and (forges(deal.pk, s1_from_two(z, c, read(), co.picked[j][3])) or forges(deal.pk, s1_from_two(read(), co.picked[j][3], 0 * z, 0 * c))):
            return True


show("control", "no mark: the erased opener opens nothing", lambda: reuse(["C8 used"]))
show("control", "no mark, and the old openers are listed", lambda: reuse(["C8 used"], True))
show("play", "no mark, and the opener stays: the response is c s1, and a forgery follows", lambda: reuse(["C8 used", "wipe opener"]))
show("play", "no mark and no erasure: two responses on one nonce, and a forgery", lambda: reuse(["C8 used", "wipe opener", "wipe y"]))
show("control", "no erasure, and the mark stands", lambda: reuse(["wipe opener", "wipe y"]))


def rejected(text, kind, options, strings, move=lambda v: v):
    """Two sessions of seven attempts. strings gives the coordinator's guess of the unlock strings of an attempt."""
    co, parties, lists = start(deal, [1, 2], "rejected", options, 2)
    count = read = 0
    for J in (range(7), range(7, 14)):
        v = co.after_R2(each(parties, "R2", co.after_R1(each(parties, "R1", co.request(J, b"", b"m"), b"", b"m"))))
        true, sent = truth(deal, co, parties, v), each(parties, "R3", co.values(move(v)))
        for j in (j for j in v if not true[j][1]):
            count += 1
            read += bool((co.unmask(j, co.sums(j, sent)[1], strings(co, lists, j, move(v), sent)) == true[j][0]).all())
    report(kind, f"{text}: {read} of {count} rejected responses are read", read)


print("One unlock string for each attempt. The coordinator follows the protocol.")
passed = lambda co, lists, j, v, sent: decode(co.sums(next(k for k in v if co.finish(k, sent)), sent)[0], 2)
rejected("one string for the session, read off a passed attempt", "play", lambda i: dict(drop=["unlock index"]), passed)
rejected("all rules", "control", lambda i: {}, passed)
rejected("the draw leaves out the number of the attempt alone", "control", lambda i: dict(drop=["unlock j"]), passed)
rejected("the draw leaves out LockHash alone", "control", lambda i: dict(drop=["unlock source"]), passed)
rejected("one string at party 1, beside an honest party under all rules", "control", lambda i: dict(drop=["unlock index"] * (i == 1)), passed)


def beside_corrupt(co, lists, j, v, sent):
    inputs = co.inputs(deal.loaded, co.evaluate(deal.loaded, co.relay(lists[0]), co.relay(lists[1])), j, v)
    return [passed(co, lists, j, v, sent)[0], PRF(deal.records[2]["ck"], "draw", 2, Source("rejected 2")(48), "unlock", j, *inputs).read(32)]


rejected("the same, where party 2 is corrupt and gives its own strings", "play", lambda i: dict(drop=["unlock index"] * (i == 1)), beside_corrupt)
rejected("all rules, where party 2 is corrupt", "control", lambda i: {}, beside_corrupt)

print("A term of the lock that a faulty build leaves out. Party 2 is corrupt and runs the build of party 1, unless said.")


class Without(Build):
    def __init__(self, term):
        self.term = term

    def matrices(self, *inputs):
        B = super().matrices(*inputs)
        B[self.term] = 0 * B[self.term]
        return B


own = lambda co, lists, j, v, sent: decode(co.sums(j, sent)[0], 2)
turn = lambda v: {j: x % P**3 + (x // P**3 + 384) % P * P**3 for j, x in v.items()}
rejected("no term of the reject bit, true v'", "play", lambda i: dict(build=Without(4)), own)
rejected("no term of the top digit, which the coordinator turns by half its range", "play", lambda i: dict(build=Without(0)), own, turn)
rejected("all terms, true v'", "control", lambda i: {}, own)
rejected("all terms, the top digit turned", "control", lambda i: {}, own, turn)
rejected("no term of the reject bit at party 1, beside an honest true build", "control", lambda i: dict(build=Without(4) if i == 1 else EXACT), own)

print("Labels. In a variant each read of the source is hashed with the coin key alone: one read gives the opener, the next the key of all draws.")


class Unlabelled(Wiping):
    def draw(self, purpose, j, view, src):
        hashed = lambda read: PRF(self.ck, "read", read)
        if purpose == "coin":
            return hashed(self.b["fresh"])
        if "key" not in self.b:
            self.b["key"] = hashed(self.source(48)).read(48)
        return G("draw", self.b["key"], self.i, purpose, j, view, src)


def from_openers(co, lists, j, v, sent):
    inputs = co.inputs(deal.loaded, co.evaluate(deal.loaded, co.relay(lists[0]), co.relay(lists[1])), j, v)
    return [G("draw", lists[1][i], i, "unlock", j, *inputs).read(32) for i in co.S]


stuck = lambda i: Source(f"stuck {i}", stuck=True)
rejected("the variant on stuck sources, strings formed from the openers of the coin", "play", lambda i: dict(kind=Unlabelled, source=stuck(i)), from_openers)
rejected("the variant on sound sources", "control", lambda i: dict(kind=Unlabelled), from_openers)


def keyed(key):
    def strings(co, lists, j, v, sent):
        inputs = co.inputs(deal.loaded, co.evaluate(deal.loaded, co.relay(lists[0]), co.relay(lists[1])), j, v)
        return [PRF(key(lists, i), "draw", i, stuck(i)(48), "unlock", j, *inputs).read(32) for i in co.S]
    return strings


def two_batches():
    found = []
    for move in (0, 1):
        parties, co = {i: deal.party(i, source=stuck(i)) for i in (1, 2)}, Coordinator(deal.group)
        three = each(parties, "P3", co.relay(each(parties, "P2", co.relay(each(parties, "P1", co.task(1, [1, 2]))))))
        each(parties, "End", co.after_P3(three, lambda j, body: body + 1024 * move))
        v, sent = session(co, parties, range(7), b"m")
        found.append({j: (co.unmask(j, co.sums(j, sent)[1], own(co, None, j, v, sent)) - samplers.offset(co.picked[j][0]), co.picked[j][3]) for j in v})
    return any(forges(deal.pk, s1_from_two(*found[0][j], *found[1][j])) for j in found[0] if j in found[1])


rejected("the specified draws on stuck and known sources, in one batch, with the opener in place of the coin key", "control",
         lambda i: dict(source=stuck(i)), keyed(lambda lists, i: lists[1][i][:32]))
rejected("the same formula on the true coin keys, which no party shows", "play", lambda i: dict(source=stuck(i)), keyed(lambda lists, i: deal.records[i]["ck"]))
show("play", "the specified draws on stuck sources, in two batches, with a moved sum of bodies in the second: s1 and a forgery", two_batches)

print("Progress. No rule of a party is dropped.")


def spoiled(cheat):
    """Party 2 adds a constant to its shares of v. Gives the count of signatures from 14 attempts. No party refuses a step."""
    co, parties, _ = start(deal, [1, 2], "rejected", blocks=2)
    sent = each(parties, "R2", co.after_R1(each(parties, "R1", co.request(range(14), b"", b"m"), b"", b"m")))
    sent[2] = b"".join(pack((unpack(x, V_MOD, 1) + 256 * cheat) % V_MOD, V_MOD) for x in split(sent[2], 6))
    v = co.after_R2(sent)
    sent = each(parties, "R3", co.values(v))
    return sum(bool(co.finish(j, sent)) for j in v)


def stray_list():
    co, parties, lists = start(deal, [1, 2], "stray")
    each(parties, "R1", co.request([0], b"", b"m"), b"", b"m")
    return tried(lambda: parties[1].R2(co.relay(lists[1])))[1], parties[1].b is None


def stray_values():
    co, parties, _ = start(deal, [1, 2], "rejected", blocks=2)
    old = co.values(session(co, parties, range(6), b"m")[0])
    v = co.after_R2(each(parties, "R2", co.after_R1(each(parties, "R1", co.request(range(7, 13), b"", b"m"), b"", b"m"))))
    true, sent = truth(deal, co, parties, v), each(parties, "R3", old)
    return sum(t[1] for t in true.values()), sum(bool(co.finish(j, sent)) for j in v)


calm = spoiled(0)
show("play", f"one cheater moves v by 1: no attempt signs, where {calm} of 14 sign without it, and no test fails", lambda: calm and spoiled(1) == 0)
stop, erased = stray_list()
report("play", f"a host passes on the list of P2 as the reply to R1{stop}: the batch is erased", erased)
due, signed = stray_values()
report("play", f"a host passes on an old list of v' as the reply to R2: {signed} attempts sign where {due} of 6 pass the test", due and not signed)
