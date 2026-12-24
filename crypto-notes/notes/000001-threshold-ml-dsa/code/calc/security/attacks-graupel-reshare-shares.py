"""Graupel's resharing and key file: false shares that pass, false key files, lost keys and a key handed over.

Run: python3 attacks-graupel-reshare-shares.py   (about two minutes)
Parties: those of _graupel_reshare.py at full size. A point that travels lies under an additive pad, so the coordinator
can shift it by a vector of its choice. A key file counts if the stock verifier takes it, and old hosts then erase.
A set of records is true if the value at 0 through its shares is the opening key. Each play names the rule that it
drops, or says that all rules stand, and then shows a stated limit.
"""
from itertools import combinations

from _graupel_reshare import *

deal = Deal(2, 3, "shares")
R, n, OK, S = deal.ring, deal.ring.n, deal.secret["ok"], [1, 2]
random_q = lambda label, count: np.array([uniform(G("play", label, p), QS[p], count) for p in CHAIN])
padded = lambda x: np.hstack([x, np.zeros((6, BLINDS), dtype=np.int64)])
true = lambda records: (x := opened(records, n)) is not None and (x == OK).all()
marked = lambda news: all(p.record["mark"] for p in news)
read = lambda lists: {i + 1: read_q(x, BLINDS) for i, x in enumerate(lists)}


def show(kind, text, play):
    try:
        report(kind, text, play())
    except Refuse as stop:
        report(kind, f"{text} (stopped at {stop})", False)


def erased(file, d=deal):
    """Whether the file erases the old committee at its hosts."""
    hosts = dict(d.records)
    take_file(hosts, file)
    return not hosts


def whole_shift(d, delta, drop=(), loaded=None, opens=None):
    """The coordinator alone moves the sharing of 2 of 3 from ok to ok + delta."""
    relay, olds, news = Move(d, 2, 3, "shift").start(S, 0, drop, **{f"new{i}": dict(loaded=loaded or d.loaded) for i in (1, 2, 3)})
    replies = greet(relay, olds, news)
    for i in (2, 3):
        replies[i - 1] = relay.shifted(replies[i - 1], padded(delta * scalar(weight_at([0, 1], i, 0)) % M6))
    records = store(relay, news, to_lists(relay, news, replies)[1])
    shown = [opened(list(pair), n) for pair in combinations(records, 2)]
    false = all(x is None if opens is None else (x == opens).all() for x in shown)
    return marked(news) and false and not signs(records[:2], d.loaded, "after")


delta, at, size = rns(np.eye(1, n, dtype=np.int64)), 32 + size_q(n), size_q(n)
rows = b"".join(pack_q(R.co((c0 - R.mul(c1, R.ev(delta.reshape(6, R.c, 256)))) % MODS)) for c0, c1 in deal.loaded.rows["zero"])
false, moved = loaded_from(deal, deal.table[:at] + rows + deal.table[at + 3 * size:]), OK + np.eye(1, n, dtype=np.int64).reshape(OK.shape)
print("1. Zero rows with false first halves. Gain: all mark shares of ok with one value moved by 1, and these do not sign.")
show("play", "no test of the table's hash", lambda: whole_shift(deal, delta, ["table"], false, moved))
show("control", "all rules", lambda: whole_shift(deal, delta, [], false, moved))
show("control", "all rules, the true rows", lambda: whole_shift(deal, delta, [], loaded_from(deal, deal.table), moved))


def vanishing(R, table_seed, name, r, primes):
    c1 = half(R, table_seed, name, r, primes)
    if name == "zero":
        c1[0, 7, 9] = 0
    return c1


print("2. The three halves vanish at one point of one prime, which is planted here. Gain: all mark shares of no short key, and these do not sign.")
odd, point = Deal(2, 3, "shares", half=vanishing), np.zeros((6, R.c, 256), dtype=np.int64)
point[0, 7, 9] = 12345
point = R.co(point).reshape(6, n)
show("play", "no test of the halves at the load", lambda: whole_shift(odd, point, ["zero point"]))
show("control", "all rules", lambda: whole_shift(odd, point))
show("control", "halves with no common zero", lambda: whole_shift(deal, point))


def split_lists(drop):
    relay, olds, news = Move(deal, 3, 6, "split").start(S, 0, drop, new6=dict(drop=list(drop) + ["R3"]))
    replies = greet(relay, olds, news)
    for i in (3, 4, 5):
        replies[i - 1] = relay.shifted(replies[i - 1], padded(random_q(i, n)))
    lists, zero, sent = read(to_lists(relay, news, replies)[1]), np.zeros((6, BLINDS), dtype=np.int64), {}
    for group, fixed in (((1, 2, 6), {}), ((3, 4), {0: zero}), ((5,), {0: zero, 1: zero})):
        points = fixed | {i: lists[i] for i in group}
        sent |= {i: news[i - 1].step7(b"".join(pack_q(through(points, k)) for k in range(1, 7))) for i in group}
    for p, reply in zip(news, relay.after5([sent[i] for i in range(1, 7)])):
        p.finish(reply)
    records = [p.record for p in news]
    file = sign_file([records[0], records[1], records[5]], deal.loaded, "split")
    whole = sum(true(list(x)) for x in combinations(records[:5], 3))
    print(f"   five honest parties hold {len({r['group'] for r in records[:5]})} handles; true sets among them: {whole} of 10")
    return marked(news) and erased(file) and not whole


print("3. To 3 of 6 with party 6 corrupt. The coordinator shifts three points and shows each group lists that fit its own.")
print("   Gain: all mark, a key file erases the old committee, and no three honest shares are true.")
show("play", "the last tags name the view and not the handle", lambda: split_lists(["stored handle"]))
show("control", "all rules", lambda: split_lists([]))


def fitted(cheaters):
    relay, olds, news = Move(deal, 3, 4, "fitted").start(S, **{f"new{i}": dict(drop=["R3"]) for i in cheaters})
    replies = greet(relay, olds, news)
    replies[3] = relay.shifted(replies[3], padded(random_q(4, n)))
    lists = read(to_lists(relay, news, replies)[1])
    points = {i: x for i, x in lists.items() if i not in cheaters}
    points |= {0: np.zeros((6, BLINDS), dtype=np.int64)} if len(points) < 3 else {}
    records = store(relay, news, [pack_q(through(points, k)) for k in range(1, 5)])
    file = sign_file(records[:3], deal.loaded, "fitted")
    return marked(news) and erased(file) and not true([records[k] for k in (0, 1, 3)]) and not signs(records[1:], deal.loaded, "later")


print("4. To 3 of 4, all rules. Cheaters fit their lists to a shifted point. Gain: honest party 4 marks a false share, and the old committee erases.")
show("play", "N' - T' + 1 = 2 cheaters", lambda: fitted([2, 3]))
show("control", "one cheater", lambda: fitted([3]))


def resumed(how, blinds=True):
    move = Move(deal, 3, 4, "resumed")
    relay, olds, news = move.start(S)
    replies = greet(relay, olds, news)
    greetings, again = relay.seen[1], news[3].clone()
    fresh = b"".join(p.step4(r) for p, r in zip(news, replies))
    tags = relay.after5([p.step5(fresh) for p in news])
    lists = b"".join(p.step6(r) for p, r in zip(news, tags))
    sent = [p.step7(lists) for p in news[:3]]
    if how != "copy":
        again = move.start(S, how == "new string", olds=[])[2][3]
        again.step2(relay.after1(greetings[:5] + [again.step1()])[5])
    shift = random_q(0, n)
    fix = -weighed(deal.loaded, weights_of(relay.rid, fresh, n), shift, first=False) * blinds % M6
    again.step4(relay.shifted(replies[3], np.hstack([shift, fix])))
    again.step5(fresh)
    again.step6(tags[3])
    news[3] = again
    for p, reply in zip(news, relay.after5(sent + [again.step7(lists)])):
        p.finish(reply)
    records = [p.record for p in news]
    return marked(news) and erased(sign_file(records[:3], deal.loaded, "resumed")) and not true(records[1:])


print("5. To 3 of 4, all rules, nobody corrupt. Party 4 lists and gets no reply. It then runs again on a shifted point, with blinds moved")
print("   so that its list stays. Gain: it marks a false share, and a key file erases the old committee.")
show("play", "a copy from before step 4", lambda: resumed("copy"))
show("play", "a new process on the old string, told again", lambda: resumed("old string"))
show("control", "a new process on a new string, told again", lambda: resumed("new string"))
show("control", "a copy, with the blinds not moved", lambda: resumed("copy", False))


def early(drop):
    move = Move(deal, 3, 5, "early")
    relay, _, news = move.start(S, 0, drop, olds=[], new5=dict(drop=["dealt", "R3"]))
    made = [bytes(64) + b"".join(encapsulate(key, seed("made up", 32, j))[0] for key in move.new.keys) for j in S]
    replies = relay.after1(made + [p.step1() for p in news])
    [p.step2(replies[p.place]) for p in news]
    lists = read(to_lists(relay, news, [bytes(64)] * 2 + [bytes(64 + 2 * size_q(n + BLINDS))] * 3)[1])
    points = {0: np.zeros((6, BLINDS), dtype=np.int64), 1: lists[1], 2: lists[2]}
    [news[k].step7(b"".join(pack_q(through(points, i)) for i in range(1, 6))) for k in (0, 1, 4)]
    parties, co = {k + 1: Party(news[k].record, deal.loaded) for k in (0, 1, 4)}, Coordinator(news[0].record["group"])
    prepare(co, parties)
    sent = session(co, parties, range(7), b"early")[1]
    return len(sent[1]) > 0 and len(sent[2]) > 0


print("6. To 3 of 5 with party 5 corrupt. No old party is told, and the coordinator makes up their greetings.")
print("   Gain: parties 1 and 2 store a share and send their last message of signing.")
show("play", "no test of the dealers' tags", lambda: early(["dealt"]))
show("control", "all rules", lambda: early([]))


def handed(told):
    five = Deal(3, 5, "five")
    move = Move(five, 2, 2, "theirs")
    relay, olds, news = move.start([1, 4, 5], olds=[4, 5])
    olds.insert(0, move.start([1, 4, 5], olds=[1], told=told)[1][0])
    records = store(relay, news, to_lists(relay, news, greet(relay, olds, news))[1])
    return forges(five.pk, s1_from_ok(five.loaded, opened(records, n)))


print("7. From 3 of 5 with parties 4 and 5 corrupt, to a committee of the adversary, all rules. Gain: a forgery.")
show("play", "party 1 is told the request", lambda: handed(True))
show("control", "it is not told", lambda: handed(False))

move = Move(deal, 2, 3, "honest")
relay, olds, news = move.start(S)
lists = b"".join(to_lists(relay, news, greet(relay, olds, news))[1])
late = relay.after5([p.step7(lists) for p in news])
records = [p.record for p in news]
print("8. A move to 2 of 3, all rules. All store, and the coordinator keeps the last tags back. Giving the move up erases no share that")
print("   stands, so it changes nothing at these hosts, and the old committee goes on. Gain: it is retired later.")
serving = dict(deal.records)
assert signs(list(serving.values()), deal.loaded, "before")
show("control", "a key file with no marks", lambda: sign_file(records[:2], deal.loaded, "unmarked"))
[p.finish(reply) for p, reply in zip(news, late)]
file = sign_file(records[:2], deal.loaded, "late")
take_file(serving, file)
show("play", "the tags come later, and a key file follows: the old committee, which signed until then, holds no share", lambda: not serving)

co, parties = Coordinator(deal.group), {i: deal.party(i) for i in S}
one, two, _ = prepare(co, parties)
tid = Hash("task", co.task(1, S))
coin = G("coin", tid, bytes(S), co.relay(one), b"".join(G("coin-piece", tid, i, two[i]).read(64) for i in S)).read(64)
recorded = deal.loaded.ev.evaluate(G("block", coin, 0).read(48))


def from_shares(hosts):
    ok = opened(list(hosts.values()), n) if hosts else None
    if ok is None:
        return False
    c0, c1 = recorded["x"][0]
    phase = crt(R.co((c0 + R.mul(c1, R.ev(ok))) % MODS)[:, :5])
    x = centred((2 * P4 * phase + Q) // (2 * Q) * pow(params.TUNED["K1"], -1, P4) % P4, P4).reshape(5, 256)
    return (x == recorded["attempts"][0]["x"][:5]).all() and forges(deal.pk, s1_from_ok(deal.loaded, ok))


print("9. All rules. After this move, old hosts are read. Gain: a nonce of a recorded batch, and a forgery.")
old_hosts = {i: deal.records[i] for i in (1, 3)}
show("play", "two old shares, before the file has come", lambda: from_shares(old_hosts))
show("control", "one old share", lambda: from_shares({1: deal.records[1]}))
take_file(old_hosts, file)
show("control", "both hosts, after the file", lambda: from_shares(old_hosts))


def unstored(cut, drop=(), planted=False):
    relay, olds, news = Move(deal, 2, 3, "unstored").start(S, 0, drop)
    lists = b"".join(to_lists(relay, news, greet(relay, olds, news))[1])
    sent = [p.step7(lists) for p in news[:2]] + [news[2].step7(lists, cut=True) if cut else bytes(range(64))]
    if planted:
        news[0].expected = relay.after5(sent)[0]
    news[1].record["mark"] = 1
    news[0].finish(relay.after5(sent)[0])
    return erased(sign_file([p.record for p in news[:2]], deal.loaded, "unstored")) and news[2].record is None


print("10. To 2 of 3 with party 2 corrupt. Gain: a key file erases the old committee while honest party 3 holds no share.")
show("play", "the write of party 3 fails, with no test before its tags", lambda: unstored(True, ["durable"]))
show("control", "the write of party 3 fails, all rules", lambda: unstored(True))
show("play", "party 3 gets no lists, and against the duty at rest a writer replaces the tags that party 1 expects", lambda: unstored(False, planted=True))
show("control", "party 3 gets no lists, and party 1 is handed made-up tags", lambda: unstored(False))

HIGH = hashes.num(2**64 - 1, 8)


def retires(file):
    hosts = {"old": deal.records[3], "serving": records[2]}
    take_file(hosts, file)
    return not hosts


class Outside(Signer):
    formed = lambda self, offered: offered


class Unbound(Signer):
    formed = lambda self, offered: file_message(report_of(self.record)[8:])


def described(bound):
    """A form in which the signed report has no order. The committee's description comes with the file, and the host
    tests it on the committee's hash, which holds the order or leaves it out."""
    name = lambda order: Hash("committee", 2, 3, *([hashes.num(order, 8)] if bound else []), *move.old.keys)
    held = [deal.records[i] | dict(committee=name(0)) for i in S]
    body, sig = sign_file(held, deal.loaded, "first", Unbound, report_of(held[0])[8:])
    hosts = {"serving": records[2]}
    if file_holds(deal.pk, (body, sig)) and body[:64] == name(2**64 - 1):
        hosts = {k: r for k, r in hosts.items() if r["order"] >= 2**64 - 1}
    return not hosts


def as_message():
    co, parties = Coordinator(records[0]["group"]), {r["i"]: Party(r, deal.loaded) for r in records[:2]}
    prepare(co, parties, 2)
    body = HIGH + report_of(records[0])[8:]
    v, sent = session(co, parties, range(14), file_message(body))
    return retires((body, next(s for s in (co.finish(j, sent) for j in v) if s)))


first = sign_file([deal.records[1], deal.records[2]], deal.loaded, "first")
edited = [r | dict(order=2**64 - 1) for r in records[:2]]
print("11. A key file with the order 2^64 - 1. Gain: a host erases its share of the serving committee.")
offer = lambda kind: retires(sign_file(records[:2], deal.loaded, "outside", kind, HIGH + report_of(records[0])[8:]))
show("play", "signers take M' from the coordinator", lambda: offer(Outside))
show("control", "all rules, the same offer", lambda: offer(Signer))
show("control", "all rules, the same bytes as an approved message", as_message)
show("play", "against its duty the host of party 1 edits the order in its record, beside cheater 2", lambda: retires(sign_file(edited, deal.loaded, "edited")))
show("control", "only the cheater edits", lambda: retires(sign_file([records[0], edited[1]], deal.loaded, "edited", Signer, report_of(edited[1]))))
show("play", "no hash binds the order, and the first committee's file comes with this number", lambda: described(False))
show("control", "the same, with the order in the committee's hash", lambda: described(True))
show("control", "all rules, the first committee's file with its order changed", lambda: retires((HIGH + first[0][8:], first[1])))


def after_last(order):
    last = Move(deal, 2, 2, "last", order=order)
    relay, olds, news = last.start(S)
    held = store(relay, news, to_lists(relay, news, greet(relay, olds, news))[1])[0]
    nxt = Committee(2, min(order + 1, 2**64 - 1), [kem_key(seed("next", 64, k)) for k in range(2)])
    req = request(held["group"], last.new, nxt, S)
    try:
        Old(held, last.new_hosts[0], n, last.new, nxt, req, bytes(48), {req})
    except Refuse as stop:
        return str(stop) == "R2"


print("12. A move to a given order, all rules. Gain: the highest order that is left is refused.")
show("play", "order 2^64 - 1", lambda: after_last(2**64 - 1))
show("control", "order 1", lambda: after_last(1))

theirs = Deal(2, 3, "a key of the adversary")
for r in theirs.records.values():
    r.update(order=1, committee=move.new.hash, origin=deal.group[:64], mark=1)
own = sign_file([theirs.records[1], theirs.records[2]], theirs.loaded, "theirs")
print("13. All rules. The adversary deals a key to itself and signs a report that names the honest committee.")
show("play", "the file passes under the key that it names", lambda: file_holds(own[0][72 + 66:72 + 2018], own))
show("control", "under the key that the reader holds", lambda: file_holds(deal.pk, own))
